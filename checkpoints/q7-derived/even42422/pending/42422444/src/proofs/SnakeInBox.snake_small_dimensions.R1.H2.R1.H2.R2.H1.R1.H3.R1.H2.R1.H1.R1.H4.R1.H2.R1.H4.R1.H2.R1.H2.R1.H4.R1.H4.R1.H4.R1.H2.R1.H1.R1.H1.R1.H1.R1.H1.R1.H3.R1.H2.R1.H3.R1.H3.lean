import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s34498 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3227943) (lf 9224416987425234813010) (lf 548875)) (node (lf 126455515512999) (lf 6346391609265000529936) (lf 126455515512999) (lf 126455515512999)) (node (lf 7969930299079227113608) (lf 9372080996614564446262) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642281) (lf 108860778840072) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3440987) (lf 1171471) (lf 1171471)) (node (lf 3288719377) (lf 6198817663272125448220) (lf 3288719377) (lf 3288719377)) (node (lf 1522263958689046594) (lf 108862456791048) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16846315731) (lf 891797398144368654) (lf 16846315731) (lf 16846315731))) (node (node (lf 100615985504407) (lf 3473791) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622837) (lf 8855419025868775440412) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 107762944606228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 1044950569250865172) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990895282853224602) (lf 1116985074618228776) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564849) (lf 7379535391378320605224) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 1125991177113255974) (lf 6376054863) (lf 6376054863)) (node (lf 3227907) (lf 882795694166409252) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188989886728896521) (lf 3506477) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 101716168335497) (lf 8043618164838932889616) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285802504204) (lf 9371864833728054919240) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9150666052579048063144) (lf 108861046554636) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113260302041231) (lf 3211625) (lf 113260302041231) (lf 113260302041231)) (node (lf 16174686353) (lf 6346436651858344083484) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369477) (lf 1157509776025010188) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641205941) (lf 9224254820455253835790) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84628054252200188107210760) (lf 1080943082922860560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 9297933719155262193694) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 747686058896179222) (lf 14564368585) (lf 14564368585)) (node (lf 140204578660539) (lf 7231862349700968775702) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664369572614550798350) (lf 900815587818102830) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 8043618180232095678508) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 115462009143329) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 1125990074984267812) (lf 3178765) (lf 3178765)))) (node (node (node (lf 900812294652559497) (lf 3547567) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1342130966965370924) (lf 6198817661073102192664) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14027448463) (lf 9372026966613175435342) (lf 14027448463) (lf 14027448463)) (node (lf 13429788193594314407980) (lf 891820487754678284) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 79724190736521) (lf 3309941) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443154597) (lf 7379508363183486566428) (lf 16443154597) (lf 16443154597)) (node (lf 9003002018649834406084) (lf 1125988426924900364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975031351) (lf 9076897040647423164430) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738740763) (lf 1143997876692082712) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 7822257243650597011486) (lf 12684992669) (lf 12684992669)) (node (lf 14832853147) (lf 108862456938522) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672121417788) (lf 7748371185964799000602) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319065) (lf 1144024264971190339) (lf 1319065) (lf 1319065)) (node (lf 954875284611965060) (lf 9150548926545760272430) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1810593) (lf 141301337915474) (lf 1810593) (lf 1810593)) (node (lf 3277077) (lf 945864786552963140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 86321394720901) (lf 3440975) (lf 86321394720901) (lf 86321394720901)) (node (lf 103365905588364) (lf 9371765728147973521432) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965257) (lf 141296371245064) (lf 7583965257) (lf 7583965257)) (node (lf 139653413453998) (lf 9224479999337111142412) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 9297996768450533867548) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 945844441963970574) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957968232630) (lf 1044925280483049492) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 981886983952621714) (lf 774706001822973982) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819292335) (lf 9150566932148176764958) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 1044925284308811812) (lf 6241755165) (lf 6241755165)) (node (lf 17114783967) (lf 8560235090792355086362) (lf 17114783967) (lf 17114783967))) (node (node (lf 810742502202318980) (lf 1135043453861691459) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12101532535098123517960) (lf 9372080995515052818484) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443547845) (lf 1044909887320129544) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 1044950575559278674) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 9463472261) (lf 3457321) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 7822131135164449013776) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 8043699252721969889338) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361843598065704) (lf 9002956938666584981512) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 43432789811215) (lf 3440993) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288670225) (lf 6715326497336932417564) (lf 3288670225) (lf 3288670225)) (node (lf 118211795902611) (lf 1157552656710696968) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867093) (lf 7748371179367729233934) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782145171) (lf 702640711203520528) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 9372026939125384740892) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 115459526115348) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 127550597431316) (lf 2056315) (lf 2056315))) (node (node (lf 17044242358287) (lf 810742495423397932) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548465) (lf 7822320299542938452008) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 108864805544004) (lf 6375989279) (lf 6375989279)) (node (lf 3318163) (lf 945864784405479460) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110510650499205) (lf 3424565) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447385737) (lf 9150485859658302554128) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832738501) (lf 9150566955237920948296) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052578913616040) (lf 891797398010150924) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1187857) (lf 3260781) (lf 1187857) (lf 1187857)) (node (lf 133053390700724) (lf 7379454319987958022172) (lf 133053390700724) (lf 133053390700724)) (node (lf 51132995510293) (lf 882794047046451212) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664330421) (lf 1098987170259959822) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972878685320454294) (lf 702645109250031640) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074909) (lf 6862999530218191224862) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 141300532953110) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663316666) (lf 9224254824853300346902) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7010483411371519295630) (lf 1080959575597277230) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459212463588810818) (lf 9371900847131911159852) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 761937) (lf 127556637696104) (lf 761937) (lf 761937)) (node (lf 3162383) (lf 882796793678037030) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1812062219) (lf 3260741) (lf 1812062219) (lf 1812062219)) (node (lf 1417261) (lf 8043492068447412797464) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 9372026969911710318676) (lf 1827023) (lf 1827023)) (node (lf 16175128751) (lf 945864782794866700) (lf 16175128751) (lf 16175128751))) (node (node (lf 7674638256168252850316) (lf 3228023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1499191) (lf 9297969746852769595420) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 725162012908371982) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1684415537855774774) (lf 108861717659668) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10404369013426366930954) (lf 819740898585133084) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341807) (lf 9150422816960100646942) (lf 4228341807) (lf 4228341807)) (node (lf 16846119123) (lf 1044923634571608090) (lf 16846119123) (lf 16846119123)) (node (lf 9445872513900345000124) (lf 747682207786909722) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1315079681447624741) (lf 963883575726948419) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 9372062977818008420398) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 1126027460996972648) (lf 2105553) (lf 2105553)) (node (lf 3277079) (lf 1107994373138595908) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112710479126669) (lf 3227987) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 7822320290746845429784) (lf 4228243495) (lf 4228243495)) (node (lf 14027448521) (lf 137449759055994) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161131920359472) (lf 882783596853755918) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1237015) (lf 3342715) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 8043681221830785957916) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 1098966829294845966) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 1044926379994693652) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069845) (lf 900806791725080606) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325167) (lf 9372080983420424912926) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 1107975679092113444) (lf 16980353243) (lf 16980353243)) (node (lf 1056895) (lf 9224317877447106904090) (lf 1056895) (lf 1056895))) (node (node (lf 1026919682631049348) (lf 7379382255796850196496) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119310502125765) (lf 9371846809433940754486) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908967) (lf 8559982879317617229832) (lf 1908967) (lf 1908967)) (node (lf 3359007) (lf 1126015368852095058) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 13221601413) (lf 3195179) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 7822194185559232315408) (lf 57727649128485) (lf 57727649128485)) (node (lf 1687756) (lf 8043744288718243676218) (lf 1687756) (lf 1687756)) (node (lf 132506789388457) (lf 639588114242846732) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961593097067841052682) (lf 3539297) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11879702697) (lf 7600770212876601507868) (lf 11879702697) (lf 11879702697)) (node (lf 120410953375891) (lf 1125988426656464904) (lf 120410953375891) (lf 120410953375891)) (node (lf 1675407239156768852) (lf 891803995214233614) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 963870386017198226) (lf 810727102260609040) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8254873627) (lf 6862945487022662680606) (lf 8254873627) (lf 8254873627)) (node (lf 5973385241) (lf 17247862804) (lf 5973385241) (lf 5973385241)) (node (lf 68727732002875) (lf 137447141638164) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 52228882915343) (lf 927836086473351212) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515681) (lf 9150548923247225389096) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 1044942876494856260) (lf 17114587355) (lf 17114587355)) (node (lf 3449251) (lf 1107994370991112228) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001391241) (lf 3391803) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118005452542083208) (lf 9371864802941729341456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 990906280989720716) (lf 9372062992111659581512) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727060930667) (lf 6125057699778824273932) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 26939175854089) (lf 3408241) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 7822194192156302082076) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 945844441829752844) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040563618382004) (lf 945833994321805326) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 17044376608779) (lf 837753098071392280) (lf 17044376608779) (lf 17044376608779)) (node (lf 8389107741) (lf 9150395795362336374814) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 88520753250326) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084845) (lf 1098987170796830742) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8191210140627843072142) (lf 1116991671687995444) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 112713432342661) (lf 7379508373079091216430) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827037) (lf 134153707462772) (lf 1827037) (lf 1827037)) (node (lf 3293455) (lf 108862792106022) (lf 3293455) (lf 3293455)))) (node (node (node (lf 24740957921293) (lf 3424585) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234829) (lf 6420241640352802766872) (lf 7315234829) (lf 7315234829)) (node (lf 14966972559) (lf 9372081014206750490710) (lf 14966972559) (lf 14966972559)) (node (lf 17114652879) (lf 1126008767890014220) (lf 17114652879) (lf 17114652879))) (node (node (lf 1237139) (lf 3375481) (lf 1237139) (lf 1237139)) (node (lf 12416639127) (lf 9371765730346996776988) (lf 12416639127) (lf 12416639127)) (node (lf 65426915254295) (lf 1157515273717448718) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775440087) (lf 945840589646282772) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 102814874558611) (lf 927827290380328988) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341879) (lf 8043681222930297585694) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 1157559254988521498) (lf 6241869909) (lf 6241869909)) (node (lf 14093889002893577470046) (lf 9002893898167406329882) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 160532187676709) (lf 1135023662652096579) (lf 160532187676709) (lf 160532187676709)) (node (lf 117661570236615) (lf 8043618184630142189620) (lf 117661570236615) (lf 117661570236615)) (node (lf 23757406274) (lf 891789701160206344) (lf 23757406274) (lf 23757406274)) (node (lf 3424537) (lf 9076743947946906239044) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112711552835717) (lf 3391829) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702671) (lf 9298059816646293913624) (lf 11879702671) (lf 11879702671)) (node (lf 16174948557) (lf 1157503178686709768) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011328954544) (lf 78072573493262) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 47832447049751) (lf 3441021) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 9298077833243826683932) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 88520752545812) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943320) (lf 107759387836436) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51131384569877) (lf 981871586225709086) (lf 51131384569877) (lf 51131384569877)) (node (lf 516145) (lf 9150368779262130241576) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 108862792540198) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 1107970178648211482) (lf 2105599) (lf 2105599))) (node (node (lf 161631296618535) (lf 9371630615761105649680) (lf 161631296618535) (lf 161631296618535)) (node (lf 119310502125705) (lf 8855401025763917086774) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023655) (lf 891802895299936264) (lf 2023655) (lf 2023655)) (node (lf 3178789) (lf 134153707094124) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 22541666230281) (lf 3326251) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335525) (lf 7822230214356251344912) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388872717) (lf 9371927876426256826426) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 9224011624975863758860) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124972175) (lf 3260771) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686289) (lf 8855148809891132719132) (lf 11879686289) (lf 11879686289)) (node (lf 1089988771796639890) (lf 141296639574028) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104664576213) (lf 7748515294555805351950) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13745439023113) (lf 927820693310562320) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845889723) (lf 6862963501421172195358) (lf 16845889723) (lf 16845889723)) (node (lf 14564384981) (lf 137449758998548) (lf 14564384981) (lf 14564384981)) (node (lf 13946306041455445885018) (lf 891797398681239574) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 52231030431767) (lf 1080958476085649452) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105505) (lf 9372080988917983051816) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 1098986072023400516) (lf 14967038111) (lf 14967038111)) (node (lf 3383707) (lf 9002956954059747770404) (lf 3383707) (lf 3383707)))) (node (node (node (lf 756688309946753156) (lf 3440961) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7181033517) (lf 5829873772398985314328) (lf 7181033517) (lf 7181033517)) (node (lf 1504253957957607438) (lf 9372026965513663807564) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 68727060930637) (lf 7231871351402665394188) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907356971112272592904) (lf 3506545) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622757) (lf 7379481341585722294300) (lf 12416622757) (lf 12416622757)) (node (lf 134705007206611) (lf 141296640294924) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 9003056021156922195982) (lf 2023543) (lf 2023543))) (node (node (lf 50029725442059) (lf 963853888912908312) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091067) (lf 9371765731446508404766) (lf 16980091067) (lf 16980091067)) (node (lf 14832853203) (lf 1125988427595989014) (lf 14832853203) (lf 14832853203)) (node (lf 68727329366109) (lf 1044917584170647574) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270361) (lf 963880277192015939) (lf 270361) (lf 270361)) (node (lf 117111747289221) (lf 9297996778346138517550) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826977) (lf 137452242346106) (lf 1826977) (lf 1826977)) (node (lf 3457297) (lf 945847188461338662) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9887652997286160605194) (lf 3391821) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 103915460010125) (lf 7822230218754297856024) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465169) (lf 9298276037806919712880) (lf 5436465169) (lf 5436465169)) (node (lf 139654084739278) (lf 9224416948942327840780) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 1728659) (lf 3473785) (lf 1728659) (lf 1728659)) (node (lf 12282290327) (lf 7896044218846057807900) (lf 12282290327) (lf 12282290327)) (node (lf 65427317907479) (lf 108861180878862) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204310323415) (lf 747687700647411732) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 837756402579759250) (lf 1080949679992627228) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325111) (lf 8043708244528061857822) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 882795697723179044) (lf 6241820749) (lf 6241820749)) (node (lf 14093889002893308837950) (lf 108861986799642) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 125905424130181) (lf 1135026961187029059) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 9150539922645040398388) (lf 1646665) (lf 1646665)) (node (lf 16242229476) (lf 639585921125171208) (lf 16242229476) (lf 16242229476)) (node (lf 3244315) (lf 1098986069003436100) (lf 3244315) (lf 3244315)))) (node (node (node (lf 918828891648401540) (lf 3359063) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226767) (lf 9150539907251877609496) (lf 12819226767) (lf 12819226767)) (node (lf 16174948497) (lf 725164211529007112) (lf 16174948497) (lf 16174948497)) (node (lf 2007283) (lf 7748308128972945932302) (lf 2007283) (lf 2007283))) (node (node (lf 1252047979033116695) (lf 3359103) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639129) (lf 9150539909450900865052) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 90170758299668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554793) (lf 13288439828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736230924) (lf 774711499381112872) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 7896026211044618059816) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 1044926383820439590) (lf 6376087639) (lf 6376087639)) (node (lf 3162371) (lf 747687705345048612) (lf 3162371) (lf 3162371))) (node (node (lf 127005875314855) (lf 7600761199080276983824) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906181) (lf 9371927874227233570870) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 8560172030501967134728) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 1126034060549767284) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 17314627594) (lf 3309863) (lf 1098993765584830546) (lf 17314627594)) (node (lf 126456052383911) (lf 6862900443329807499280) (lf 126456052383911) (lf 126456052383911)) (node (lf 8560226109437932765320) (lf 8043681238323460374586) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 1098987169857306632) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 17043571204107) (lf 3318163) (lf 17043571204107) (lf 17043571204107)) (node (lf 7583703087) (lf 6346391615862070296604) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157712302146) (lf 141300532838408) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 2056435) (lf 7748326143371455447054) (lf 2056435) (lf 2056435))) (node (node (lf 118208171548823) (lf 3506559) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416524441) (lf 9150566931048665137180) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 141300398063636) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 115455969345556) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8117414157133615939724) (lf 1134999473396146216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564833) (lf 8043618178033072422952) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 1157562554328760358) (lf 8523604055) (lf 8523604055)) (node (lf 3252619) (lf 9002893903664964468772) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989886728962057) (lf 3359023) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 128104447402121) (lf 7822320286348798918672) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114897932) (lf 8855365006862502707272) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855486620552901755048) (lf 1125976880844013580) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113261375783055) (lf 3309929) (lf 113261375783055) (lf 113261375783055)) (node (lf 12550856885) (lf 6420223628153316507676) (lf 12550856885) (lf 12550856885)) (node (lf 64327135158341) (lf 738678858970333196) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641074869) (lf 945864782929084430) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84628054252200188107194376) (lf 1116971880478695440) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124077) (lf 6862972508620426952734) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 1157516373765963798) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663513306) (lf 891802896239460374) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 86441664369572614550765582) (lf 918829986596020270) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 9371783753541599313964) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 115462009790546) (lf 778329) (lf 778329)) (node (lf 3244301) (lf 891820489499508774) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006739467) (lf 3178821) (lf 1006739467) (lf 1006739467)) (node (lf 1342130966160048138) (lf 6346391613663047041048) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 14966972615) (lf 9372081009808703979598) (lf 14966972615) (lf 14966972615)) (node (lf 13429734148749316948012) (lf 7748515293456293724172) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 114908697059465) (lf 3342709) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025317) (lf 7822230220953321111580) (lf 134702591025317) (lf 134702591025317)) (node (lf 990910679573217476) (lf 1157562552583929868) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1684415537923154006) (lf 9224470993237368012814) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 50031738707979) (lf 711654507528044572) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091053) (lf 7896044219945569435678) (lf 16980091053) (lf 16980091053)) (node (lf 14967070931) (lf 141300532985882) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792886373586534460) (lf 7231871359099246788634) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319057) (lf 1080976068271767619) (lf 1319057) (lf 1319057)) (node (lf 1026932878649892996) (lf 9371909855430677545006) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1777873) (lf 1126015366369067090) (lf 1777873) (lf 1777873)) (node (lf 3293461) (lf 1044943978355294276) (lf 3293461) (lf 3293461)))) (node (node (node (lf 95117487743109) (lf 3457359) (lf 95117487743109) (lf 95117487743109)) (node (lf 103365704188044) (lf 7379535382582227583000) (lf 103365704188044) (lf 103365704188044)) (node (lf 5436416017) (lf 88520216551438) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 693632409685622798) (lf 1974385) (lf 1974385))) (node (node (lf 1243039678521868309) (lf 3244411) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 9076653869361651826838) (lf 9371783744745506291740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 1044923633766301710) (lf 135804250415315) (lf 135804250415315)) (node (lf 9150697582724241866934) (lf 882796790993436692) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 783713201077731358) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 9298140884738121613342) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 1157552658589745188) (lf 8389369885) (lf 8389369885)) (node (lf 17114783935) (lf 945840591391571994) (lf 17114783935) (lf 17114783935))) (node (node (lf 1026919682631073957) (lf 1144052852273938499) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12101532535098593320968) (lf 8043618185729653817398) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16443547813) (lf 7231817306008113594376) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 115462009356370) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 11074084997) (lf 3506473) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 8043492064049366286352) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698537165) (lf 9371864826031473524794) (lf 14698537165) (lf 14698537165)) (node (lf 132506789404873) (lf 9076743914961557405704) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43433863553039) (lf 3473761) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703081) (lf 6862900449926877265948) (lf 7583703081) (lf 7583703081)) (node (lf 133605361361107) (lf 141296371859464) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867061) (lf 738668411462385678) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782210711) (lf 711647910458277904) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624059232283) (lf 9298275991627431346204) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 141301337702420) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979483) (lf 1126027458379579412) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870935) (lf 837764093187670060) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548449) (lf 9298059825442386935848) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 141300533329988) (lf 8523603999) (lf 8523603999)) (node (lf 3326211) (lf 1044943976207810596) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92919001325701) (lf 3359031) (lf 92919001325701) (lf 92919001325701)) (node (lf 6789194545579406164104) (lf 9298059812248247402512) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758931085) (lf 9298239987019668127816) (lf 13758931085) (lf 13758931085)) (node (lf 8255283307) (lf 7748326142271943819276) (lf 8255283307) (lf 8255283307))) (node (node (lf 9346855575561) (lf 3309933) (lf 9346855575561) (lf 9346855575561)) (node (lf 133053122248850) (lf 8043537106642709839900) (lf 133053122248850) (lf 133053122248850)) (node (lf 64327672045589) (lf 1157532865769537548) (lf 64327672045589) (lf 64327672045589)) (node (lf 134705544077493) (lf 1107994369514717198) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7969822190145161576584) (lf 711652308504789016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 7379508364282998194206) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 945844442500841494) (lf 16711884953) (lf 16711884953)) (node (lf 1135045111048782010) (lf 945864783465955350) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 8191075032088930599054) (lf 1116988373153112110) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459212463857246274) (lf 9371927868729675431980) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 729169) (lf 141302815047784) (lf 729169) (lf 729169)) (node (lf 3211535) (lf 9002893904764476096550) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122891) (lf 3293509) (lf 122891) (lf 122891)) (node (lf 3020201997) (lf 6420223625954293252120) (lf 3020201997) (lf 3020201997)) (node (lf 14966972559) (lf 9372081013107238862932) (lf 14966972559) (lf 14966972559)) (node (lf 17114734799) (lf 1044943974597197836) (lf 17114734799) (lf 17114734799))) (node (node (lf 7674638256168252850312) (lf 3252619) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 6863008536317934354460) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716100) (lf 1157507577135939598) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672243) (lf 82470620020756) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10404369013426501148682) (lf 837755297094647836) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341791) (lf 9297996769550045495326) (lf 4228341791) (lf 4228341791)) (node (lf 14698569883) (lf 1157552657918656538) (lf 14698569883) (lf 14698569883)) (node (lf 1153060609606779068) (lf 891820488694202394) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1315079681447624741) (lf 1080977167783411779) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127007486189767) (lf 9372080992216517935150) (lf 127007486189767) (lf 127007486189767)) (node (lf 1712289) (lf 1157562558757945448) (lf 1712289) (lf 1712289)) (node (lf 3293463) (lf 1126008771648110660) (lf 3293463) (lf 3293463)))) (node (node (node (lf 112711552868493) (lf 3277139) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154436111) (lf 7896107267041817853976) (lf 3154436111) (lf 3154436111)) (node (lf 16174948559) (lf 725156514947497992) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279994892218925104) (lf 108861180772366) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 30238650343447) (lf 3375485) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 9371846795140289593372) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068499) (lf 1157559254183215118) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440393833) (lf 91266713174036) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 33537051025421) (lf 927828389891956766) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 7379481348182792060968) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 1125990077601628196) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 1044919783193903130) (lf 1056893) (lf 1056893))) (node (node (lf 1368103) (lf 7600743184681767469072) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 9371864823832450269238) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 9002704737087451774984) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 127556637261928) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 13221798021) (lf 3244331) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 9371720687753653223440) (lf 57727112224777) (lf 57727112224777)) (node (lf 1786060) (lf 8855419042361449857082) (lf 1786060) (lf 1786060)) (node (lf 136904835899561) (lf 5682236762817187397644) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961593105863934074890) (lf 3162467) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11879702673) (lf 7822131141761518780444) (lf 11879702673) (lf 11879702673)) (node (lf 133605092909203) (lf 725157614727577612) (lf 133605092909203) (lf 133605092909203)) (node (lf 1675407239156768820) (lf 7748380186566983991310) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 963870386419859607) (lf 837748700024881168) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11585104751533025091610) (lf 7379454321087469649950) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901705) (lf 134151224066068) (lf 8120901705) (lf 8120901705)) (node (lf 68727731871803) (lf 1126034055449444372) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52231030431771) (lf 954857684640227372) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105529) (lf 9298239969427482083368) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 1157552660737228868) (lf 14967070879) (lf 14967070879)) (node (lf 3482023) (lf 1126008769500626980) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187435657) (lf 3350935) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118009301034123400) (lf 7822347307946563190800) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695823) (lf 9372081006510169096264) (lf 1695823) (lf 1695823)) (node (lf 68726792478797) (lf 891802895568371724) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44531361898505) (lf 3441009) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 8043555121041219354652) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 1157540562351046668) (lf 119311307530437) (lf 119311307530437)) (node (lf 9150688575524852891828) (lf 9002956941965119864846) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 32437673631771) (lf 900803493190197272) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 6863008537417445982238) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195803) (lf 141297311383574) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084797) (lf 8560235088593331830806) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1318945) (lf 1144014369366499382) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 7896026214343152943150) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827033) (lf 141303620354164) (lf 1827033) (lf 1827033)) (node (lf 3375377) (lf 1098987171870572582) (lf 3375377) (lf 3375377)))) (node (node (node (lf 42333143965709) (lf 3457353) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 7379472332187444281368) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 9372026973210245202010) (lf 1712209) (lf 1712209)) (node (lf 17114652847) (lf 945832894810177548) (lf 17114652847) (lf 17114652847))) (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (node (lf 16577405111) (lf 7379535384781250838556) (lf 16577405111) (lf 16577405111)) (node (lf 65427317907539) (lf 747686058359308302) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775308983) (lf 1044919782924828692) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407060603027) (lf 954848888547205148) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228243487) (lf 9150485867354883948574) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 1125988427864424474) (lf 6241869901) (lf 6241869901)) (node (lf 14093889002893577470014) (lf 9076680874462378754074) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 99517413531813) (lf 1144030862041055299) (lf 99517413531813) (lf 99517413531813)) (node (lf 126457663258823) (lf 7822320306140008218676) (lf 126457663258823) (lf 126457663258823)) (node (lf 1892581) (lf 7748263089678137262088) (lf 1892581) (lf 1892581)) (node (lf 3473689) (lf 9224317900536851087428) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112711552966797) (lf 3424597) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105872015) (lf 9371846792941266337816) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 88519813005320) (lf 14027432081) (lf 14027432081)) (node (lf 16577896691) (lf 1098956382188765198) (lf 16577896691) (lf 16577896691))) (node (node (lf 1252030385236410391) (lf 3473789) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639513) (lf 9371864809538799108124) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 141297310679060) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950812216) (lf 1126007667169984532) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127537679366701088780) (lf 1116979577060089886) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1056831) (lf 7379508369780556333096) (lf 1056831) (lf 1056831)) (node (lf 16980353229) (lf 141300533084198) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 9076897047244492931098) (lf 2105597) (lf 2105597))) (node (node (lf 161631833489447) (lf 5829873768000938803216) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595147913) (lf 9150548930943806783542) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892551) (lf 7231871349203642138632) (lf 1892551) (lf 1892551)) (node (lf 3195173) (lf 135253218738284) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 40133852274697) (lf 3375405) (lf 40133852274697) (lf 40133852274697)) (node (lf 92919941079177) (lf 7379517363785671557136) (lf 92919941079177) (lf 92919941079177)) (node (lf 59929625468997) (lf 9150666026733141884986) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789159081) (lf 693631310173995020) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113811198713999) (lf 3309923) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686381) (lf 9150296715071022415900) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970819895442) (lf 725162012774154252) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 139104664576181) (lf 8560172033800502018062) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301641) (lf 954842291477438480) (lf 31337759301641) (lf 31337759301641)) (node (lf 16845856923) (lf 7527046288075924013086) (lf 16845856923) (lf 16845856923)) (node (lf 14564384969) (lf 725164212468531222) (lf 14564384969) (lf 14564384969)) (node (lf 13946297033705294348346) (lf 8559982887014198624278) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 86440483642843358226989070) (lf 1116987273641484332) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9445588753034933305504) (lf 7822203208151649861676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 1157559257807093828) (lf 17114587343) (lf 17114587343)) (node (lf 3178761) (lf 9224317882944665042980) (lf 3178761) (lf 3178761)))) (node (node (node (lf 900803498022609028) (lf 3473729) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7181017099) (lf 6862891440528599253016) (lf 7181017099) (lf 7181017099)) (node (lf 14027448519) (lf 9298276018015710412876) (lf 14027448519) (lf 14027448519)) (node (lf 68727060930605) (lf 891803995080015884) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849072140) (lf 3539313) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443187381) (lf 7822203199355556839452) (lf 16443187381) (lf 16443187381)) (node (lf 134704470319301) (lf 1098966829160628236) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511255) (lf 1098956382189486094) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50031738724379) (lf 981868287690825752) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 7379535385880762466334) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 738678859909857306) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 1098960780235997206) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270353) (lf 1080973869248479299) (lf 270353) (lf 270353)) (node (lf 125907840311429) (lf 9371783754641110941742) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810649) (lf 141304023007354) (lf 1810649) (lf 1810649)) (node (lf 3490065) (lf 9002956955159259398182) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9887797112474236461066) (lf 3457357) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 846773498580074636) (lf 9150395792063801491480) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448841) (lf 9372063014101892137072) (lf 5436448841) (lf 5436448841)) (node (lf 139654084739246) (lf 1098955282677858316) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 29139004497941) (lf 3506553) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577388711) (lf 8043618171436002656284) (lf 16577388711) (lf 16577388711)) (node (lf 12618104422856315822162) (lf 108862456840206) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204310192311) (lf 882795691481792532) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 981871590655615122) (lf 1116978477548462108) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325103) (lf 8043735266125826129950) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 108862658322468) (lf 8389369941) (lf 8389369941)) (node (lf 17114816759) (lf 1098987171065266202) (lf 17114816759) (lf 17114816759))) (node (node (lf 99517413499013) (lf 1117024657037197379) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 9298113875234985246772) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 738665108095533064) (lf 16443580645) (lf 16443580645)) (node (lf 3277083) (lf 1126007667170312260) (lf 3277083) (lf 3277083)))) (node (node (node (lf 918828892453732493) (lf 3424599) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 855780697969049742) (lf 9298113859841822457880) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1728595) (lf 738678858701897736) (lf 1728595) (lf 1728595)) (node (lf 16846348531) (lf 675618016679084046) (lf 16846348531) (lf 16846348531))) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622839) (lf 9298113862040845713436) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 141298250317844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456473) (lf 134153707094036) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506572230797) (lf 783718698635870248) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788214909369626001440) (lf 8855256902879259574312) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 1157552658723962918) (lf 6376087631) (lf 6376087631)) (node (lf 3187075) (lf 891820489365291044) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 7822122127965194256400) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 9150666024534118629430) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 882780301003620360) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 1126035160061395062) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1204357) (lf 3326247) (lf 1126015363751706706) (lf 1204357)) (node (lf 126456052433063) (lf 7379409277394614468624) (lf 126456052433063) (lf 126456052433063)) (node (lf 8560262138234951729288) (lf 8855337977568157040698) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 8560235080896750436360) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25839664226315) (lf 3375457) (lf 25839664226315) (lf 25839664226315)) (node (lf 3288702993) (lf 6420178592157042720796) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846519874) (lf 945844441561317384) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1990867) (lf 693632415188598798) (lf 1990867) (lf 1990867))) (node (node (lf 118209782161559) (lf 3539327) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622825) (lf 9298140883638609985564) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 13288874004) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302006923448) (lf 1098993765584617492) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 990895282853224588) (lf 1144006672785104936) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105535) (lf 8855274917277769089064) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 108864805044257) (lf 6376054815) (lf 6376054815)) (node (lf 3260675) (lf 9076680879959936892964) (lf 3260675) (lf 3260675)))) (node (node (node (lf 84122371432581) (lf 3506479) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121808009) (lf 7896107262643771342864) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432133) (lf 9150539933640156676168) (lf 14027432133) (lf 14027432133)) (node (lf 9150634525732254580904) (lf 6125012663782550487052) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927837191354318991) (lf 3178861) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12282405011) (lf 6641584557038233780252) (lf 12282405011) (lf 12282405011)) (node (lf 46734814781461) (lf 1157515273583230988) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 1044943974731415566) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119307280507017) (lf 1134986279256612880) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124061) (lf 7379481342685233922078) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 882794047717539862) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663513274) (lf 891803995751104534) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 87421577519247) (lf 927837185984978990) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953868503918762827842) (lf 9150503889449974857772) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 778321) (lf 115462009528402) (lf 778321) (lf 778321)) (node (lf 3260685) (lf 7748515307749944885286) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1812045835) (lf 3195205) (lf 1812045835) (lf 1812045835)) (node (lf 1342130966965354506) (lf 6862900447727854010392) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 1695943) (lf 9150548947436481200212) (lf 1695943) (lf 1695943)) (node (lf 13429788191944845393964) (lf 8560172032700990390284) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 6493974569610265067656) (lf 3162487) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134702859460773) (lf 8043591149838238384156) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269854716114) (lf 88520215658510) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684415537923153974) (lf 9224480000436622770190) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10404224882845128286218) (lf 774704902311346204) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091037) (lf 8043618172535514284062) (lf 16980091037) (lf 16980091037)) (node (lf 16846151899) (lf 945844442769276954) (lf 16846151899) (lf 16846151899)) (node (lf 139105067245757) (lf 891803996019539994) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1351717) (lf 1135019264605519939) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404100) (lf 9150666020136072118318) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2105561) (lf 141302814310504) (lf 2105561) (lf 2105561)) (node (lf 3326229) (lf 108864805371972) (lf 3326229) (lf 3326229)))) (node (node (node (lf 112709673787525) (lf 3539279) (lf 112709673787525) (lf 112709673787525)) (node (lf 846773498580074636) (lf 8043618169236979400728) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965201) (lf 10805583892) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695761) (lf 738668406630416398) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243039680132481045) (lf 3277179) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825655861) (lf 7822320292945868685340) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 1157552657113350158) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372063017957162926262) (lf 108862791532564) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15944730714125) (lf 810734798842003486) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 9371927861033094037534) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 141298250907684) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 9002956948562189631514) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026915284316102788) (lf 5829855753602429288464) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 99135754527527676485861384) (lf 8855337975369133785142) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 891797397741715464) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 1098993771087822930) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 13221568645) (lf 3522857) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 7379454313390888255504) (lf 57727112241161) (lf 57727112241161)) (node (lf 14631420108) (lf 8043708259921224646714) (lf 14631420108) (lf 14631420108)) (node (lf 128108608430249) (lf 1044909887589253128) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25840603750411) (lf 3490145) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583703057) (lf 7379409283991684235292) (lf 7583703057) (lf 7583703057)) (node (lf 120410819158163) (lf 1098966828892192776) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528305913909) (lf 9002749776382260445198) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 819742003801809042) (lf 774698305241579536) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341787) (lf 9372062967922403770396) (lf 4228341787) (lf 4228341787)) (node (lf 5973385289) (lf 127554154201108) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979451) (lf 134148204101652) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882915351) (lf 900814488306475052) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105533) (lf 9371846801737359360040) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 945863684692525124) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 108862657888292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187370117) (lf 3506487) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034123428) (lf 9371846788543219826704) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832738445) (lf 9372026963314640552008) (lf 14832738445) (lf 14832738445)) (node (lf 893035) (lf 9002704739286475030540) (lf 893035) (lf 893035))) (node (node (lf 26939175854093) (lf 3342701) (lf 26939175854093) (lf 26939175854093)) (node (lf 133053390684306) (lf 9371702679952213475356) (lf 133053390684306) (lf 133053390684306)) (node (lf 64327135043605) (lf 108862456823820) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 1126008768024231950) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 972878685320454280) (lf 774702703288090648) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094009373) (lf 7822230222052832739358) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 1044923634303172630) (lf 1794139) (lf 1794139)) (node (lf 1144052310303523002) (lf 1044943975268286486) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 8191210140627843104918) (lf 1135002771931029550) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 9372026947921477763116) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056857) (lf 13288874092) (lf 1056857) (lf 1056857)) (node (lf 3244303) (lf 945864784539697190) (lf 3244303) (lf 3244303)))) (node (node (node (lf 221195) (lf 3342661) (lf 221195) (lf 221195)) (node (lf 7315234853) (lf 6641584554839210524696) (lf 7315234853) (lf 7315234853)) (node (lf 1695887) (lf 9150666042126304673878) (lf 1695887) (lf 1695887)) (node (lf 17114734767) (lf 108861047275532) (lf 17114734767) (lf 17114734767))) (node (node (lf 7674638256168252833928) (lf 3277175) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437260579666835849238) (lf 7379517370382741323804) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1761367) (lf 725164211931660302) (lf 1761367) (lf 1761367)) (node (lf 140204444672215) (lf 882790193923571732) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 87421711769747) (lf 900805692213452828) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341883) (lf 9371783745845017919518) (lf 8523341883) (lf 8523341883)) (node (lf 16846119067) (lf 141297579819034) (lf 16846119067) (lf 16846119067)) (node (lf 1153060609204125884) (lf 7748515301152875118618) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 160531650773029) (lf 1117005965339246659) (lf 160531650773029) (lf 160531650773029)) (node (lf 127008023060679) (lf 7822239241346715402292) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445732885817342951584) (lf 141303619682412) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326231) (lf 945863681135755332) (lf 3326231) (lf 3326231)))) (node (node (node (lf 95118293049477) (lf 3293523) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142112670088899641358) (lf 8043681219631762702360) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448465) (lf 1157502079175065608) (lf 14027448465) (lf 14027448465)) (node (lf 16175145169) (lf 945833992576466958) (lf 16175145169) (lf 16175145169))) (node (node (lf 47830836387863) (lf 3391869) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639541) (lf 7822338307344378200092) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631447) (lf 1107974028549603342) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528440393817) (lf 1098969576328445972) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 51129237069837) (lf 954849988058832926) (lf 51129237069837) (lf 51129237069837)) (node (lf 516157) (lf 7822203205952626606120) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 1157562554194542628) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 9003056027753991962650) (lf 1056889) (lf 1056889))) (node (node (lf 30239724216359) (lf 7822104113566684741648) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 9371873831031705026614) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 9076491713382424199176) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 1099005865715728488) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 882795696314450053) (lf 3260715) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 89464347826477860678565896) (lf 7379481334988652527632) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1786062) (lf 9150566947541339553850) (lf 1786062) (lf 1786062)) (node (lf 128108474212521) (lf 891790800940285964) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961593105864873598986) (lf 3195235) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16174686383) (lf 7895918118056491204636) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970954121427) (lf 1157503178955145228) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1675405039931916340) (lf 9002758783581515202574) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 963870386419851410) (lf 900799095143686160) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107355) (lf 8043537107742221467678) (lf 12685107355) (lf 12685107355)) (node (lf 5973286937) (lf 141303619682324) (lf 5973286937) (lf 5973286937)) (node (lf 69827243630651) (lf 1126035154961088532) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 34636696838159) (lf 963864884029186092) (lf 34636696838159) (lf 34636696838159)) (node (lf 1450145) (lf 9372026945722454507560) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 107762944933956) (lf 14967038159) (lf 14967038159)) (node (lf 3514795) (lf 8560235096289913225252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261177481) (lf 3375425) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118009301034107016) (lf 9372026932528314974224) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 183624750727247) (lf 9298113888429124780108) (lf 183624750727247) (lf 183624750727247)) (node (lf 68726792478765) (lf 7748371178268217606156) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44531361882121) (lf 3457393) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716799950966136868) (lf 9371720694350722990108) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704738771155) (lf 1044923633632083980) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298262528114529304756) (lf 9224317870850037137422) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 50029859676187) (lf 927825091357073432) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 7379517371482252951582) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694811) (lf 1098966829831716886) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732019293) (lf 9002956946363166375958) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270367) (lf 900822184887869498) (lf 270367) (lf 270367)) (node (lf 117111478853765) (lf 9150404811357684154414) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827025) (lf 135253219090550) (lf 1827025) (lf 1827025)) (node (lf 3408145) (lf 1107994371125329958) (lf 3408145) (lf 3408145)))) (node (node (node (lf 42334217707533) (lf 3490121) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 7379481339386699038744) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465225) (lf 9298276025712291807322) (lf 5436465225) (lf 5436465225)) (node (lf 15503843503) (lf 9224317869750525509644) (lf 15503843503) (lf 15503843503))) (node (node (lf 1269907) (lf 3424633) (lf 1269907) (lf 1269907)) (node (lf 12819292327) (lf 7600896313666168111132) (lf 12819292327) (lf 12819292327)) (node (lf 52232641470487) (lf 882794047180668942) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310421719) (lf 1098962979258581012) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 120407194820755) (lf 963856087936163868) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341871) (lf 8043699237328807100446) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 1157562553523453978) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186634616894) (lf 945864783734390810) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905692598437) (lf 1080981565829988419) (lf 125905692598437) (lf 125905692598437)) (node (lf 126458200129735) (lf 7822338320538517733428) (lf 126458200129735) (lf 126458200129735)) (node (lf 1990885) (lf 891790800671850504) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 1044942872938086468) (lf 3490073) (lf 3490073)))) (node (node (node (lf 774704907479523460) (lf 3473749) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819226791) (lf 7822338305145354944536) (lf 12819226791) (lf 12819226791)) (node (lf 16174948553) (lf 141296371138568) (lf 16174948553) (lf 16174948553)) (node (lf 16846332147) (lf 1125977980355641358) (lf 16846332147) (lf 16846332147))) (node (node (lf 1252047977422454807) (lf 3506557) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639157) (lf 8043708243428550230044) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 88521021014036) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955258445145505848) (lf 115462009143316) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280084) (lf 1134993975838007326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499769) (lf 7822230227550390878248) (lf 499769) (lf 499769)) (node (lf 14832738461) (lf 945847192018108454) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 7231871364596804927524) (lf 2105593) (lf 2105593))) (node (node (lf 161631833538599) (lf 6862891436130552741904) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107132035269) (lf 9298122883533751631926) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892519) (lf 891803994811580424) (lf 1892519) (lf 1892519)) (node (lf 3227941) (lf 137452242026604) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 40134926016521) (lf 3391789) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402149) (lf 9371765723749927010320) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 9372026955618059157562) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 738667307118788620) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198828687) (lf 3342691) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879653521) (lf 9297870667660967264284) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970954113170) (lf 1157507577001721868) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 139104933028053) (lf 882783599538503694) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 31337759285257) (lf 963849490866397200) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004373065261210) (lf 7600833264370896437278) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 738678859641421846) (lf 16711885015) (lf 16711885015)) (node (lf 13946306040904549089338) (lf 9002704744784033169430) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 86441664234464075638292494) (lf 1135001672419401772) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 565315) (lf 7896026213243641315372) (lf 565315) (lf 565315)) (node (lf 14966972575) (lf 1157560357318737988) (lf 14966972575) (lf 14966972575)) (node (lf 3211529) (lf 1044925280752042020) (lf 3211529) (lf 3211529)))) (node (node (node (lf 900812294115631236) (lf 3506497) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7181033483) (lf 7379400274593406222360) (lf 7181033483) (lf 7181033483)) (node (lf 1712335) (lf 9372062994310682837068) (lf 1712335) (lf 1712335)) (node (lf 62129722466349) (lf 7748380185467472363532) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072136) (lf 3178869) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 8043564128240474112028) (lf 12685058213) (lf 12685058213)) (node (lf 134704738771141) (lf 1157559254048997388) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827109511223) (lf 1107963581578444814) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 32437673615371) (lf 1116976278525206552) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685058205) (lf 7527109338470707314718) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439131) (lf 1157515274522755098) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 7231862351899992031258) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319071) (lf 1117002666804314179) (lf 1319071) (lf 1319071)) (node (lf 125908377182341) (lf 8855337970971087274030) (lf 125908377182341) (lf 125908377182341)) (node (lf 1810641) (lf 1157552661676752978) (lf 1810641) (lf 1810641)) (node (lf 3522833) (lf 1044926380263669798) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9887797121270329483274) (lf 3490125) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 103365905588388) (lf 9297969744653746339864) (lf 103365905588388) (lf 103365905588388)) (node (lf 7583965261) (lf 9372081028500401651824) (lf 7583965261) (lf 7583965261)) (node (lf 131956832059566) (lf 1107962482066817036) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 46731190542357) (lf 3539321) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577388695) (lf 8855274910680699322396) (lf 16577388695) (lf 16577388695)) (node (lf 12617996333166656897046) (lf 108861181665294) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 9372063017957968363734) (lf 108862657298452) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 981886983952629915) (lf 1134992876326379548) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 8043744273325080887326) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 141300533067812) (lf 6241820701) (lf 6241820701)) (node (lf 17114816735) (lf 1107994370320023578) (lf 17114816735) (lf 17114816735))) (node (node (lf 125906229502117) (lf 1135039055815114819) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532535098593321028) (lf 9371900851529957670964) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638241477) (lf 747672307484491784) (lf 15638241477) (lf 15638241477)) (node (lf 3293467) (lf 9224471022924181962820) (lf 3293467) (lf 3293467)))) (node (node (node (lf 918828892453707908) (lf 3473751) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450033) (lf 9372026936926361485336) (lf 1450033) (lf 1450033)) (node (lf 50033618231379) (lf 882794046778015752) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 9224047654872394416142) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834835) (lf 3408255) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622761) (lf 9371900838335818137628) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 91270269943828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641238745) (lf 135253218738196) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 121508719730829) (lf 900812289283219496) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564861) (lf 9150404808059149271080) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 1157559255793827878) (lf 8523604059) (lf 8523604059)) (node (lf 3195139) (lf 7748515306650433257508) (lf 3195139) (lf 3195139))) (node (node (lf 100067236446375) (lf 8043483056850111528976) (lf 100067236446375) (lf 100067236446375)) (node (lf 128106595131529) (lf 9372026953419035902006) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 945864782526431240) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 1044950569519480914) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1196164) (lf 3424553) (lf 1099005860212736104) (lf 1196164)) (node (lf 1384489) (lf 7526983229984559317008) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 9150485882748046737466) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551554600) (lf 945830695786921992) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 25840603766799) (lf 3408225) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703085) (lf 6641539521041959993372) (lf 7583703085) (lf 7583703085)) (node (lf 120410953392339) (lf 1157540562082611208) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 891802895702589454) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 684626312694005776) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622809) (lf 9371927859933582409756) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 17248600084) (lf 5973401673) (lf 5973401673)) (node (lf 9445854496202495295672) (lf 1108000964973576212) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1302559) (lf 783720897659125804) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 9150422822457658785832) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 108864805806148) (lf 8523604047) (lf 8523604047)) (node (lf 3293443) (lf 9224254832549881741348) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92918464454789) (lf 3391797) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168319113) (lf 8043681215233716191248) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432077) (lf 9150548940839411433544) (lf 14027432077) (lf 14027432077)) (node (lf 9150666052579047833768) (lf 7231817308207136849932) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113261375897743) (lf 3244397) (lf 113261375897743) (lf 113261375897743)) (node (lf 102266796671122) (lf 6862945485923151052828) (lf 102266796671122) (lf 102266796671122)) (node (lf 64327135158293) (lf 747686058225090572) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461493) (lf 108861181493262) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 828750302635278472) (lf 1143993478645571600) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107771) (lf 8043564129339985739806) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 108862456905750) (lf 16711885001) (lf 16711885001)) (node (lf 9372081034555501002938) (lf 891820488425766934) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 122606218043535) (lf 963865983540813870) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459208065542299714) (lf 9371864818334892130348) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 761945) (lf 141301338652754) (lf 761945) (lf 761945)) (node (lf 3293453) (lf 8560172046994641551398) (lf 3293453) (lf 3293453)))) (node (node (node (lf 106507) (lf 3227973) (lf 106507) (lf 106507)) (node (lf 1342130966965370890) (lf 7379409281792660979736) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 13893165199) (lf 9298122900026426048596) (lf 13893165199) (lf 13893165199)) (node (lf 17114734823) (lf 9002893890470824935436) (lf 17114734823) (lf 17114734823))) (node (node (lf 7674566190327676371080) (lf 3211639) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1098981675520925860) (lf 9150395794262824747036) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098997070630109380) (lf 141296773791758) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1684412239320891446) (lf 693636807732150292) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10404368998033204142090) (lf 810733699330375708) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341815) (lf 8855274911780210950174) (lf 4228341815) (lf 4228341815)) (node (lf 14967070875) (lf 1157540563290570778) (lf 14967070875) (lf 14967070875)) (node (lf 1153060609606975708) (lf 7748380193164053757978) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 29140078370853) (lf 1144026463994478659) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276964839556) (lf 9372026949020989390894) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1777825) (lf 1157559260223012968) (lf 1777825) (lf 1777825)) (node (lf 3211543) (lf 1098987173883838532) (lf 3211543) (lf 3211543)))) (node (node (node (lf 95118293082253) (lf 3162451) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 7527172385566955733016) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 17247862817) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161132188794928) (lf 747675606019375118) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1243039680132513813) (lf 3309947) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3825655833) (lf 7896107269240841109532) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 88520216379406) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372058511608756486326) (lf 945847186716147732) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 33537051025429) (lf 837756396606275614) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 9372026940224896368670) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 1157559255659610148) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 9076743924857162055706) (lf 2105473) (lf 2105473))) (node (node (lf 1026919682362613892) (lf 6346364587667236257808) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912455614661) (lf 9150485880549023481910) (lf 114912455614661) (lf 114912455614661)) (node (lf 1099005867796758692) (lf 7748326140072920563720) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3490077) (lf 1108000970342580306) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 11074117765) (lf 3162411) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 9150341744470226436112) (lf 26940786647049) (lf 26940786647049)) (node (lf 14631420108) (lf 8043735281518988918842) (lf 14631420108) (lf 14631420108)) (node (lf 132506789388489) (lf 1098953083654602760) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43433863667727) (lf 3514795) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702701) (lf 7526983236581629083676) (lf 11879702701) (lf 11879702701)) (node (lf 133605361377491) (lf 1157559253780561928) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329169461) (lf 9224110705267177717774) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963857191877664914) (lf 783705504496336912) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 67624193450011) (lf 9372080982320913285148) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901717) (lf 141302814277652) (lf 8120901717) (lf 8120901717)) (node (lf 68727732002907) (lf 135247849947156) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 34636696870927) (lf 918828887084392492) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515697) (lf 9371864816135868874792) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 1157540566109143108) (lf 14967070927) (lf 14967070927)) (node (lf 3416479) (lf 1098987171736354852) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261111941) (lf 3359035) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560081976655523119240) (lf 7822338300747308433424) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724033677) (lf 9298276015816687157320) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007723) (lf 9076491715581447454732) (lf 1007723) (lf 1007723))) (node (node (lf 44531361898509) (lf 3285391) (lf 44531361898509) (lf 44531361898509)) (node (lf 133053390700690) (lf 6420241642551826022428) (lf 133053390700690) (lf 133053390700690)) (node (lf 102762974726248130400632900) (lf 141300532871180) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040563618513076) (lf 8560235084195285319694) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1269787) (lf 783709902542848024) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 8043591150937750011934) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 1157552657650221078) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072701) (lf 108861718364182) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104910) (lf 954862082686738484) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840344261) (lf 9372080991117006307372) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194915959185433296928) (lf 17248600172) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260687) (lf 1044943976342028326) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155085) (lf 3375433) (lf 1155085) (lf 1155085)) (node (lf 4094009357) (lf 7379454317788934766616) (lf 4094009357) (lf 4094009357)) (node (lf 13893165199) (lf 9372026971011221946454) (lf 13893165199) (lf 13893165199)) (node (lf 16174932143) (lf 1098987170125742092) (lf 16174932143) (lf 16174932143))) (node (node (lf 10403111059) (lf 3309943) (lf 10403111059) (lf 10403111059)) (node (lf 12416639143) (lf 8043600157037493141532) (lf 12416639143) (lf 12416639143)) (node (lf 48934106587159) (lf 738678859104550926) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204444672183) (lf 108861986127892) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102815008792731) (lf 918820090991370268) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309023) (lf 7896107270340352737310) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 1098966830100152346) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 8560172040397571784730) (lf 2089087) (lf 2089087))) (node (node (lf 160532187643941) (lf 1144027563506122819) (lf 160532187643941) (lf 160532187643941)) (node (lf 1035945575865450695) (lf 9371765743541136310324) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 876611) (lf 137449758998636) (lf 876611) (lf 876611)) (node (lf 3408153) (lf 9002956971651933814852) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112710479093893) (lf 3342675) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 8855337958876459368472) (lf 11879702695) (lf 11879702695)) (node (lf 14027432137) (lf 725157614459142152) (lf 14027432137) (lf 14027432137)) (node (lf 16174948529) (lf 1044913185855012878) (lf 16174948529) (lf 16174948529))) (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825541145) (lf 8043699236229295472668) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 1125988427059118094) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393785) (lf 108864805044244) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 51129237020685) (lf 963857187447791646) (lf 51129237020685) (lf 51129237020685)) (node (lf 516153) (lf 8855220874082240544808) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 882796797234806822) (lf 16980353237) (lf 16980353237)) (node (lf 1056881) (lf 1098962979259252762) (lf 1056881) (lf 1056881))) (node (node (lf 1324087980348211239) (lf 8043465042451602014224) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107668906183) (lf 9371900852629469298742) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 7231862342004387381256) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 1126027463480000616) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1122313) (lf 3309867) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 7379508356586416799760) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 9298140900131284402234) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 7748272099076415275020) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938927759) (lf 3228003) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686313) (lf 8043492070646436053020) (lf 11879686313) (lf 11879686313)) (node (lf 981902380739747986) (lf 88520081440780) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1675407238955171892) (lf 891820487888896014) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1253401) (lf 918813493921603600) (lf 1253401) (lf 1253401)) (node (lf 16845873339) (lf 9150341752166807830558) (lf 16845873339) (lf 16845873339)) (node (lf 8120901657) (lf 141303753916436) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 7231817313704694988822) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882882575) (lf 981879282807103532) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105521) (lf 9372062974519473537064) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 141300398391364) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 945846088949710884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 3408193) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154485259) (lf 9372080975723843518480) (lf 3154485259) (lf 3154485259)) (node (lf 183623811194894) (lf 9371900864724097204300) (lf 183623811194894) (lf 183623811194894)) (node (lf 59930564993069) (lf 9002749775282748817420) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 44533509398537) (lf 3482023) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025198314593222676) (lf 6862972507520915324956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330785989) (lf 1157552656979132428) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040562678857908) (lf 1044913186124136462) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 32437539397643) (lf 954846689523949592) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685107357) (lf 8043600158137004769310) (lf 12685107357) (lf 12685107357)) (node (lf 12765570287955625000986) (lf 1157560354231730198) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 68727732019261) (lf 9076743922658138800150) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270365) (lf 927851479636181059) (lf 270365) (lf 270365)) (node (lf 125908377247941) (lf 8043618181331607306286) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105567) (lf 141303754571894) (lf 2105567) (lf 2105567)) (node (lf 3440913) (lf 1126008769634844710) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42334217805837) (lf 3539273) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 7379508360984463310872) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965263) (lf 9372081016405773746266) (lf 7583965263) (lf 7583965263)) (node (lf 17114456239) (lf 1044912086612508684) (lf 17114456239) (lf 17114456239))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 16577454263) (lf 7822257242551085383708) (lf 16577454263) (lf 16577454263)) (node (lf 65426781003799) (lf 1157532865903755278) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805995245751) (lf 1107970178647539732) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 120409073901723) (lf 981870486714081308) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 9371864810638310735902) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 747687708901818404) (lf 6241869853) (lf 6241869853)) (node (lf 14093889002893577273406) (lf 1044943975536721946) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 99517145063557) (lf 1135024762163740739) (lf 99517145063557) (lf 99517145063557)) (node (lf 126458200178887) (lf 9371864822732938641460) (lf 126458200178887) (lf 126458200178887)) (node (lf 1990887) (lf 7748272096877392019464) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 9224416979728653418564) (lf 3522841) (lf 3522841)))) (node (node (node (lf 918820095555379332) (lf 3539285) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11745419407) (lf 9371864807339775852568) (lf 11745419407) (lf 11745419407)) (node (lf 14027399313) (lf 725162012505718792) (lf 14027399313) (lf 14027399313)) (node (lf 16443662547) (lf 891795199121080334) (lf 16443662547) (lf 16443662547))) (node (node (lf 1252047979033067543) (lf 3539325) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639145) (lf 8043735265026314502172) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 141297579147284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955257345633878072) (lf 127556637229076) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280076) (lf 1144001175226966046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 7379517376979811090472) (lf 499761) (lf 499761)) (node (lf 16980353181) (lf 1157540564095877158) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 891803996690628644) (lf 2105585) (lf 2105585))) (node (node (lf 100617059377319) (lf 7379400270195359711248) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455598217) (lf 9371909859828724056118) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 891820487486242824) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 1108019662040252532) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 40134926082057) (lf 3457325) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 7379535378184181071888) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249052440094493409292) (lf 9372080998813587701818) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9150666052579048063176) (lf 882782497342128140) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 95668115996815) (lf 3178857) (lf 95668115996815) (lf 95668115996815)) (node (lf 16174686377) (lf 9371657643955939688476) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 725164211797442572) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 9002893891570336563214) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252200188107210772) (lf 981863889644314640) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 8043555122140730982430) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 1157515274254319638) (lf 14564384921) (lf 14564384921)) (node (lf 139105067032763) (lf 9076491721079005593622) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798358) (lf 1144008871808360492) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 680003) (lf 9371765739143089799212) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 1126007669787672644) (lf 17114587295) (lf 17114587295)) (node (lf 3326217) (lf 1098968476817391652) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900812294652502148) (lf 3522881) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1342104577880981514) (lf 8043483061248158040088) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14027448463) (lf 9372081008709192351820) (lf 14027448463) (lf 14027448463)) (node (lf 68726792233005) (lf 747674511205515276) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849055752) (lf 3277173) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16443220149) (lf 6862999529118679597084) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206597) (lf 1107974028415385612) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440148023) (lf 1125977980356362254) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50029859659787) (lf 1134990677303123992) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091061) (lf 7600896314765679738910) (lf 16980091061) (lf 16980091061)) (node (lf 16846135515) (lf 882794047985975322) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658288700) (lf 891802896507895834) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319069) (lf 1135017065582231619) (lf 1319069) (lf 1319069)) (node (lf 1026937276964864197) (lf 9150485876150976970798) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2105565) (lf 115459526328402) (lf 2105565) (lf 2105565)) (node (lf 3178773) (lf 1098969576329019430) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9887797121271134789642) (lf 3359055) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 96768634421388) (lf 7379517368183718068248) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436448785) (lf 9372081032898448162936) (lf 5436448785) (lf 5436448785)) (node (lf 139654084542638) (lf 1125976880844734476) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 9150422815860589019164) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 141300532887566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372063017957968363702) (lf 945846087204503572) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 981886983818403986) (lf 1144000075715338268) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325179) (lf 8855419026968287068190) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 945846092506480676) (lf 8389369933) (lf 8389369933)) (node (lf 17114816703) (lf 1126008768829538330) (lf 17114816703) (lf 17114816703))) (node (node (lf 125906229436549) (lf 1144046255204073539) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101460473106039078920) (lf 9372026952319524274228) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15638241445) (lf 108860778119176) (lf 15638241445) (lf 15638241445)) (node (lf 3375389) (lf 9224480030123436720196) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7527046286980976582788) (lf 3539287) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288719405) (lf 9372080980121890029592) (lf 3288719405) (lf 3288719405)) (node (lf 12470404365078758056002) (lf 1157532865501102088) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 2023667) (lf 7231817309306648477710) (lf 2023667) (lf 2023667))) (node (node (lf 118207768879251) (lf 3441023) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 8043744272225569259548) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 141298384551956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360920) (lf 137452242026516) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 990879889489084556) (lf 1080956277062393896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564857) (lf 9371765736944066543656) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 1157560355305472038) (lf 6376087583) (lf 6376087583)) (node (lf 3219847) (lf 8560172045895129923620) (lf 3219847) (lf 3219847))) (node (node (lf 1035927981531660455) (lf 9371648630159615164432) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560262142083443769540) (lf 9372062982216054931510) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 1044943974328762376) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 9076843034835289964626) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p34498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc43ba8bff0b8a0e641c982f3226a446289cc7710eea2ffc5f7850f0ee63004344877717fa44dc31c8beb0c762e7c3b38397071a1bdc46a87910f6e44e464487fb191e28742ed828d0d6e1ab489385d704ca074c31051398ee21dd45ff8bef0a1e1dcc60086890ece1bdc46c8793101223543c887b70eee2ff489b863917d618ec5cf85c90b7e0e5c1c69131224e10c413283af07fa07146e382150d6e074c5bf5127809e01ac50e81bb224d44de6458dc507e636ba89ac2f105e62dfc01b8a60a2671a1c265513185160a345bf8035143944be2e28399072604b2896c7710eee2ff43b98c01075a2fac31c8c8b07fa3712895c12f0ee21dd45ff877717fa1dcc60087670b9217142df8399071a132c0c0868715a21bdc890816511aa18ec31c8791173e2fac3db843100d62874894c28d224f119405f512586561d0a891cad100e60612890c3310ac61bdc3a1911f91a6447647788eca2371fec50e8019223304b453047fb8b920e641cb806b019907266b18d930ff6072288bc7f9222b220c4255075a22a2f3a3fdc7fb20ea0eaa884c7730ee230043ba8bff17de1a248849044a22b074c16351138f2e1f5a888c563066205da68bcd170dd6343a5f6cbed0b122ce2887c5d11086443646f8892a20f32e41258d64a08b1dc41c685bf073206145688d15220e41140035109997a1dc4885910915a1442e2df8399071a0612884c0d51aa2059468a50458ee217141cc8393208a002c5f7812d01ba2982883ccbd0ee20e5c1c68d6704b6092c5cf510599d61dc42e48399072e323c06580ab1439440e341831b01aa0aba880c5d5205d43fe2f1903b8cf240ea435c4850f0b000c43588af0f0943f62f88658a1f70c6c0ac50f98be60f5a87bc1a502b521a680e8868a1eb17242e28011001210223bcc00300461e6c3bc50f38ffa1e6e46f879aa1e301840c250ef89e20f5a876c0d7000d43ae15981d0a1d31dc42cd85cca1cf1db428485790b5d436623790d8a187430c0bc50e58ee2196a871c3850b6e06ba0a8c151000d43860df8180a1bf16bc3aa88f91109437619e81bf02a6060286bc1bf0ad6435a86dc28f04c143661d68400a1af163c2e650d58a421312869c4690b1e33ec2e6840b0a420f1a338c77708ea19c2655cca919560e6a868c5b70b720e6a867c7770ce133ee2b28567078d33e667d8cf90735433641b837aa02b174480a8242a1970ab4342867909894306860837a8dcb074c11a46e18dc2175c37250c98cfe0ab2863c797112143163c888d4a18716bc3f088ef110d2236477887090bb1e5444685ae9043157c31f825508462084447885ca18320d447cc8fb11f11f1e47087c68fb3232c3ec50bf8bba0f1285ec3190d060b5415450bb86320b5485cc683055d42de30e8706a16b0a5c19d81d319473294651839aa1670a5c19d8d6d83a6096a6b5cd6b1ada0e6a858c1c1025617141cd50af82f20adc3f1882991ae20a2856c5ef0bb133fe19d82970735049e0e08126835306f40d44cfd99fa33fc1cd4a41837a070452050ab8fb622bc40a50a98d061762095c1c10255429e1ad831ca14b06f41ae81a8a14717cc2ec50a18be2176284fc8010eb3232c3d644d58ed2160c3ac44cf89aa133c2d7509d8eb617c4373482f91f620ba76fc0d91dbd426e3b48758a1331dac2b1837b02f220dc84bc8ef0fc142563b7866906f622d445b883a8c831dac3b78640a12723bc45850919196238a847c5e30bb1423633f85d890f323ec43c485f91f6217a845c80f114b237c4525089901e1dec4528644a10f41340f84895912a17423e4c8af0f9142162df85b701b203542a750838b9216fc003800d210300242184b87872e0e34009801104c92e163bb8775170e2e042ff8b84a0e707ac3bb8771072e0e1483986590cb6113413d507f809609ac123507da07e1ff283dc4ad184941e63c087d8a0ef003c0034c4d8eee1dd4626478d8f1a206283ac78d109941ce2f987730ee21a0c3918d4320e60e7c2a48da6a0e71dcc3b886830e4a17cc026830920e6407c3168daea0e717cc3bb877104ce09ac32f844d19bd20163c688048f5723843d5507180160792837c5e90c3d41b63c28002a0d700340034bfb8eee1dd4301860517f531363018605189941a6022906787564196421877b20c71de40015061902607343c187f4a0bf1e343fd505d802210ac1e3505b873e120a82cc1d120af40fc4075055a06a219a812c003204a07423dfc8df0f7d414e0228165029121b6441886c913322642e850518ba2120c44cc899209f22bc435504d8ba21ffc4708894a0970044003504981be3452823c5d30eee1dd42e485c50bda100431450458b8a16fc00984caa087059407350419132174281fc8df0fe11e8646f87a08f03232c3c0503d8492405c1224bc98d822f2281dc7750ee60b04357477f90221dfc3ff81f0a0731dfc3ff81eea06f1e04001503591be210a819c7750ee213bc36e50318182028a817c0d9055d408681087fea05b174444d87878f121e1c001502b81a2001a814c1cf204f000c812c7f111be1de2811c16500bd40863bf877d8efa000a80fc5d1202a091a80ec8cb1025404e0269013048d406e3c19019912e174280bc5d1202b204c4658896a02707d4808c811201f23843ff500d8bf21b7a23fc39f08fd402e230828b0c0619a2804c3c907fd) (ReplayFast.packedGroup 6 0x16fc1cc8393099613140948b8717ef034c0034bef839210843b8877717fa1dd45ff83af17d217fc3b98c010b8a16fc1cc8393071a2e7c31d8dc51b9a1a2c5e784cb058e04b42ee800d045207920e4c7710eee2ff43ba8bff075e2fa42ff851308c21dcc60087670b8a16fc1cc83930d0e07242ed861f0bae1abc5f78b9f050e18ec197866b116222cc3c7879111da23543a186f70ac615542af82f315a22fe45f58a6121ba420c0964bef8392176c3ba87730eee0ebc30f85d70d5e18a41cb838d17db074c12e4b39809e1dc43bb8bfd0eea2ffc1d78be90bfe144c230876705e61bdc46a8791167206e43db8ad100ce287414680be9673013c3b8877717fa1dd45ff83af17d217fc289877318021d9c8908b390c7228740358bea936717141cc839317d907263438421093e1dc43bb8bfd0eea2ffc1d78be90bfe144c3b98c01136617242df8dc50c7618e45cf8beb17de10c4027806b00e628745688b3905e20bb45bf8bcf03a607225f7c7710eee2ff43b98c010eea2ffc1d78be90bfe371431c8beb08561dc43bb8bfd0eea2ffc1d78be90bfe1dcc6008dc50c762e7c211c397071a0982210c7710eee2ff43ba8bff075e2fa42ff877318022fbc344842117ee00140088b87208a2e7c211863b1b892fde1e290bf0bc2371a210c7730ee230043ba8bff17de1a243bb8bfd075e2fa42ff85c90b7e0e4c1c6842117d610c40278d510846373431d8b9f00d601cc50e8ad117ee0bc4176907516fd35462df85c90ee21dcc600877717fa0ebc5f4842117d610c4027877517fe17fc2e283990726371431d8b9f00d601c40398a1d15a22fdc1798a6117db001c068812888471ddc3ba87730bb61ab42eb861e884318e41d18d96875f1dc43ba8bff0eee2ff43b98c010b9217142108017075e2fac31c842317de1a246e6885b0812365c2ed86ad0cee37042528d1090b71dd43b985e12231108e2e48421002e17145f684070bfa446c1d087710eee2ff41d78beb08ba1dcc60086390abe1dd45ff876707260e34884804f0846216442d878f0f2622c4479866b06ee0a1c1458743173e2dfc343868b20e92fb688d83a10ee21ddc5fe877318020ebc5f5863918ce11742af8421002e1dd45ff8767072e0e4c1f58dc50c022dfc11985fb040a442402784231aa221643c78887116216bc5f68a1d051a199a5f6c7710b920e641cb80cb0136025c5f651098ee20ebc5f58421002e17241cc8397019a442450e511b8842005c2e285c908021dc43bb8bfd0ee630041d78beb0c7216fc1cc83931a2204b42618a61023234cc0698d6d89e204421d7c421002e1ddc3ba85c90b8a16fc1d78d6d075a102482386210bb6132a6b6c7710eee2ff41d78b7f0842005c3b98c010b8a0e641c98d6d0c76446c5cf4d6d8ee61dc4600877517fe2fbc344877717fa0ebc5bf86011b8a37342ed9122875f108400b87710b9217142df839907260e341d78d6d0bfa10241d683b117de34440968a6101ba04645688d330302441606780069adb0ebc6b68dcd1b8a185488291238eea1dcc88cc6790d5944161d78dc50c2a18346b68dcd0b8a16fc1d684c3218719dc2ec4d6d8ee21dd45ff8773180217142df86870d122fbc1d684ca875f108400b87710eee2ff43b98c010b9217142df863b22762e7c3fd8a1d075e10c4204804f00e617f45688bf717de35448998b389aa3108400b87710eea2ffc2e283990726145c88c4b398ee61dc460083310ac61ddc5fe8465051a06ec3ba8bff0ece0e6459c4bf78ee61dc460083310ac61ddc5fe8465051a06ec3ba8bff0ece0e64344850f16731bdc46988d50f1e1e443f087b7111205dc05d85af025e064404090e316710ebe3b8877717fa1dcc600863b173e44ec21080170eea2ffc3b385c50b7e0e641c9838d07420eb45f786890a1e156c1d785fd0dee234c3c78871096204b453080dd22450ebe3b9877118020eb45f7855b0eea2ffc287868907620ebc3bb8bfd0842005c31d8b9f0ff6287423281bb0ece17242e28399072e0e4c1c68407046a08cc0e985fb040a2f3c35b832b04ee0984675910500e6001c56880d501c2354487190c303222ce2210c7710eea2ffc3bb8bfd0ee630042e485c5072e0e4c5fb85fd0c022dfc2108c8b081208d431d86390bca2e7c5f581d3075a2f3c35b868b191d10863b8877717fa1dd45ff8bf70c022dfc3b98c01226200dc01a8a61143a06e42328d6d17d6157c31c9109009e02fc3da878f10b21082884c7710eee2ff43b98c010c7232e402991369adb1dc43bb8bfd0eea2ffc5fb860116fe00d450e803714c200bc89a91310b9216fc8978431075a0ebc6b69109173e014489bd10b15a144263b8877717fa1dd45ff860116fe1dcc1cb838d04ca44240e986b69adb1dcc3b88c010eea2ffc5f786890eee2ff41cb838d197232f431d86b71ada2e7a897c7710eee2ff4232877517fe145c0dc85bf07320e3402780bf0f6a1edc3dc878f0f221e4c3f087d11076222c090819915a244b60c0912b81aa001a0ccc0e90ee61dc460087670b6e0e641c28563066216bc0bb837b033204bc0d68b3897ef1dc43ba8bff0eee2ff43b98c010b9217142df91370c7618e45cf8beb227644e48968431009e01ac0398a1d15a206ec14685630662449c3da878f0fc205dc0bc912b0986142428b8bf714c21224841912ea277)) (q (ReplayFast.packedGroup 6 0x9540ee85fd029a1dd43b88c3d0ee630fc3bb8c390ece17141cc8393009e00248228c8b18c204b431d8a77174e145c17980630dee28c446e828d08ca02fc2d0c7970f7909560ee85fd029a1dd43b88c3d0ee630fc3bb8c390ece17141cc8393071a005c40e812d14ee145c17982551462018c0308ba715e618ec688912101b61a1c6a842558eea1dc461e83990726005c2e2881d025a29dc17985170022013c0ee87b50bfa271c3b98c3f0eee30e41468465003609542d08ba684ab1d9c31d82550cd6365c45983a70f22212c46a87890dee1fe434581ce903b0e5c0a687710ee630fc3bb8c39071a09945d388138c76441a3dac0170ee217242e28399072e0e4c3da80cd20e91ed63ba8771187a0bc4103801703ba17f40a68773187e1ddc61c87670b8a0e641c9838d002204b48238a770c42145c00c85db14620b1c031806117ae2e9c579868b0c7644823c1c019191107760a68b8703b916861c68397029a09720eec14d0ee21dd461e8773187e1ddc61c839707262e9c31d8dc50bfe18046108b8f046a00d40178a3116fe2bcc03c910a829b1dc43ba8c3d0ee630fc3bb8c392246003c0a68b8f0c0207745d381e50c76177c6e241dda1fe16840ee82490eea1dc461e8777187205345c78601138e1dcc61f87b5103a371431687311b9642a43b987710bae1c9439185d10612225c3c18813048a01342a68d4a903b1dd42d081dd0eee053489947b58b4207743ba8771187a1ddc61c814d171e18048998dc68b431dd43b88c3d0eee30e40a68b8f0c02448c0078773187e2f5c0f3868b0bc6177c6e3414da246013c0e287710eea30f43b98c3f0eee30e43b3814d1842144c23085ff04aa2e9c0e98bd70d160cac17686f7056a234a197c7750ee617142df86af0d6219dc2614255850e18ec19782550cd6424c40e414da246013c0e287710ee630fc3bb8c390b42005c01a8a3103760a3423280bf0f6a1e3c40e814d17ae074c5d3863b065e09520a6c7710b4200dc53b803514621dd461e8773187e1a2c0a645a1a246003c3b88775187a1dcc61f85c50b7e16843438689186e207e262881b81b2001a2d0d123001e013c0e287750ee230f43b98c3f0b8a0e641c98c0b14621684579807d0ac60cc40e98bd705da206c06d8bf8903706dc85745a18b920e5c1cc80cb0102448c02781c50ee21dcc61f877718721d9c2e285bf07260e340338ba7050e18ec1978c671916095440d881f0f321e4c3f488f3025a34440c0874314ee046409785a11a6606740d28b569817448c00780a91816074c03c4c0b8ee217141cc839317ae2fe40a6c7750ee230f41768773187e0cac891800f038a16fc1cc838d224e036c5798181029a0ad63c78827056905363ba8771187a0bb43b98c3f06561ddc61c828d03761d9c41b837b02a2001c605814d06962d5a893c7750ee230f428b82ed0ee630fc19587771872119414681bb2246013c0e287670b6e0e641c282b7104e1e3c3da87cf106e02ec08f837b010203a40ca81b116ad448e1cb838d04c21dc43ba8c3d0eee30e489185ff184218045c7913514621dcc61f85bf07320e345d3863b1972014489351358b920e641cb80350199449e0c28af2a247449c3b885df0eea1ddc2df8399071a06145799123226717a4310513191b21bda891c77122462f5c8938773187e1ddc61c85c907320e5c0e981d704522e9c0668b7f146144be2ef87770eea17bc10e8620a2471dd43b88c3d0ee630fc345912321fe3732891c7710ee630fc3bb8c39072e0e348915127871a0e5c3b8877718721dcc61f8dc5224718ec1308ba6a237443c1d5511991261742884c5090ded41d6518801917f141163ba8771187a1dcc61f8393071a1a1c3458d51858e2f5a5ffc7e111de1f3a5fec79311692fe60968a7697df0e4c1c68687058d2fae00782c697d30e4c1c682c6979f0e5c1c6800703b62e7e0048264970f0e5c1c6825c96ff058c124863b00a201fc65c4a618eee1dd431080370c3d18a63bb87751b8e359c11486278c52174c3134a1d8dee0f9446c87fb916e214a35bc6790d5d1ac635b85d50d6110860048006875f0e5c1c981c9845a08cc005800683331ddc3ba87730ee21d9c2e285bf18022ff45ff83af17d2118428985ff084207240cc8b9f050e18ec33588b30f22214450e87fb07c928765bf804f0ee22e1c53083af17d217241cc8397002e006c0668a1c96ff1dc43bb8bfd075e2fa4230877517fe17fc3b98c0103322e7c31d8767050e19ac458878f103a07246e6868b179e0cbc1c9838d04aa2ce60e282c683331dc40e4877717fa1dd45ff83af17d217fc3b98c0107260e3459c868b179e06645f586391b8a0b1c568c7770eea07740e986288ff70e8426541998ee21dd45ff8b8714c20bcc0dc83af17d2144c3bb8bfd08c21fec5bf804f00e601ac5688a1d051a449c3da87b70f721e3c3c887930fc21f4441d888b033204825bfc7fb0ee21dd45ff877318022ce43458bcf170e2984179877717fa0ebc5f485ff0a2611842e485bf072e0e342188265074207140e983e516fe215c14582150f2e203259cc7710eea2ffc5c38a6105e607243bb8bfd075e2fa42ff851308c21dcc60087670b9216fc6e686f70c7223645f5879310a61fec1f28b39074210c23fdc771170e29841d78be9002e006c3fd8a1c970f07245f784210b8a) (ReplayFast.packedGroup 6 0xb1c34386f681f70e641c985c5025a1dc43ba877718b61424443877318ba158c0db8767006e00ac61684630b5e16145b380fb000d02c63b88777106e1dcc62e8331036e1dd462d8767020604145b3819905d20d3c1bd87710eee02b45ef87eb036e018c3ba8c5b0b9217141cc8397072604b4058812b146a00c4064819d0c4e02046878cb702ca066a095c0630eee1dc41448285172a42cc5d640b18eee1dc40198037146a0a245ca40ad906e1fac3e787730ee21ddc62e8331036e018c3ba8c5b0ece17241cc839705da053c53e844f0b4614242898c4f185a42bc081810516ce06641a7837b034602040648a3501621ddc3b885c507260dc414480ad172a068c01b8b67020604aa058c7710eee1dd462d844f0a2630b42848c4f0b461f3c0a78a7d05da20dc3f5877318ba0cc40db80630ece3274081810516ce06641a7837b03460a240588b95006e31b2227c7710eee1dd462d87cf029e29f4176877318ba1a2c46987670b8a0e641c986f30dee04b40948151089e001a0cec03100662fe2057c8870fd61dcc3b8877718ba158c0db80630eea316c3b385c907320e5c35f819902022d9c2c285af033a020405780c91469113e3b887750eee316c07f80fd189e1afc0cc4151805a00ac5fc414f85da06dc28b80db023d018e3b987710eee31743ba8c5b009e448c53e81b90a2e0bcc4158bdf089e449c22780630ee21ddc0a78b67224629f40dc85bf07320e340c0812f02a244e40038c1d11d6054c1a5879918a61fa42bf819ea2731dcc3b8877718ba1dd462d882b17be1a2c19580630ece05440038c1d02a6314c2aa87130e7d44460dc856301b6411a227c7770ee2448c53e814f16ce03b462780e900c6113c2e285b71ada206c27d482b8ee21ddc031912314fa113c6b6800701a2036415291391056066268bcd171a2935b63ba87710bf20b6c33f86de901322dc4044c61837231825c7c42b00f920ae3b887750eee316c2e285b71a6e13ec5c747d18eea1dcc25d86770d59077646b87d080c71dc43ba877718b6448c53e800f0022077434382f30a2e1d9c1cb8009072644f411a85fd0dee23543c8883911a21e6441585db065e053c5b3844f03d6018c0cc80eb069e0b320eec7730ee21ddc62e877518b617142df8393071a07720a7c7710eee2f1c0038011001e448c53e877318ba1dd462d85c50b7e0e4c1c6814f03b92f1e2db8399070a034406a81ac829f44ec33c90ff0d0e1dc43ba877718b6448c53e82f30a2e1dcc3b385c50b7e16dc1cc839707260e140028009002244f411a85fd0bb61bdc356825511a62354261878f0f221f8441c8063055e053c6b681ac829f1dc43bb912314fa06e4027877318ba04bc0a791111611018e22787710eea1ddc62d912314fa0bcc0dc877318ba1d9c15181f7183a2f1c193834906f60a0413f8a3500c62eb289ec0110012448c3bb87750b9217144e390f5080217b42ed8620a27719e487f91230eea1dcc2e285bf072e0e4c35886af0bb6178426180d9000e002487a8235138d449e584856301b6411c5ff811e9a4720e41bd444f9a4640ac3b88777224629f42278d23000e1dcc62e877518b616fc1cc838d22722f7c34591271a2a036c06a81811611449e891844f0ee21ddc53e8d23000e44e43ba87730b8a16fc35891270d5e178406c84c2a24f1ddc3b885c50b6e0e4c1c286730cee0b8c27d9126a2731ddc3b885b707320e1415280d5033206b40758b669a471dc43bb912314fa1dcc62e877518b617242e285bf072e0e4c1c6800f0012004411589c721ea10042f686210bb6077626582c7189207745ef444f889e34a2665c5dd0c3d113e691913919961dc43bb844f0be6196289cc7770ee20e5c1c2808104f609ac5e350e58eee439289bc1b9024602fc899c7d111ae1eda893cc4f01de0662892c5df0c3d448e85780d1000e44862e283990726002409650af87320e4c2e28128a127236c83ac88f0fa94126141866a97af180c5eb5047866205e2822c68b2249308617686f696af2d5c6c54bf98eee1dc45fc85ff18412fe63bb877117f230b2372c39707261b923c1c6010f05359663388849aa31f4446b88888f271e4c3dc4c6791f61fa2630c12317fe05e2463c8e1118d30f62f186ae98732e1c3c44b5799060f6c6d547898eee1dcc3b8878916ae317261bc0cd146930863028b949817178c0f3484b973217fc4254bf98c022e325ebc01d19112e9e27c86dc971f1afc6274b7f8eea1dcc3b88c5f0d7e31425abc63d175d2bce3b987710eee31742e48399072e0e340668265146e2ebc02a863d19711e263bb87710f11271e3bb87750c4e1dc462d8a7d172a30b4302884b803e32223c4c6390c7e2eb212ac7770eea17242e28397072608ac20085ef0c3d07763459048829b05343b8877718721dcc61f81dd0c762e1c5d341dd829a359412a81dd0ee2271c3ba87730f1241146e685db0cf21abc35682b1093e212c1038a311b2e29de1fe83c294630eac44bd117039d212e0ee8789029a41146e685db0eea19e43b986ad04aa1ddc2e285bf0c4e0ff43dac81b09851e5e3bb87750bde088c310478984aa40ac6458771072e0e4c1c683851a6642c453b81191a2109560ee814d0ee21dcc61f877718721dd42df8399072e0e3412a878904ca2e9c31d8cb91916061457980511462009c01486268f13))) (q (q (ReplayFast.packedGroup 6 0xe5c28490ff04b61ac436b8c1f10262e8a36bc38d072e43fc12d85bf0732060c03187730ee21b5c62b881317551b5e1c6839704b61dcc3b88393070a04ec5878ab50e26330c1258d6a8d630e341cb825b0ee61dc46508d551a7a092c5d78bab0e262e8a284c7730ee219d43934483888e1052227c3ad086110666a68cb902ca34421d8c13b02662d921d1c397071a09920bac311048904ae0f68d7a81f702b44ff8057142502b602980551569018e3bb87710b7e0e641c68063015a061458440b587da00ea058c789197102b605680e90ee61dc43bb8c5d0662158c3ba8c5b0b8a0e641c980b5025e02c400b80fb18920e8c28781b705e603740918bff02e903ee05880b50eee1dc40958c530a9617142df80fb20d6130a07dc54d210902c605a87770ee204ac629854d210a1ddc3b880b5025e02c407d8c4881631dc43ba877718b60e5c1c2838d072602b407490b114fa0bcc28b85c90732018c0668a350ee631741988563036e1d9c2e2868901ba02c40ba878f0fc61f3c469879102461bdc439801b0bfa12c461683a1081103ee003849f0ee21ddc1cb8385071a0e4c05680e9216229f42e4839900c6033451a80b50256314c2a589df02a230b400d8c6d190e014c241881d10ce03ec3bd8c7f10860eaa0a8c5c50b7e0ed4261412b8a5a02d406a80630b9216fc209843101f6001a05ac0ad01d2018c3bb87730ee216dc1cc8385035a2d9c0958c53026a15fc650841914fa03ac0cc80b501b62f7c0a88d5505461ca20a8c7730ee21ddc62e87130546307205ac7710eea1ddc62d82f30a2e1dcc62e83310ac606dc03187670b920e641cb81750fc21e3c3e78887024616bc00b80b5186d04ae05680e90ee21ddc2e2839907260e8c09587710eee0e142db80ad01d20e640d68b670ee617142df80ed01d6313c0cc815107623124243854f09f61b5c39241518ee21ddc095815118920ec606e8cf682571dc43bb83850b6e02b40748399035a2d9c1c6818d026630741d88c49083229f406e812b0e120c7220cc0ad01d242ba1d8c7710eee0e142db80ad01d20e640d68b67026630742e2839302a20e8e0948a7c82a31dc43bb83850b6e02b40748399035a2d9c3b98c5d0eea316c3b385c50b7e145c17980ed01d6313c0cc848709f6153c35c870902a21a2c1518bde82a30cc42b1873f223e1bca095c7730ee21ddc62e83310ac606dc031877518b61d9c2e48399072e1a24287873f11da23c447a878f0f221e543e7888710e61f9c2d784b1208e106440e840b1882116422a8a35185a033489a8033002e2e5453e82f10245040e24384c281f71ddc3b8800d07620ee46168c4901f604aa057c38d072e096c0a68789220d02b605780630eee1dc41cb8393071a0e141328bad015a040c1268ca2820702b43b8877700c60e341cb80af04ca0542056c7710eee02bc056878f11da1dcc62e83310ac61dd462d8767208a1d0c5f78bde815f040c057800b015a1e3c43887730ee21ddc62e856300c61dd462d85c90b7e0e5c1c683a308620e841d685e518921a2428784b101ba29f401b826103c90e8e0a68063072e0e3422783a31971113e03187770ee20e5c1c680570a110e8e1308788820702bc00580ad0f1e23b443887730ee21ddc62e83310ac6018c3ba8c5b0ece17242df8c2d0a26040c62486890e860674218814d07461e246cd84b10d62074c227419d8bca0f12081c103033a113a284c2611759113e057800b00c61ddc3b8877518b62fe43138d2f196e05948828d4a833b02bc10d822921fe17142df84c501b20eba081c0af0ee21ddc3ba8c5b02061a1c0ce82290eea1dc42e285bf19e6131468b84f305ba1b820cec7770eea2fe43138d0e82071dc43bb877318ba02b43c7877518b60cc441381c502062f7c0ce8ad103a62fe4687419d8ee61dc43bb8c5d066202b43c788ed0ac61d9c3a181b70fc2411c0a8c2511759040e34582ed056d02be3bb8771015a1e3c0588c490fc2054405787710eee0e641c985c5025a29f406d8bdf0b920e5c03180cd146a30b44e3810303a601445d641518ee21ddc2e483970732018c0668a350ee631742b181b70b7e411c029881d08620eb4616812b8ee21ddc2e483970732018c0668a350b8a0e4c0968c75003629f2058c7710eee17241cb839900c6033451a88710fc21dcc62e8563036e1dd462d85bf0d12143c07d90470962014c1d080b081f71ddc3b885c507320e4c06e80fa82071dc43bb85c9072e0e6403180cd146a17141c98c6d003603ee0968a7c815f1dc43bb85c9072e0e6403180cd146a02b43c788590ee631742b180af07420eb40a6805308be107a058c431103902be2e285bf21fe132a056c7730ee21ddc62e8331036e018c3ba8c5b0ece17242e285bf07320e5c3e788d3015a2f7c0578a7d0a2e0bcc090811f002e03740668c49146a006400d8b95185a03ec0e281d3175a014408184090162132a081c28507420eb40a6845f104103ee3b3839707260e34163823501631a1c2fe86f6815f17141cc83930252234c03187710eea1ddc62d87670b920e641cb80b1189e142407d8a35019a06740188033172a189c1788cb71a1e1bd40b280ae81f71dc43ba877718b602c4627810305e203ec5ca41038ee21ddc0568bdf0162313c3b887770ece234c3ba8c5b0a1217141cc8393071a04b44d9800b02a2) (ReplayFast.packedGroup 6 0x2e6485980b0883f018c22e87730ee20e642df838d009e44140c08b0f0ac2107a1d1c7730ee2040414187670d0e01842fe8399072617140968a7f0eea317c0a880e90e7a1ac42df838d18960f1c06e8b0f0f9e06020a8c1010b921714211815108020a0e1da885a82a3108c08087730ee21dd462f868707320e4c2e2812d14fe0bcc03085fd0ece145c37b88d511ae20e444481b90d62018c1cb802507d61064007832f045619e46b686ad02a2133c1d18c01054607dc60f8bcb05060d241bd832506462c3c0368bae899f018c3b987710ece0f242438c4318ae115c2bd85af0aae154c587806f187d108e030842302020fac3b985c50d621dd42df86790f6a1ab2211c1010ee61dc43ba8c5f0d0e0e641c985c5025a29fc17980610bfa1d9c28b86f711aa235c45986b100c61ddc2e485b7070a10043a184f9207619e435683ad187e117421183a318020b8c2f7862103ee2f2c61c904888471dd43b885eb0db904063ba839300c21ac43bb83970c4e187c2f7903b045501863b987710eea317c03183990b8a16fc1c9838d020206040c28423025a29fc2678c330bfe343c644801b023228dc69780612209133e1cc838d0b7e04040c2818121ea44aa211c38d0b7e0e64080818503020ba6004912a820b1e0c5cc41018ee21dcc35b8be10eea317c03183990b9217141cb839302020ba4096840914fe30cc2ff8d0f020a322400f8119173234bc11a80d303ae001a174c1010ee21dcc587877518be018c2e485c50b7e005c17482f30a2e108c2ff860118662e641ff802f006a009451b804f051a119489b80dd0f6a312a211c101020a036421080251b550ba600b81010ee61dc458781b70d0e1dd462f80630ece0e642e485c5072629fc09482e907fe00cc01b8025146e2e64027828d08ca180417880bf020a1eec278888f18a2236c88442e987320e4c2e287710ee629fc09481010d6e2f84343877518be018c3b38c3308c217fc289810501a60ba45cc828b05e21bdc46a88d7116619ac5e78789210630fa174c7710ee629fc0158006820b1dcc3b885c50b7e130c2118c4a82031dc43b986b717c22c3c0db86870eea317c0318767073217141c983a10e86133c61984610bfe144c6878dbd0dca005c3ca83e506de0de417482f105e6213c42a885118022e6453f88fb111e235c01881290fd2236c3db8a3701d2041408086f1017e31445b4816509a6067a372c0630ee61dc43ba8c5f0bfe0e642e485c5072e0e4c0968c8914fe007c00d8b99146e08d437280cd03ae2e3a267c3a10ee21dcc35b8be1161e1a1c3ba8c5f00c61d9c1cc85c90b8a0e4c267812d080e29fc01282f30a2e013c008842b187e01f422e85610dca2e6430086f711a623bc42c841e899f1dcc3b8877518be133c3e8c2f105e62e6401b8a7e899f0fb400b87430d0e1dcc3b8877518be018c3b385c50b6e1f4453f8517099e18045cc8035146e0a3423287e10de61ae427b8c510fce30fc1d68c4b01ba341a3f3c1b70ac2014c05f87bd0f72210445b88910fa616bc26c81208fc3018c232828d0ee61dc43ba8c5f0a2e06dc46a88db11ae223c3db87d5017e048c02980dd187e0eb462544cf8ee61dc43ba8c5f0fa229fc28b83ed002e1d0c0db868700c61d9c2e285b71a1e36f437b80dd11aa236c62588d7111e0eb444487d5187e048422e856101d2133c27c8c508fa30fb43b987710eea317c0318037173218046d5479588c217fc2898a1c8d6f1ac43ba877305621ada3c7d0ed03011ac62f185db0d621f443ca46b18bc21dcc3b883990b7e0e34358878f030a2ebc61f80b100ae2c3a3e8c7730ee21dd462f8063072e0e4c87a9121001230cc53f823510951e5640d85db0bc21dcc3b8877518be018c2e485c50b7e130c62584230bfe18046198b9907fe102401b8035002e29fc51b802f051a018c23287730ee21dd462f82f30a1e0e642df838d004a013c89b80dd225a2c3a211cd0f1b2612946de414d8746300207dc6730bb602be2f585d8815b2f5c6194025884602bc3b885c90b7e0e641cb838d030a02b406787d1029a02c407d80c9019a0694003877101f6003401287950f2313c408740b181620532056c5bf08460e341cc81850f2202b405787d18f1e1f3e2f087750ee619e406a86ad0772001a3ccc0630ee61dc431d8051161d02b61cc83930b8a04a41c685bf030a1dc42e48397029a1e246888d33197202b43ca85e10f320334645811913e11e6600683ed07851e563c48dc11a221dc42e285bf0986365c2528afd00ae2ea23c8c0af0b6e0e641c280d70a96056c24181b08f1f17243bdc5bf08611d0e2f087d087471dcc3b88b7f0746314239ec1b905e6145c08f90930ded1c9e44787e68dc319cc2ec44198eee1dd42f68620874703bc69b40af871a0e14057831d0cea0e8c2f985c90b7e17642f0843087471c24343841921fe0e8a20cc063029a11742df838d0732060c3ba87730ee21d9c3c4841919722c345878ab5015a157c39e828713fe23b43c788b10cd618042ff8aad226a2baa36bc5e10bb10ec61d88b0715c6050454f43b187622d3409a8c188d630e5c1c685e304c9142665b8d4b02ca343a057c5090ee61dc433c8725071a0e5c87f825b0b7e0e640c187710b6e153c84280070d620534057878908322ad2358c5c90b7e10c41dd87d08a130e3403187730ee2)) (q (ReplayFast.packedGroup 6 0xa0c6d9406d8ee61dc40a98007002201bc03684d3175d054e3b9877102e230cc2e48397073200c40658a37000a00943b98771073217142df85b707260e34096818114fe441406b81530036131427c8c57190e312c23e8c5082e300c42e285c9080200440a8c3990b7e0e3489640318ee61dc43ba8c5f00c60e642e485c50b7e16dc1c68385002e00c42fe85ff0c0230cc5cc814d07fe00dc01a802f14fe28dc0dc82f30a2e11940a880bf226e1eec3de87b9111e210445b883d11221f4c09080e903622da40768c5109f205c43c7807f804a1dcc3b88393071a2c3c06e80db18962f841d682c703a601fa0b8c7730ee216dc1c2839901d206c45b487670b7e0e3464a8185032a065c587837b02e216ba0a8c7710ee6018c3ba8c5f006217fc6198601173200d451b803714fe17242e285fd07fe053400b83990b7e0e340278151065e0614587805101b62ebc0e98be0865f013c03184650ee61dc43ba8c5f14fe145c17981b9004a1d9c09187d5111e22e4333910b161e1e640298baf187e074c1d68be118961a3468a4151809e018c3b887730eea317c01885ff186618045cc803714fe17f41cb8393045a019c080c0250ee61dc43ba8c5f1ada345a033c0250ee61dc41cc85bf07260e340c282c7161e036c5f040318ee61dc43ba8c5f00621f44018814d1b560ff419787710ee6019c51b81bb002e040444787bb017e108c45d8841101a22d445b88d90eea317c3b38151173200dc1148a7f0a2e0a0c37b442380c61d9c3344151809e1dcc3b885c90b7e0e5c1c68215038a10c41328c3f00aa2eba080c0311b560ff4197814d00c61d9c0a84067806236ac1fe814d002e00943b987710eea317c1cc85c9072e032401a8033009e2e6453f82f10372145c08084cf1896134c5d78067161e0374211812306521f545f0888f17d2202c0e2821489a71dc43b98c3f004a018c31e8dcd1b2e107c68844cf804a12ae2e285bf099504063b987710eea317c28b804f004a17142df806b00d22ebc587832d0202108e06e855d18c10cbe00b80250ee61dc43ba8c5f00c60e642e485c50b7e0e5c2d585a908ca117451b8c3f019200d4019806b00d2013c5cc8a7f175e2c3c178832d18c20374080428b9a1e0b1c1598be0829b018c3b9877105160a345cc8035146d00c600b80250ee61dc43ba8c5f00c61d9c61984610a26053453f832f1b8e343c20f83e510aa223c45c866920160a345cc8031146d107e01287730ee217142df83a1095a0402197c7710ee6053453f877518be30cc289806308c200943bb876707260e34313822900620b1c51b8be1051a0bb42f486690c3e22d42ee88b722620a0e01287730ee21dd462f85c50b7e0e4c1c682c709962f843468c4a829b1dcc3b8877518be0bcc6198513002e053407481b90242018c230814f8fae210442b83e2829b1dcc3b88c33002e00941cc85b7070a06c45b490af14fe053c6e38ce5029a34ba0a7c7710ee642bc53f8c33002e1ddc3ba862704520a0c3b987710eea317c179802500c61d9c2e285bf07260e341638be1029e1e5468a83a101be0402141c7710ee642bc53f85b7070a0e640d88b691866005c01286291a3e0534668414f8ee61dc42db8385073206c45b482b319e6331c0a6c197036a1dcc3b8877518be144c03185ff08c200943b385c50b7e16dc17980ed18a213fc35c86f511aa236446d88d7116e223c44488530faa16bc1f2812309560e84080c4cb1895018644787ba805b0a3423280ba805306c40cb8b68804b01842fe86b10d0e1dcc3b8877518be1ddc3b383990b8a16fc2db8393071a0e1401280170f2e00a401683f3029e061458781b7050629fc17985170dee235446d88d7111e1edc3ea812101d2040489a86210bd613fc171814c820306dc00b80630ee61dc41cb838d146e00e4146846504520402141c7730b7e0e640308025005a0ff401486b10eea17141c9812914c2175c14186ac829f0184012802d002e17f43b9877100c61d9c027814f14fe00cc51b81bb051a119405f87bb111e054645c8668829f013c012801700c217f434387730ee21dd462f80630ece06e417985170dee235446b87b7029e44a451b414f8ee61dc43ba8c5f0a2e0bcc012801703721a1c03085fd0ece1bdc46d888f0faa0484074802d07e61ac43bb83990b8a16dc1c280c1006a06c43108b690bd603b427f8c50805b1ac4030802b8eea1ddc8374029804a005c03085fd0d621a1c3b987710eea317c03187770ece0e642df838d000a0034004832f030a2c3c0db80291866189c23085130056009c53f8a3705e60a3437b88d511ae1edc05f8051179e2eba014c7730ee20e342df83990012061458781b70016005c03085fd0d0e1dd462f80630ece0e5c016802914fe28dc1798517051a119437b88d511ae1edc080c0bf00a209945d7402580c217f435886870ee61dc43ba8c5f0ece0e642e485c50b7e0e5c1c9812d14fe04040a880e90e7a053c200802508320e8c002800f045619e416c86ad022213c426143a38ee21dcc53f83990b8a16fc1c6910503022c3c06e8c4b05072fdc261414f8ee61dc43ba8c5f07320e4c2e2812d14fe145c179868700c217f43b386f711b6223c3ea81b902a203a4090810111a623bc42c85c90b7e0e5c1c683a105060e8c1d68c3f083e06140668b0f146e053c00c805317c2) (q (ReplayFast.packedGroup 6 0x44b4014c0290012003c0364025805200943b98771072e0e3401580670016096c1418baf1ace092c65e40678ee61dc4003910b161e00be01480250ee61dc42e285bf0996312c01780dd136629fa017c7730ee200942e280290b7e132c6258d151a06128c06c8d0a80571dcc3b883990b920e5c1c680cd146e00ac13087710ee630fc5d78055016100ae2e4877b005300a401287730ee21dd462f83990b9217142df839707260e3400680110026061406682c7025a2c3c51b8be114fe036c68a8c750d1a006c62583b5186500a6003802f005200943b987710eea317c1cc85c5072600ac68a83fd025a29fc0828c4b0d1a2f8415280d1178e300467980eb16d100be01487730ee20e642e2839300560ff40968a7f020a312c06e8151161d00ae01485dd004a17142df80ad078900a601480810ee61dc43ba8c5f00c60e642e485c50b7e0e3401580671896143c03f85ff0c0230cc5cc8407006a00bc01b8017029a001c51b8a7f0376119405e82f30f7222dc3e9812301ba2c3c06a818080ff343c3b8877300ce312c0128dc7094e01fc6de80131035019e0338105020201fa082c0250b8a16fc056c0d90989019e0158029010200943b987710eea317c03185c90b8a16fc2ff860118662e6420383ad076a00d400b814d187e001c51b845d037602f43de884111221314244848d18a2315c2a990e6805700ac003802b00c61dcc3b8877518be019c61985ff004a17142df80d900fe13140ce402b801a004c01540678ee21dcc3ba8c5f00c6019c3008b9907da00ac0098025073217142df838d020a036406a89b3098a02b40c08a7f18960374587410587da00ac080c013000d019e1f6802b002632243b98771073217141c98d0f025a29fc08c902b1a5d00ae3b987710eea317c0318397072608d45cc860100fd00a63b987710eea317c0318397072600ac01480670202041467285ff0c0230cc5cc83ed046904163bb87750bda0fac6654101804a019c67580290505019e014802b00ce04041f983eb00db00943b98771073217142df8393071a0b1c096828309962f8453f806d1a2904060338029005600943b987710eea317c03185c50b7e0e5c1c9838d058e01fc5f08601173208d411683ed006e04042658a7f00db037c625406780521dcc3b8877518be018c61985ff00ce01b403fc0251b8e358c3b9877107260e34145406d80c61dcc3b88c3308c21dd462f8513005617fc1f18855111e236c01480250eee1d9c1c9838d0bda187c2ee82c7050630845f040678ee61dc461983990b920e5c00b80cb146e02ac033403185e20852014c1c5005600943b987710eea317c0318777073217242e285bf072e00a451b80cb001600c461985ff0c5201b403f85ed224901b640f819c806300943b987710eea317c03183ed07e600d403f8b990c02371a014c02b004a1dcc3b8877518be018c1cc85c50b7e0e34018800b00520614587806d07da0fcc265807f1896371c68a8cbd01c218040288be11732074c5d7406d8ee61dc41c685bf073200c40058029030a2c3c03180a90eea317c2e28393186600ec01e85ff025208a488285088053005c0318465051a06ec3b987710eea317c02780bf0f7a1ee442088b71122215c3e98029186617fc28983e28053005c01580250ee61dc43ba8c5f00c61d9c1cc85c50b7e16dc1c283ed07e6132c625850f00da01fc6758dc71b3618042548b990b5e00dc53f83a305e600a4090407f8ee61dc43ba8c5f004a17142df84cb189601b4253841f1b1e364c3758d9d0d0a17dc819406d9a2a340c68b84a30bee01fc6854031805600943b98771073217142df8393025a29fc018804f001e019c619806d18ea345400c8b99015a0fac2658d031896128c40d8d0a815b00943b987710eea317c1cb83931a2e35b4119407f8cfa40ca036c7730ee2013c0338c3307320e4c2e2812d14fe02a401580250eea317c03185bf02a22c3c06e8c4b09960fac03f810480cf1dc43b98399072617140968a7f004a1dd462f80630036065c647841f18e900c63b8877307320e4c2e2812d14fe0714015802500c616fc1c6818502a62c3c06e80db18962f8426585e5006201440298baf187e074c1d68b99083202b2018c3a10ee61dc43ba8c5f00c60e4c1c28c6d032e00646198b99075a42d4058402b8ee61dc41cc85c90b8a16fc1cb8393071a00c40658a3700da04b40c28a7f161e054c06e8067189600ac86c8407187e014c05885e921b64392015c06d0ee21dcc2e48397073200c40658a370eea317c0318c330bfe00ac6728c89015632da015c32f0bca00aa197c06d0ee21dcc2e480310eee1dd42e28401065e30cc5ab85df20dd0cbe2e487730ee216fc2188af3187d054e64c8c750156331a036c7730ee20e642db838500da2da40d881af02a644120b8c42b00ed01b63b9877100da2c3c02785c9072e0e6401880cb146e1dd462f80630b8a0e4c0968a7f02a605c41d0819718660cbc00c8b9900fe341a197c0310ee21dcc2e483970732032c51b806d161e05c42e280630eea317c0278393025a29fc1d081971866101c2ee81530eee31c463a8087011201fc5e58c430caa18820cbc51708ca0a340dd85ff003602fc1f281958f7a210442b41718ee21dcc1cc83930b8a04b453f80250b9216fc20084cb1866312c00d80dd18e9054e0128011001e) (ReplayFast.packedGroup 6 0x1f3e47788308f8322bc45f47bd915e1f6a3ddc8af0f811ee646588a68f47232c3d147b591c222823cec8e10f391ece46f88bc8f63237c44f45d1913617422d7c8910b5d1eb644585ae8f3322242d74797910e16ba3cac8850b5d0dee41e837a8f1720ec1bd40038f16000a3c7c77700c61dc432c4481873e1202242c39f0909067e0da819e834306d40d0419b836a066a05ec1bb0179068e0da81a285171dcc14543b583860ed20b8c01102e100a60e08028833b004c0ce4789866a436a016c1bb00591e0e03190e48ecb148486c40cd83860332063c1c3018d03160e180c48197070c06540c9838603220bfc1bf02fd060e0df8182836306f40d841ad837a06b2096c1c1025904a60e081288e9b1dcc3a647078eea1c1a382c7750e091c0e3ba87028e031dd438046ff8eea1bfa0d5c1bd035506be0de81ae8e971dc43b247498ee61d2a3a3c7730e911cf63b9874686ef070c1bb46e58ad6437235ec8d7100d19ae1bd85af218e20fa334c5d10ece224a314c83506f512261bd8841107d10660d280a0880b033c0d2816084ab44bc03187770eea18843cb8254874723ec411439988560992170c6df05c22e9a0e4c8830f6104ae1cf8da680c704ac06c8063072e0e4c2f485f503910666024841880c717d42f980630bd236aa0abc2c906120aba031c5f30256036403185fd072e0e140ab808104f617c46bf826b09120662031c5f30dca04ac06c86b90bfa0e5c1c28157010209ec2e285bf0b6e0e341cc866b0a9613fc209848903321014031810b02b6001c037815280c704ac06c85fd0912018c2a584130bae126c33486bd074618a41dc908316ad18a640d812a87471dd43b98c2f0e1630a21ccc12b01b217f41cb838502ae020413d85d707320e4c1c690e3063a0abc1718489033210141d1873d205510161358d82874706643ba83a3080a17fc3018628880b0e8c03187750ee610143c1473d873217241cb80cb00120322202c4050c021c345c547158dd61b1a388c4dd10c622dc43e46f18a961052372c6e502551ade3b987710d6d1ac645788cc8d331c6c32ac8af11c918a658b8087141d04ae2f985f5025506663ba8198880b1dd439e8b84825717c40958db683331a643588b710bfe2daa095c157010217142db84f70bae174c2f4840508661bc4068812b059206640258d7304d607d440187ff110623843d88811012a061c3148655055a1c5438881e48e2b0e642e28393001604b4087471183b640aa32ac5d306120a8c11f824903c518a60ab804b1b5e18b4121824d1ab906661cb8393045a16a4119412b8caa03442f48397070a055c040827b0bae066415586290e2a19a4388812a8e2b09ac6bd46f18b8a16dc27b8393070a0b8c1cb838502ae020413d81990de217a42e98789207609ac2e285bf098a1dd41cb8393071a0e146bd8d771afa1c5467e4789872e17a43bb87750ee60e4c1168b870f122e745f88bf517e62de431d86011b891e266b982cb1a511e0e5a98bbf010e28a2388c77500c61af4360871082571dd43b8878300c604ac5c647838d7a1b04613478183a21dee2e8910d0fe11d9e46f87f103991d0e80d88e28d331ddc3ba86988e7b1804603471d8de236da0abc5f502ad1c5625386eb18891c466268b908de3369c26b8d288953130c356411585b204520abc4a902ad1b963b885d70ee61ade2a4872289531dc42eb87730e4a17cc18d90731ae50e8e03187770eea0e8c3868b851836181460243a38eee1dd43b984a880c71dd43b8806317f20e8c3018c308d6318043018bbe8d332f145b78605177919ae2eb854b0939133e40c871d106623a21d7c7110e2a00920abc5f50be617c42f4866b089a105484286990a96133c0ab83af1ae51a9644c8484875f17142db84f709120ebc2088dab1b6e1a9416482cb022a34a2352c3990b920e5c1c983850cd20b8c0879083000e028489080cc8cd31ddc3ba866917f62f943008be68d3317a42f9844d082a421424485f5075e1ddc3b8865f04ce175c1c68385063a0abc16480071ae60e341c2831d0be617a434c8dbb1a860c445c2820b041a35740058c828d33372c6a5862f0622404a335c5f319bd19a63bb877516f62df42ff8b768cab17cc2f485c90b8a0ffc203800d205518a62fa85e9072e0e4c11681d7205516ae82681f28b53002c81543a38eea1dc45fc8b9683331dd43b883a303321af435d8bb283331dc43ba83a303321afc5e14509834a029a267c5d7073216fc1c9838d070a0abc17181a5000e133c05044d3913a1742267d0f102b112a662c8b930c0a30aa244c5c90b8a0ffc835840688bb1c5c38980248847174c00883c2883f02240458b268833062404a80030f021eb2202c7770ee20e5c1c2865f0cb217d413d4403836e03741778122829f053c09143f38d321a942ec43b5853203221d1cbb517922f021bbc4790542032a197c4030b861012145c3450e950a0e0d087e911f61ecc3ef80bb06ee05da0cbc46f0ace17320c2c76f0cd106063b983010d3e1c0a0a9c1bf0309054614c8260829b19fc082c0d9093904061988740816300342ee8a76815b146c2ca84690b9901fe2d78d65034501b60dd80530ac205e2033c1b7065a01440bc402f800641e40a2402b85e6145c2d78d51023d00a628f8128804b00943b98771005200ac587802f000d00ae1c685bf0732))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9616c810c832b06541f147838eea1dcc61d863b17491c7686287988d6f44541d445c597ae36ba2dbcbd71b750b865eb82e0870b180c0e642e18d6e0e7c1c285d500c61ddc3b88daf0c5a196432d844d04ce2f8466f82e1009616dc38e90151b5e09441268caf1aba003c81545b78d6e17543bb877100c6196c32c844d19be012c1338daf0c5a0e7c3b99019208240748278243048e09341848d5d0e4a17942f18dbb1b1636cc22e80fe85c3018c3ba87710b8a16dc17046b7870a2f5c6d3411581a20452352c4d70d490ef681f81d08727097403d43858f1e301460383bd0d6e17542e285b707260e341c2831d088a1e0c06c8a9f09fe126400386ab03be0b1a603c54b082507260e48094980b30143c1c7831ada2f82602cbd7077a16dc3c7840b0baa171427f810497d32d0c59980ef148916fe81a83aa895710ac20843bd8b7e034c2ea8499000e0ef425585d501a61264355849d0a961adc1c68385063a2a7a255c0d30baa12ac24c45bf8b7e034c35b85d500c61ddc3b8838d070a2fa4355849b0a960c7488082d917c2196a2dfc0d30d6e17541c68385153e0aac18e810b0a9616fc0ad800700de104a5f4c0d317d2077c0034c0184ba01d25fdc73b0cd52fe6883824d04a232925decbbd1b652fce0058bf2946b28d43224bf78f6644625fac20b03e12fce10d81e497e30acc0e74bef8416073483e81f097cf0b2415882aa97cb1dd43b98c550e1a30525f0c0630eee1dc41cb838504f6113432c46c38dd61b0a35bc6810d6d2f7e0c480948b7f16fc1c6854b01ae054c0ad4bd780c61ddc3b884450cb1133e2678246979f195440a4bcb8492090a07fc4a308fd00a607f80289793443c1d44107820e06b25e3d0610489076e00281db05592f1601a80ca8d8b44743cb46b18d8a1ac4820488b8086222a428c04310a12f0e44a87b50c112f0681081f2977f086c1004bbd8dd636da5dac047048519a6125866897670bec382437983761eb43cc879303ba02f41bc8122975f15c45d6c33703052eae00983c297530d9c0d74ba78a4214641e74ba399aa335c2e64b9d814e02845ccc29301992e5e15281e0972b03441564b939a5e34b41cd4b9189ae12025c7c7a3206d2e3616581f2916f092445b483d907a09125c5c29704c1051e83687bd028d2e1e0d680a6970b0cec147839a96ff17cc1e94ab58e5a1c942b48ab496fb32cc658839a96f7351c6a2839a96f3128c34b4b718dd61a4a5b7c0130bca2c3c14f83c316d711c48674b6989463bb2453c683057a229a5a9c5ef16a52d9e10382c903e52d960f98fac91e3135c4784b5788d60f4a5a9c21d04012d368608756962f0b041554b0f80261794338829f05360792586c4a51dc92c26296905a876b11cc1da4b0784a2017257ec48115e70f6426683d495d717b41e948eb87fa23aa571d02703992b46396872306721d3255ac33f0e992ab617d8702953f03641564a7f874e445c0e64a7d8fea40741224885848a0c2439646c9859607d43648267110929de10681f294c3178425d83c6946f284c24d4a35914a446250ec4bb0932284e00283c6941f1a0424e49ffa0ca0e9a4f8cf51094e3b320bdc15b037e05ec2e649c7894e12024d9c67511f7176c2ec41c98392205a478c2cb01f10fb600683ed078923be2f683eb07a523b610481cc91d7003485f48e984d6239616581f491c71a0c46648e184d607d246fc49f078d235e2ee8011217e0f0c28c856d0b99235628e870291a714b424248cd8bba1762465c3d9093e0f1245fc26b048522f612681d0916f081c0f248b584360782459c6eb0d29208641085d081ef046407b87c920d922be3978644914f0c5c15648a18cea1cb4395875f0e8a0e6a161c2c30432302a44fc7ad0ff60f8a44ec5e5103d226e13081e8913315dc1a281529127234c88e873e912317d413782170401223e1b181b0911702ac02e4889849a21ca443c4d71e45220e2358882910b1d3c3304883853e433a43dc4a5075521ce10981cc90e3081c0e64863899a10cc1eb485ba06e418c80e903f048a201e0e88309100d216643687f890a708141018267040e214a42ac3d908660f4a429d06104852066252881890a302ac81b87a300b9212e3c387f9102e2102421c68301a20b641574841839a090c41fc20704ce080236bc6750dad20f612481e890771bac44a86c7918e1b1a41cc5f3101920de19a8260906b128c240483390ba240a418c5e5078d20ae2f28013078d209e1cf800290471a0c18d80d5055920864368480903f004c0f4481d87b2105c1e148198902204e82a83aa901b19d4847480785620ab23ffc66717fa1eb2141c1b70505053e28a814e805706e401547f1836e4262201c511080504063b581008fdf06dc82347e985fa33fa3f3c775216d0eae1ce83aa8def1db437b46f58eda1bd20bbc1b702ed05ce0db817282f306dc0bc47558ed21d523abc7690ead1d463b487508ea71da43a940b9837602e21d2c39d07490ea61ce83a8874f0e741d346f38eda1bca05fc1bb017d02ee0dd80ba824706e4091411f8372047a090c1b902411cfe3b5873e8e831dac3a046678ede199a3f0c88f0fdd000e41980028f9b20cc3e647c590661f123cfc8330f3d1f7644187dc8f97220c3e547c391061f0a3d3c8830f4d1f6e45b88628faf235c43d47d591ae21ca3e8c8d710a1) (ReplayFast.packedGroup 6 0x31246548391038606fc1ca81c113ee28f400c8aa91956099c6c582c903ee08ac65381d703de325c560880301be1ada6c5c1c1037e28f40de8a8d000a043456680eb193532ae0df81bd151a070c65589f6989300141c881c3037a06fc1ca81c1002600340088c9718d631244fb8a8d147a046400c8c9b1552043411581f71957027c6558ab8989300340088c6b07060e541c8838b0026328c62482070412362c6534c49801a00446358c971b2e04646244cab810e324a624c005038206f40088c9b021a0b24006801307420e441ca8ba5189232ac115897d1781365e006801118d6004c00285c70b720e440e181bd037e0e540e0893313d2293c523822b174a326c011879d0efa020c0988c93193e028404f815b03ee297c0788a6b1b27152c2058d4709f1362e0088383072a0e441c58013194607ac00285c71b16084c65a85ef0bba189410182db155a363e33c85d89b0700146c14d8b992e07045278d8382323122655c005072206f40df838b072a0e0c0e08cab00260044651822b192e31ac653820915522c4c52781310232036c64f8c9b16e60564151810c995700142e38391037a06fc1c585c1072a0e0c0e08cab1ade31f40078d59045634041048aa91626293c098811901ba34fc6928b8902b6040c0874d7f87b632026bec683062e1c92683c46d1a0d0bf617e82f5040535ee25688a29aef0e743c348a387b61bac1d488a30c1135ce29a848484c715ac0a9425f84be0e241314d6d851a11940c2450185e6145c0909133017913f628085b309f935ae28d84f69acf021c1a981a29acb0bdc14881f70465358e17986f29abb167c0d84d5581b21a146ae82af214a0d740d784ed1aa9357634280d906c6042c0d78d558b261272211c42b08453546290851907a9095e12b8259025535362408d4ba0aa0ea2451d1151145351e22384109a870f246658bab0ada06725abc67116ae433a69ec5fb18760f5c28d84089a6f11342084d338a3a1bfa16fc2df040934be3e2884c9a5311dc0654d1f8436002c2ef85ef16a6079c5f98d1784060d8417a80249a2b17940f34c899912079a688c5690e91220e2fa88829a1f1d2435a4d0b8bc61b82683c29301360322681c4a3188133fe2c887210e9533de2938523033933ce3948ceb8e5a19d43a64ce58cb2337e3308cd7852a433a668c58d04aa146c28c819c999702b42ca819d0a320952418c0130bca20c42098bab0a42163c2b2846904a9331e1e983d7032f16340cb46c58d8a1cfa661c57502a532f642283a89973416c65bcc2f116532ce005822703cd32c61ed83a6995f146427f4ca58016086c64c4ca18bea09dc1024c9d8ada095264cc1e50676079a64ac21d191f17bc1014c8b97e6086c644c5d3040522d600588b4990f1b7c3738c838a3a1c1a3cfc023074e1e7c4264c7f860a184c11a4c758bf60812638c119004531b630e823498c3163c2ca849c98bf0d0c0954c5d8a92283a62dc223040131663908aa4832f146c0cb43e988520fa412a4c5785ee314a085c363021616640d84c558b3a167c3304c53852e0cd40954c51895a0ea2627c21d189b17bc3124c4b9a3a31dc622c1c303823112624cca7174a326a622c00b18892e960de81c11749311610d8038988331041d54c438096000a620d05520b530fe3428498987717ec1e94c2d8a322ffe2ca825497f317c43ad86dc9107196c330888304012f9634182ac97c30b041544bdb8d060aaa5ebc34121c12f163698aac850f18ec1434bbd8a3a1c125ddc519090e13ea5c2c5e913651f9e18287e696eb036c285811e85cb0d1c17290cc85db0bb434586f2850f0a1c3334aa58b2e0d9436d874a949b18b45da48d786861d22450c2a10199218e28d852902211fa633c82bf05511e3e29581288c17433c3a4860b0f0726cc3a6477797fe047a3baca4d16ea037455247738bbe078a34dc69b0bb11dc61fc86248b9b152420945c98cf642822e2c5670ada126a2dbc07d00ee0a64065445d885a104204ac7ab0f8e025443180f8804b00945c243af804a22821cdc02511ad05ee012817a832f00940cb40ad804a02b21cbc02521a50e3601290d685c300943f44255804a1732095c0250735049600481251859018e83283a8804b00941708063215100963c7844d17ae00940958cde804b0e341cb87770ee2018c32d8be1004a44bc12e878f089a0b843ba861f0c4217245eb825517f210ac00880788257012c5dd87770ee2018c32d82670b6e2f141d78243203a2f5c342812b203100965dd8bd70cf236cc5dd8bd70d0a04ac33f86790b8a16dc5e283af08ba0c243bb877100c6196c133878f089a1dd43b98731004a406480e8bdb19be2ef40258c5917ca090c31e840b04921e0a5edcbd71b552f165e285b70b8a18ac3bb877100c6196c133878f089a2f5c80c901d048e012c66f4bc597762f5c342812a959330645b145c98b920e5c5e24a5d97b6297406e8ac8987304d45704c3780861e1a5ddc2e100c617625dccbb917761c2c5db4c33a22a2302618c69720b630be43688c09813216482d4897912e0ea25aac39d20592c7e2c5835721bd2bbe5778b550266302258cca83163e04ec58c4c2d818200ea615c7930fc930a6848871a984f0c441234c21849a073260fc78d0489307681388ec983709344294c19982e04cc5824bdf80922f7a602c24d10b5)) (q (ReplayFast.packedGroup 6 0x21343ce87c5004603941448329038e294c0388a670ac2117c0bb8c2b017520be0e081bd0336291c0df8a3d189200540fd81310106003c1c58395105e24cc1d48845109a1e743e2802301ca071c12e8a529267070c0de81c10336291c0df8a3d189200540fd81310106333404f80a1000a0e2c1c1849f0aba12b42528d4f1a8a19dc24d893302ee0cc4538871f063924ce0e087e50f2600b43278a6e905f07040de8a47037e28f40028a6306960c94499849f0aba12b425281771a9e35143ef8677187e319c41782af03420c4c2c58709154a29ca499c5c70b82070453483a9109a1f1407282b1219507ee0e081bd148e06fc51e89330012003c00281fb149e0564531813314a9293e002800f001207ec0e081bd148e06fc51e8933149e056c536813514ab34ec52a8ae4949f07ec0e081bf147a24cc35b8a4f14ab03840314a4f87220e2c1ca81c114ae0b1c33c82a314aa347463b8a4f045608d42f788fa949f0e441c5839507060704527821304122e4c6478d2094ab070452f81bd148e24cc0788a6b20c61e6c81f8a55040e2b9463d8ae71aae08341658d61105a35a2573c2cd04052b96831903f038606fc4ff81d1082e2b06124807a94ab008c0e78c7a859b171c2dc85f90bf613fa0fdc1c1126631f46ac81fb059a1adc69290630f36008c1038209042635bc6c885ef04060b2407b84cd07aa361a35bc1c1037e28f40de810f021a040c53480e10546295a166c1c1037a291c0df8a3d02b2298c0998d3e83f707040de8a47037e28f40ad8a6d026a34fa0cdc0150012003c6248005037a07040cd8c7d02320064692810f174a31f408c8d250b8e0e440df85c1072a08ac5548d8701ba13c42618b88833700540e181bf000a003c00481fb059a036c06e83a9109a417c0e8824900f6066c00c839d0d6e070c0de81bf188631bc050804d18f2102c0ad482d87220e2c33f85eb05560b1c3f0c5db0df21892166c005002a003c004819b003207ec62487e1059a171c0de81bf0b820704087882d05462b0406f8ae5098613c4640482d837a06fc546815915a631e409e86b68fc306fc0de8a8d0b8e16e40e18c7701da2b9c35b808318de02840268c791b26056a35bc39d038606fc001906313fe213481f8417075201ec06f824903a10b360df81bd151a07040868acd01d631da0cdc39d03f60e440de81bf072a225c5dd8a8d155208ac0f586b703ee2b3407582e7069e0b34831882d0fc2020c026819a943f19e415546b7837e06f454681c3013e2ae40438c6f02322e9466441fb8722070c0de81bf072a070463d81190032347408681fb151a2aa411581f7013e1adc55c41fb838206f463d81191a3a043400c839103860e5406d81fb16e62cac11581f7013e2ec435bc087199d07ee0e081bd021a0e440df8395174a0a8c115815917022c4c0998d3a802b31241c881c3037a06fc1c58395070632a400a81fb140a2a3452a8b13192e036c44b8b2b03ae328a0fdc015189232a41ce80050722070c0de81bf07160e541c18c97143e0c240fd815913ee1adc64f8a5518d604f40058cbb20c5287e64b8015038606fc5bb89f7143e32f406d8a1b0546285a5bbcc97002a3124654839107160e541c18cb514aa32ac6538b771b161adc1648c6b03de002c3fe8cbb9776328a655c01514aa325c6248ca90722070c1c583950706070465d8c6b188a01046518897195607dc6c54cbb83d6325c6c18014977740d481f83a901be073a52ac1c30382081c00c804118d500560e081bf002a28f20fdc005037a06fc184813302b2327a00acb77197a070452f81c313d206f45238cb514aa07ec6d580050b722e9416d8cbb1776005265dc3d5195900560e181c116ee32f452f89e9037a291c65a8a5503ee01046248ca914d2325c25680e11976005265ecb77059232f410382030bf632b265ec005038206f4164810d193632fc5bb8c491952366c10d81d718d6325c08c802314ae1e740708cbc9b3700140e081bd0592043464d8c4919520e741c881c307160e541c18ca3192e225c4f48a471b5603c4535810314d203840e787f90f0e020c6cbcd971925225e06e80db112d365e0e181bd0142111c6564cbf837a070458980eb149d2dde5bb8c96996b070c0de8da696ef070c0e08d9b008231ac6538c491952171c1c885c10706005465f8b771b2e293c1068cb50bbe36bc17185eb0c4a1be46ce4daf9b2e36ac6cd81c3038201046248015195200140de810f020629a425680e1197732ec1608a568207171c2e081029b5707040de8a47000a06fc0ad8a6d026a327a6cbcd9b038607040208c6b1892005400285c7037a170406e80db0232326c0878dab00322e246cb84c29b57171c0e185c11446285c16084ca96ef070c0e08b7714be006450d4cbf989232a400285c7037a17040e082c9021a326c1658119197e19fc15582c11b3b132c65d84ad14d1366e6538005072206f41c583950382325c6cd82c9021a326c1658cbf0cfe0aac0eb822d01f60b1a6cdc207038606f40e08d9b13d2291c6ce8da784ce021c04f8c929b3b3124654839107160e541c18d9d18d6002c65181ef10061ff488a903f075203840e74d9d804643cc0f74d9b840e312465480050b8e0e440de838b0b820e541c181c101ba036c44b8ca30016075c6358bd30232130c64d810f1b2f13c465646b7802e) (ReplayFast.packedGroup 6 0xbd617a82e294e703841d54a718a5a1052537c3d307ae0f642668d4c94db15ac5eb47858f0a416a535c0d5062a0ab2533c24b039922fe02588be85ff0bfc292812c8a1f143c34486f294c72e143a54a5f80e6330a52bc3010d461c1a52ac2990199294e0248002897f12f425f8254949f43e40cb8b7e948f01340014a3d87aa11a41eb4a2da0b20912515d0eb0566174431ac6350d2d07260e482469453104c2338414944f1d1c19c82bd153d289600683c08f6b1ed43f94a1b800a43da50bc2c10cf21ad250ac2ad05ea0aba507c42b081d28362058830940b0d640f48c57181527de23386810b8a1a045078c2d093527a6252905a89df13bc87c49338496410c0e887bb0fed225e1ce911a905f17ac466482d873e41423f2c0d521f51f8e00280768fbf094c0e6445f838606fc0078076826304c40e381770eed04c6098840b038606fc1c5839508bd1e463ad90fc8eef011c65646b78582302a098c1c3037a028409846ab8082128601d800b045904c6025852d0262339c31680012082413c24284cd21f2336a22fc07b00ee003c12e40ff8946352c07f4393808e326a1bac1c3037e0e2c1ca8c008507176c6c7420f9b7236b40fdc62b0ba1071e023804b1925067e2e385b90b9617040258ba282e705cc6d14177838606f422380a082e7152c6a04131838606f40df804b02620134023819f02ee003c0b98076833f0e441c5839507062df42a58c9e82ef0e2c1ca825d038606f40df807b02e7102c050413199c2152c0268ccc823731dc1048d1c820706f40e080d30f2103be3988a34810b070c0de809e8047171c2dc85cb0b822e8c2528ce0802b171c0e181bd037e17040e08005189200540078009004627dc4f48a05010a037406d8a23142e132c35186a90d561a1c5148a2b05e6145c198856301de040c0ad8a27026a05dc69f8c791a761f8c44b90c504261bda077c1c3037a28140e089e9037e27dc1c8838b072a0e0c0878a2501da347463b8d25112e081c1098209172631346904085838606f40118a05038227a40df89f7002a00240078c49000a0e441c58395070631cc6328d0119f2021408d810301de288c678855d0a2204340b982830262067c67a858b02b2071c5164131838624540de8a05038227a40df89f7036604c40fd8ae505de083c194811f050b077469142838fd61fb484b81dd02f20dd408f41c78db633fa0b9c36d06de1ddc0bc411b838606f450281bf13ee056c513813519e903be1c8801507160e0c1ca800f19f20024639802318923404077820919fa081c1098d0d0bde0804133820f038606f450281c113d2046c002808518ca24540df89f70366040c511855d02e640dc572901d0652071c0bc872706f60d2c11f41738046312400a839107160e0c1ca800f19f200246398d0101de082467e8207042634342f78201009609dc66240ef838606f450281c113d203ac50d838b07220e541c18cf9141a07ec11581f7013e28540468cc4810b070c0de8a05038227a40878a2501da33c2011c005002a003c004802302e603bc639801907160e441ca838319f2312468081bd037e0a0c042815b16a233d409c81fa8507001400a800f0012008c0b980ef18e600646248d0107160e441ca838319f206f40df808502b607ec0988cf481df31cc00c8391037a06fc1ca81c1151a2aa411580ef03ee043456680eb19e103be0df81bd151a070c04f82851571021600a8009004631cc0b9801907160e440078395070633e46248d01000a06f41418b13045607ec2e385b9038606f40e0808503ee043459a8cf101de2d3c0258cc5014201346c98cf4810b070c0de809f164a021466242839a020e2c1c88395070633e40e181bd037e07ec0418cc501420a0c53f8249081601ea141c1c3037e0e2c1ca8417072507ee1ce81c3037e418c4ff903f082e2b040e641739892008c0de81bf038228f4523817302620a0c2ae81fa850734041ce806283f700540118c491a0205cc0e081bd148e06fc51e81350266298c536800f0506117c38f81fb14e223d439387ee88bf07040df8a3d037a291c0b9812f0266298c1c5838306390a160438cc485070e441c585c103821a1c25182c71a12295c2a4868f0e8e29c20b9c1bf004600140de8cf502b6152c0b941fb8e121c7c53881a186621cfa0b9c023038206fc51e8c49002a171c2e084c314d215740b990971a1234042508005037a33d40ac830902b614b45238c65001231cc0d9854d1a3218bc0d08087010602cc267858b0f2d06860de80230386066e66280bb889a0282011c0151892171c2dc81c3037a172c2e081c10336291c0fd808300462e8c05084471b0d008e0e081bd0336291c0df8a3d189200540fd8131001e00140118d3b02b602ec53484a50a96357a05dc1bd037e056c2e385c10341008e0e081bd0336291c0df8a3d189200540fd8131001200142e385c1004631e40ad80bb14d206862a584c2817712942a58c84804707040de819b148e06fc51e8c49002a07ec0988083000a20bc0ad8159126615740708a570546297c1a78023065a0a140bb87df0fca319c3c981a10b4a02ea011c1c1037a066c5238a57002a003c1518a5f069e001462486b7037e28f40fd813101060e0c52981d100e21fcc533879d08be008c1418207042608242c2858b14d629cc5738cff105a35e2499c3a9108a))) (q (q (ReplayFast.packedGroup 6 0x1e4c132804f017d18a61c5839517d90e8e0df81c313fa1194146851705e61db434381b3091218a41bd88dd1176319c1d180610dee358c2ff860115d2199c37981bf038627f40de8a970b8e172c2c4858503222bd457f80bd0792005c20346f38c5a06fc4ab86f309a51bd61c883950ca607dc406822c8de718b40df81c313fa0a340de8a97100a1e343798abd0486195c1288af5011200b2379cd67010e2e3413646db837e02e458285c1071633ac3a445318b820e2c3a48b850e9905362dc838301f6298a05cc1bd037e2a5c1a5871d064e02e458182f30a2e0534397850f8d061caa1b9c67b0e5505363b581bf038627f40de8a97016e16e40d985cb072a0e0c6e7814d0e960ec42c583730bfa433c580828d16990dce0de81bf152e162c3b581c313fa06cc1b98b01051a1194244866b11ba1ce437b4373837a06fc54b858b0ed6070c4fe81b30eae23fc4818905218a122437b82810e722af442e864f08b22bd20a6c76b037e070c4fe80b7037a06cc35c814d0bfa1bd446888dd11f21224140828d157a2c0432687530761053635c80b71b9e1dac0df81c313fa171c0de81b30b9617041ca90cf1b922c0414685ff0c7212245748aef120a23743a986f30a1e0ec43438af7075a130433f80d9055e1b6c0a640b9864e1dac39781bd037e2a5c1a581c313fa1c7405b85c7072206cc2e5839501721ca41d88373219e1c143838b010d721a1c146875311fa241488e84890e7e0bac2ad8ac50d462bda1b9c0b71b9e06fc0e189fd037a0dcc58086390c762bbc55985311922006c00c8ae90c3a2aaa298c1c30b9617040e085310c3a0ff484080388a63070c1c583950382010401d8229173d0dce0df81c313fa0704566861715560c2e0208019192102e639785c70b720e441c180b90e961c0c33a872a817306f40df8a970e3a02dc0e086cf0d9a2b3c08980eb0eb634e205bc5b907061c2405c874b06161b3c36680b7062206f40e081130b820e2c3848749038606cc0df85cb072a2d145108c1715b629946088be30ed6158c19880f10a161614173834f1a621cc469a86f9219e304c14684650cd502de38485b907061d2c35c85c107161d240de81b3038214c429a853306e60de4522876b016e04d451d8be91686142c30cc7990fae137a05bc76b037a070408981c3036606fc54589f515962b6407582e7069e142c26f8d3110fe21e439b91130c521e5405b812086e706f40df8618861702e42e0838b0e121d240de81bf06160dcc30cc14102761c4c54e43738e1216e41c1874b0d72070c0df8ab906e6186451d813513ea119422c8add0c962b5230cc3790a2e0bcc2e0838b0e121d24522876b0a6614c40e181b3037e172c1ca861910ba17f446d90cf0de61ccc3358a3f026a27d41468adc947f070c0de8a03051a2d1a1b9c5c107161c243a48a4506f216e41c1874b0d7228fc1b94ab9837a06fc5a4813515bd29160de81bf157128fe0e181bf147604d41a989f5156e11943268adc9477070c0de8a0308ca11645a3864b167d0de60de81bf038228ec09a8a4486e70dc41b783730a6614c40de81b3037e172c1ca85170c3221742fe88db1172433c37987310cce2d1c09a8adc86171c242dc838301721d2c35c85c107161d240e181bd0366172c1ca81c106f2433c51f830b168a288460b8a65182a304c3b5833105e6145c1468465159216848898489031e062c187c02d02ca047a185c1c3037a06cc185830f0e3a04cc5b08b6314162b945af4a3f838606cc0df81c115b62c1458189fd147e2c04185830f15cb1dac1798517051a11942448ac991ba22ec37987310ccd0de638485b9070602e43a586b90b820e2c3a485fd06220de2560c1330ac62d8a38ec1bd037e07045248133147d18663b682f30a2e1c7437a4379838606f40d981bf03822d145108c1715b6299460a876b0ac60bcc28b86f511b2236c5fe8d6d1826192c606858908b2217205cc5c107161c243a481c3037a06cc0df85cb072a07041d8876915922b045a28a21182e2b6c532858b0ac62b9414682890502304c5c18bb9219e186430d864f182a300c60685170036118c04487ad06f21e4c0b280b895cb06fc56d85c107161c243a48c170ac60cc40de8b450b160d5c0e08a65038628843b481b30b960e54572837b0912241446e909b0d722b9c60990cf0bfa2c4c60a86171806118c28a866a962706fc56d85c107161c243a48c170ac606f45a2858b038229940e18a210ed206cc35d85171822217437b846308b21cc46018c0d079236b2573c1b3091222ec0e08a65038628842e3839108ca35b433585fd0a2e1c1460a4ae5837a2d142c58357038229940e18a210ed2171c1c881b305de0b9c17982eb17062f8c60a8bd1159a304c2328ae50e0a295c35c86d3181e426c608850510652b962fe861d030a300c45c851510b92b362e583950c32433a3c5c0bd0f261e2a564c1bd037e1c5c3868ac8958306f40df870b157330e45a5461387160e5412e402985b619fc2fa875b213a1b7c55c851d159a42f4155800501b2034410282030bb209bc1828613025643440148ac1038613e44068c7f16ae00ec1e490fc959b19fc16d875b0bea1b7c1808acd15821a842ec4acd8bea080a560c5f505b619fc3ad86df213a147438386130bb12ae618b8d7d067e0aa2554c42b002212ac20983970785) (ReplayFast.packedGroup 6 0xac0e181bf026a27d4232876f0afe0de40d986530cae2b54044813701722ae4186818115962b64075850b00fd02e628b80b8826f06fc1c585c10aaa15445708ad7023f0fcc3a640b9838606fc4fa84650ede06cc3ca885f0871019e0e181bf005604d44fa894b027e0de405b81bd06e20d5c0c7818b06a60d3c1d88ab7159619341868add1572119428080190f0e2a9c401813703ee07bc6c0875b074500ae0de81bf00ce2d140158c1301720d5c1a983b10c9a2eda05cc1bf00ce2b6c0de8b450b960e540158c13219e14c460c83310ac6070453280b9182a145c179813d0386288405b81b3023e0ec42c587571206241442e848908b20a04606864f176d047e0e18a21037a2d140d9864d0c962edc60682810b121164335402d91261bda015c1c100ce299405c8c150a2e0bcc09e81bf15b6070c51081bd168a06cc1c585c1072a0a34232802b18321d3408f802d06520cb40b3816b17a22e8489b801917da2e0a08fc1c114ca070c51081bd168a06fc1ab818f03160d4c1a783b10a022edc5f1814d002e00646b28b82805b0634232828d0cd60dec0b4816d00c241d40168189023d0636146818c80570a3428b82f3066200ac0c6c193032206341bd806120ea0c3a015c3310ac61194146851705e619ac2d7818f031616840168165005502e609e8067038229940df8adb038628840de8b45016e171c1c881b3071617041a580b905de0b9c1758b8317c62f44566830d18260ec4232858b050a1d3438187e718321ae460185630a2a2c7a142c1c114ca06fc56d81bd168a06cc34386a30d3e303c60c855d0a221b1209ec067037a2d1405b81bf0716172c2e083950ede1da43b58c6918260ec460c90cf0c8e1e0a05cc06706de0d2c05c81c114ca06fc56d81c3144206f45a280b70b8e0e440d9838b0b820e541bd90cd1a46018483a8285223a1af46018325170600642018c0f027a1d343838c190bfa185c2b18101042a304c0e284650c7602fc5d0804f04c90c96033836f069602e40e18a21016e2b34192846518250dbe0de8b45037e0d5c1a783b1061a2f8a1a5c1bf00ce2b6c0de8b4507161704194833117a20e9460c4325838229940df8adb038628840de8b450b8e06cc1bd90cd20ea44741428c030fce04f4607855d0a220374335818d023d0a1683a80610a2a0ada09ec6870d3a30642b1873e8173070c5108289051a2e0c5668c1280cf02dc0e181bd036606fc38e80b902660c9450580670b4616b42d385110a16145428b8b5b16ba2d445b0813d03020ec4142834b09120a241468b1506462d7a1a5c5c7037a0bbc1758b15165e1a8c3f342858b8e0e440de890511ee1d5435c87030d0e1a741a541818b8e16e41c883830d9a05e63828a630e0504f60de81bf068e0d3459b830d0761019e0de80b90266070c50583250e3a02dc1c881b3037e0e2c0338b1500320a24177813d076206045af876f08ca05e41a38b37061a2d843008285226e02fc06d87b7165e431435e86f700621a1c59c428585de0a2400c81bd037e0e2c1ca804f00a2059458c812304ca1f4c0e28809006105e6177828900320dec142806102f106060e181bd141606cc325864d16b202945938459083e0d24631878a827b1c7417781c3037a04cc505828900320c940d98769069a0a14244837b02ca241403080bf0b4a1d5a033c1bd017204cc0e18a0b0e3a02dc0d981bf0716170409e806706de0b9c17982eb166e2d845978acd16be119418683b103021ae43698b5d0b061d54481885d15820e9634f874c830306f409981c314160c942e3839103021c145568ac116c617f4343873f11e62ff46b6430d8b8e16e41c883830d9e1c145318aac80cf0c3403343a38b720e0c287874a826f0e2c2e087490e9a053437a4067817204cc09e81c3037a282c05b81b3037e0e2c2e0806705020a345938b5f0646193c3268b5116b20ec467984630b0e1d243ab8ac11065019e05c8133027a070c0de8a0b064a1c7405b85c703661224691837b11ee077403082b716a2019c597813716c21f9c343869f15820d2e39f8b62826f02e409981bd00ce2cbc38e81c3141606cc09e83251a4607741bd8061056e2d441918b5f0e4e122443b88f712e204dc1c585c106961d3434386a916b615740364067836602e4099813d064a348c0ee871d01b6019c091406d81ba01b44ff84b0869702e41928133016e06f40df838b072a2b045b181010e7e1a2c31d8b2f17da2c62191c5cb072a186c86742b78036118c0cdc12302f3059405f413d837a1dbc3b68b5f159a2d82033c1bd017204cc0e18a0b0e3a0e2c2e585c1072a006c5a880670ede1dac5af860b16c5019e05c81bd026625c438e81c3141604dc001884d00362d4400b80db064a02dc2e381b3037e172c2e0837b0e4e01b4577806716b60e941d68d9f0812185430685d913661a04260406780da070c0de855d00ce05e4428819a81731c741c881c3037a06cc0df838b0b820e5454b89fd069602e4582874d0d0e04f434f869d158a2bdc19082eb01be1444632828515562b34580828d1a4607744148123056e005c00d81c518da2ba2142c01905120a14091413d8b820e2c0df80b9160a1d3434381bd152e04f41a581c313fa1c742e5839516060bcc28b8531219e2c0414684650db60e8c191832115662b143148aab0032180437b88d90582)) (q (ReplayFast.packedGroup 6 0x19c05fc5550aa22a7408f8a9280cf01fc03681bf038606f44f98465051a1dbc0e08a39128606cc1c585c10f321eb40ee879317fa048c05f8667206e1e8c0758a9d0e9a019c1f98a8701be2a4a075c2870c72017a05cc1bf038606f44f984650ede250c2e381b30716172c2e0801708121e1c36b874d153a155419385d10f2e18c488e874080ff06fc0e181bd13e617cc3298651150a0294548808b19b501b60df81bd038228e42858517152a060454d4061837e00ac016813b028206f42bd8a910afa0ec41c585c10ca201841938321153a2a1c3a680678d4e1a6a030c02d0056050409d81bd037e15f41d8857b1522195c54283490ca2070451c8579152a060454d82f3038627cc0188a9908ca0a3405b81b3212a17fc54683c9017236e2018c02b005a04ec0a081bd037e00c42be857b0762192c5484031805600b40a0813b00ce01840de81bf0b960e548678531153a0c9c2aa876b0bfa070c4f981c1147202dc2e38391036621743cc88f510161f4439f868700622a3400d83e5074201b454d8acd0e0601041b98c9080db1a1c0de81bf0b8e170434484cb152500c634381bd037e172c1ca90cf0a622a742fe81c313e6070451c8391071601fc1918a9b15021a2c00c828900622ce45434067837a07040df8a390a2a145c546807f1535018601681bd0056050409d81bf0b960e548678531153a0c9c3b581c313e6070451c80b70366169422c846315222a34325864f00fe0ec45428a9b069a0a041798b4c805b00ac05b81c3037a06cc0df838b0b9617041ca837900ce2a2c501813900da2ae4179802d0b4a119422c8463168e2cfc59d864b0c9e182c1d88b23148a0d541408331169900b6015837900da2ae428b82f3027206f40df80671516155c0e18a03016e06cc01683b10afa21742d789030b42444c030875706e20adc0758b3b00320c8c588406180560de40368ab90a2e06cc0de81bf00ce2a2c2ab8139005a0ec42be885d117223d448181c3140602dc1c585c1168e35b408987570ea21d241b686eb0e7e2912016c1bd00ce00b459f813900560de40368ab90a2e06fc545855703660184080c79510be10d2016c13900560de40368ab90a2e06f40df80671516155c0d980610b5e444c2d082f30386280c2e385cb0c9628fc01682b7167603ac00b8445080d03ae88985a103350186015806d157206f40df8067016e16e41c585c1072a0e0c2bc857b16862cfc3258b4700c2194422280b90e92373c3a58dc9148a18ec36a86011632176458881d504b902e63ad85c70b720e2c2e084f709fe1a04069872b023e126a030c067037a00ac2bd8b3f0c9600b62fe8067147e06f45a3802b06f201b455c851705e606fc54585570386280c05b85e90a6235b452288b911620cc4030911d005a040434386890d1618e431d8b4116522cf405c8b1880db04e40de8067005606fc075813700da15e42be8b4303020ec209cc1bd00ce06fc1c585cb0b820e543b787690ed62d1c1d88b4b219e05343a64137837a019c0df8a8b00560de42e383910a22142c28a8b4116862cec0c083b100fe28fc09b81390e0a1c1c52b86d30d3a2ca45998a450656036c17583510fe104e603f8a3f037a2d1c07581c3140617f430e8b11003202fc03088b9030904de0de81c3140606fc54585cb0b82013c029844f167901fe2e5839500fd03ae0de81c31406172c1ca846508c62d1c59d807f8c2e433a036c02b037a06fc0338a8b0aae070c50183790366172c1ca885d0f2e16bc47a880b212e22342d0911300da2d1c8678acd0c2e2c4459d828905de0ada036c02b037a06fc0338a8b0272155c0e18a0306f202dc2e383910716172c2e08663051a01b4343874d0e0e1c0c52285fd0bd6040431c863b167a2c6403f8b4101722ca41759111056e013c2278b3a817306f40e18a0307220e2c05c804f017e006416381d3162102e61c585cb0b820e5413284310bbe074c1d6862280ff06f40e18a03037e2a2c1c5839501ba1a3c3f78b29009e09940e281d316220064177821480db06f40e18a03037e2a2c4b3838b0b8206845a5874d0d3a1a7c5a08b2905d60ca415b806c80cf070c0df802b026a27d405c8add08ca0a340de807f07621da4033857f06f202dc2e3839103660e2c2e087571202240c5fe81850bfa044c3a48a450aaa217428b8ab901d61c1a089c38b0b8233ca075c68711fa447448181b3037e155439f885d0656144455f86a315ad02e60de81bf00fe0ec43b48067038600ac09a89f50afe0de405b85cb072a070486785fd0a621d5c522872911fe240c48285551b9e431405c8ab9159a185c1858aa68173070c0df89f503660bcc28b86f710ba1cec22c848915aa0a043278ab680ff019c0e181bf005604d44fa857f016e171c1c881bd0366172c1ca807f15ba433c32686470c9614c455b8ad5014a04dc5228281010e11646738cef0ed61d6c5c28ced0e0633a455c86ed0dde2fea03fc067037e00ac09a8379016e171c2dc8391037a0e0c0e0807f01722ae418681811596044c0758d390eb605e205cc1c3037e04d44fa8ab7010e1194146876f129604fc2bf83790366145c05c885d0f2a209445c8c6704da06146b3860101d62f0205cc1bf0b8e070c0de838b0b9617042aa85510a5e2b8456b874d0a6204dc2f98651014a338c67085ff09760ffc569407f80ce) (q (ReplayFast.packedGroup 6 0xfcc74644d981b20aaa268c2b30a223ac20c9c52d032511762b2856d0825106e29186fe81ff03fc09cc139088a10542088a4f080733a42568cc487c70f8c1bd8eb287c7128c28a41399d5212b473540ff880604e41d0839d0baa185407f84cd08ba183c754858707c639dc06985a7093a375431882090aad0f8e26682cb09b213441f1863102090f8e66c8cdd073a17442698897222a20141d481f308b6082410583e30ff61eb420d8ea68c1f174c305c44507ad161e751862907cd11762d785d319da3aac222845d082a0f3c2f383ef0c1e09542c8865881ff185407f860b08f6174c30e8633088a43bc20a8411082e0eac422900f118e18d473d862b0b0d18d62e986c88c67336c06c8631082610544fb84b08c631524267461d873a134c44b84170822301c2228e81073a291a305c5af0ba633b47608eab088a117420a8ebd0a86152412a860b1d8903fe07f8ea30c2f338430640ff81fe185c75440ff8c3a03fc314c62d1d4d03fe2e98445082a0f4c29683d901fd18761ce9041112e413c20b847f0c3714b42094617888a1054208852d082e204c23f461599a63a44306c445082a293c208460b8e7a13845d38731188d16f63168eba8b5f10f421384108b5b234c20a45a781a610822d2c5491ce9161e73c85491cf9100e74683f31d163a1c1ce84450822105420b840307563a2488a85490ba218ac747457d8a9217344fb84148aef159412a423984160e742bb857d047208f4571457d89a640b482f8237039915de1058bf5210e200c3fe8787207e08ec0e6455789a6132682f8bf11cd5131e26485bb098d1406288850107562134424905f0f8218d40e845018c6e18cc0e885010d2d14461ce904109a6225c3e0905f0d2e18fc0e845018f821fda258cead0c563a9a227c24d1d7510b63158e7087e712b473243e9885a09521d7cc2f0d2904e61d785770baa155c15590c905ae12c41ce850107d2144418e8389027209ec216844f0ba60fca280c5770baa155c1ce875b10461404741804d10b615ee1268eb087d30c2416b85570a620fa47598ea31d6a11142088415082e3ac429683ab0e6230a44234531863a14c409c43f3888a0fcc20a86610ec2153a2bbce8707e63a222abc5d301b23384751844507a643e42088555832e1052298c417099e225a297ce83148e13bc269451187d2144228ac4ad1cd9144673684ad1d65143e0268e8282730e2419a8337082204e403d45018a9217342168ad089df18b475843af86f6100c2ea83e7075e0aac16b84b18962133e317862d1d7d12c62e9875b0c5a3a9c22287910cc20a5413d43af81aa0eba227c5d51d0201346028ea6875f0e742e9837b075e3aa47408e6b009a3a9c3c3824d0ff243aa21cc5b30a9d107e2088415082e14b462044039d0e3a34222837988220de420a43f3888a13ba1f4c5d50a961bc4514849d0892042c271817a87cf20b41f2c897076314b403f43af888a29ba0b1c0e721d6058c124807c874b105c1d1c3d903750dee25184a51ce50de629684171a050dce1cf882083770e744ff41a18bc6068205bc1bb016d072602581c886e318bc267414f8372053a1b7c685144d0db62f18a0486ab17946a142e586420b921a7c3e707d10d3641884108697011c583434980560eba198c39d146105e6233817882d319dc0b442eb85d62dd2195c5dd0ee10ca62f08a1c806317ac01842318bc6285a082c685020908be118838f045d0c9e0688ba4864b094452643238bbe313a187c67b21390c3633d8bf8861719e45f0413f81a204fa183c34114bd0bbe2918a5685db17ec1eb42e786d63572162c5fb07a90ade6228d1e851714745e2428988f22282143c0d9187d0a16183878e85030d7c67f426d8ae6235a132c685205d08b62f28baa842b1a1454f41d58aee0a2a0d9c4170821068633c82c117c20aac18480051079066e1ed83a8832701fc1d5418f868606362b78748831717ec2ec41858bc60b140f1418185b2060417e816683030b640688167055e0ccc16341798b7a170c23483c3078205ae2f084c482d312ec24c80050789059e06882aa82bb129c416414d8bea050e1378204827f19fc16e82aa827b19e4359413988da032c21080c8826f174c21283c3024711a4208411f87220e5430681f90465044e82187bf20c503be3d9869681d706f40e08005021d037e80c901d117d02fe2f488cc8173113420a40b7851a11943ff402b882a00ac0de81bf02ba11146a040678096019a03fc417082501b6316901880cf33340bb8d4080c3100400a40318bb61be4310402d8c5603ba015c5c70722070c0de81b3037e0e2c2e081c1016e00ac0168141027628e44f9803115321dbc146846500c2019c1d88113069a1d243ab8a9d11fa240447c8555064e44745fe87950e7e061428b86870bfa1c1c54d406780c206fc015802d0282070c0de813b13e600c454c84650ede06cc1c585c100da01fc0338d6d117202fc42e4067805600b40a0813b00da01840df81c3037a27cc0188a9908ca0a343b781c11472050c05b85c7072206cc1c585c1072a17f403386b90eb61d246e78a9d0aaa0c9c31d87970f32217458c911d218a1cfc343870715360bcc30082ed06f62a04543834703a62a2416d822c80cf17f403f806d037e06f40e08a390b8e16e41c8838b0b820e0c3a5870515360bcc2ff8a8d0172) (ReplayFast.packedGroup 6 0x1692410c4a509463c32405c29b219d202639b85e51fa91ffe83380030ffb105c4378b0908251fc60218002836711340d947ef808a1e1a3f3c0d51da11f4e02585d31dbe3c0c126862d117e0734121883f1dcd1ede2a480b880ff052c0a2852d00fe29ca3d6c62d04891e7e20b81628f3312b415985008f2f153420a4793809240b23c7c62d0c5e3e823c5c62d0f07012c81647719fb2176c7ea476981aa3c5a3abc20505ee080230dc04914a6419c43784170c3627a23aac277112211342d786668ea71cc45bc47518eb6196a3a0c5d319c91cfe2ed8f08846b080410282f704691cee1058bf08e6f3e042ee8f9c8e670f6c1098a7e8e53174480c9119222a1ee481f8385074d0fce1f986428e4f0fec512471d809a39fa0bec85917e101ce0be8072827321cc09c83a68bcf417c5f8452f895a400a0bec0d501a203640be85e71dea3cac22684ab082a10447e0852f082e37f408c86f71fca176c7f083db04261e7a37bc2b3095a039469783aa807b00f401c46f3a04e43aa298c4ad056614c22f3c17d01aa03441cf85e70bb617843798fc51e963f0c026844d082a1bd42978df68deb409c44446f3889a0e7c06a844f1d9e1bbe03e8ef8870b0e1432146ed85b61b8a372c5db0ba61d6c66f87908db701346f14667a19e19722f3c6670bcd058e00282b302c5199e0be85dd0db63f1c77784a7089a199a36dc3450dab128c2528efa8bcf113425585e68ccf1054296839f105a416c433886f207e000c333862d1fb1199e11d90ea82fb03647c4866702f91b4e832819a8ccf17847bd86479dba184e25283448c0f061c05040c1818240c41b380a08af714b405c452fa0620304050859306cf0d9c0d6444f894a107a0becf8f089e05f47bd84ef889a12aa227cedd094e17747bd8345889a107a1a0c52d02b905f61d085e682f314b4316815c827318f4303407380e6178406c80ff8dca035407f80d90dca03542978ea71cd604a625283ee81ff39fc74e807d8c5a291c269407381b23a1c09480ff01aa00142e980731d2e12ac2158179082601e403e852d0b1e15ac369838d0a9e0e241a28d7d0196195c1fd82010782081c24f817d1d6215ec316813882fb416c0be8867207e113c5f8824d1ce101ce06c80d501fe3a1c1248e97095600140bc842b082614b430981290ba601cc1a083430b6e04e42678d7d0a7e195c874820107f6081c1e0849f09de05f682d8867207e199c0e5413981b21b943338780825303fc002864702523a5c21581388253191c07f80d5000a05f41c3812882fb191c36d80d901a203fc06a80050baa174c36a837d04f63a5c2ee84ab085605e4209807d219e163c0be83370a9e0aa432d875b05c5191e36d86170c8d1b6e1c486d48c8f036406880ff1d0e092474b84ab000a05e421584130a5a177437285d50ba6433c12e837d070e0cd413d82a90cb60b24171875b099e1b6c269880503e6082c32387808dcb0e7c75146db9d263a540ae8e668dab03fc06a800500e604a636686d300fa10ac74b407380e604a40b8829904b904a607f8e9680e7438403981288da7438403481298ad6104a01ec127025214a401e46cf8b6216ec27c46cd80ea01e42ba90e08d930e2c1c882c68d8b30cc34a4635882a10442c685670a9d185e19d825c87c70c0438343bd837e070c03a40ff81fe0ef41f186168b4b1cc438d442d83a219141f9c7b90fe90f8e1f980d90baa127c24d854905620e7421683e31d7510b624f84ad0c6a10b42ea85a5093518d615885d50936152c1ce911909a640fc0e8824d148e3a1230bc0ff077a03647438ea919b60ac42be86168c3b18bc88c46179d5a3a9c298c7310d2e18744614511873a2f221f1cec30c56446481f88bc877b0f8c75480ff0a220ac429882b10a220ef475345318a023ac2288ce891d160fbe31683e68273104c372807c81ff04e407f43e9884e0fa20c9c359032506062ea85d30301064e1ad8c7480c70f64031418189c2354424c40ff8302064c07f83a10bce0fbc2ea83a10a22036410a82ab0c6a001c16482d5001214c430b849b08ba1af2288c0d309e2144235ec41514522ffa0c0c193030203fa354c35b04091a9e2e98275040a0d94330469f8eb61c8a34dc221040519ae75586eb1d49199e75482b31cd518ce17c81288a231264319849c83030e842ea85d301b208540c082ab09a214441ac85318a92152c298465389fe16342ca84148c8f3ae41598e6e8c6f0a4c0654635850e0414319c5650995185e2e085cb0c2d0fbe27083ef0589185e1d0839d099a13a427084cb04aa126c6648c6f198a04c407b41ff84ce07fa307c66d08de189a2dec5690e79144606c81050936146426585b109fd134606c860e832703fc0c9861709a233a430644d18b4e0e8426385d30baa06041ce84d1109a212488a905f209e1f042de82b31456120473d851109ae3af22deccc50c1913461d58417088a10420c9c5a703263acc73684ef09a1064e0c985bd07cd18c681f90350f66073c1d486050d29064e73581931d4d18a61d583b120b5064e3168192877b0ef41d5884d0c3b417c45e43bd882e104c296905b1862219c31f83bc8a230b6c28882a9179a42940788b2c8c1f0b6c15545a79d0e333c3064587844600fa0c9c39d0ba244540c94557860a1c1a28ac2d902cd064e0c9815c8a230b6c06a82aa87e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe941ce86ee837306dc0dc80e28f9b079c0f4821904ad02363e68805011929163168ff49067213443786288dc317c4370461b8bde20ca2d2c62b0b4905d60268174896312c430d83a507dd186e25883a51dfe01343178b5489630e9406a84b11ebe18bc3fe44b1889e113425283a5073a1ff430d84b08397415c0e54a3f853a032a51dc4ad1165204e25284471a8e105420b852d102528e602390669463011c70c4813902627a2515c1890295281601f85c8940744540cd49fd81a23cda1f9c3f3039927d60268c26920b03547a3490189460f9a3e4c04903121f2483648f180920624482906c91cb03540688f1e811b23c4472808d000523de06a8ed68f931f2407c4841988a210245ac417081d15560bb84470aaa351a457c11905620392450c4a511ed21561608231115e07a20d0c2c903410e962f98445140a0f4c1d284109097001410e8203054a079a0c7c6b3031e1aba420cca5177e086c5f9820303ce0a3c1b082fd0255124e24985d890672d4c10e81e71a2e0792418c2fd004915ce2b98430904f1ad435687ff86022ef20f6c6810bb104a63978230807f034401f81ed02523b223e9c0d101aa3c623cfc79f019e034c7aa479f9e32035c795412983da00fc0688f2f007e03440f680d902523caa3aacf890bbe3f82338c4a507530e743ff4375894a066c413884c8473082c61041ed8ce20dd203ec39d00f901fe1ce8830807f08e403f803f01b23bd201fc07f007e08e43388ede80ff01fc11c83a903da013406a80d91ea90ea606c8fe280ff0dd411c879f073a000c42680d90fa6178c03f82390ba60e748018901114212b43aa885507511f4e11c81ed0f3f012c02688f501b20354741475584d6066231ac3db037501fe06c807e8c17014c5614095a116190a03fc07f0ce202520f6c62d16a9025601f82391abe183203fc2391f5a08e401f8f8900fe012c0238ea31c92177c2e9875480ff08e401f8f891fc618b42f18fe50bbe3f841ce85d31dea12b43698dfd04362efc1018267054a406445a901d179500fe501823901b2035401f807f038a01cc77a8e49008a05943cf80d9047200fc0e280731c920e742e989fd1fc61074129880900be3eb43d187a70fea205c316884080ff3d5447a8e82807f0e74515804920c61efc3c387f914a6213406c8239000a01fc04a82b3095a20cc5f8906707520394103841707b2045c08c8163007e374a04ac39d145601243c388170ff203640e282390fa501fe518807f012903ce126824280ff28ac42580d9073a174c03f820b0c1607b40cc843307a610441ec841713e90256518839d145601243be81891096035406c823901d2174c03f8207012a18d47dd407f873a28ac024877d0f8e40dc3ec87870ff2418c529884d0312212c2ea85d3039e0ac403f830905520b2407980f915e62eea518c84b01aa036411c80e90c6a3c12515c84b01aa036411c8d450c191e7e1ce90630f7e1e1c3fc84ad1066419c3cf8e4890970e7406c80d504723d540248787102e174c7f1824d0c5a212c45f8fac944f12b40cd4a21895a410a50ec11901c9285e1ed8c7094173adc2ed8eba940b183422281310829280e0e28374812b080c10082c90129212e316884a93ff3fac2ed8ff08c1708e44fe839d0ba623d44ff8049031241b43e480f9099a182a4ffceaf0bb63aca4fecfe50bb63f82480c8f51d610d167ab8d490c1908e61a289010472111420f49f78a9a104a11cc5e304722082480c5e304723fc41bc8901089a3a9a480c2390bc63fc4412c4a310490d161ba89f7120208e41a28ea693ef2094480c23911f3129477c4841849a210211cc62d04721ff625283e684731ff4338823891eb174c46e4671874219c23fec2390bc63bec3fe8e6b11e711341bc47fd84720fbc2f18efb094601241ce8a530ffa419a394c39d18850fbe06a8ece847308e41bac3a106e908e61f7862d1dba174c394841d1c4201cc42582391dc90fbe1f785d301aa23cc47c8a6f073a111c5238c431cc523ce1f788f3094623d2479c5db11e50fbe4808efb09460fba4fac049037522be12488ae92970e7483349058f7a052a04ac2670129240e77d89018bb63bda467c86d119d23e62e988f68ce3177c2e984450c1a23e41e98383072a05dc338827b0cb923f61b0827a91bb351c223817711b9236e0bb88da91f3111430685cb188a34f247bc86f109a2bf41d44825873a2092372c4d706e518d62e984450c1a0f5c2e585b90b8e18d437284fa86eb0014222860d082217042e583750861212e126839d0096212a394c39d0c5a093439448f59a261832479cef71a1a183246eccc70829236e6a384471876155417648d998aa06b246bc0d11d95234e253905a918f0d740d6480984162b8a3b4c0d10ed11cde39b85df10111dc63b885e10bba401a43ac7fb10e922f646388bc917722ec79c48d19f7a176c7df48c78bbe178c80348bd9f3e176c7ce485990b23ff245dc5db1e751cfe39f8f0c9173094412248b184a21eb2450c0d51ec5224e2569066912301247154631895a18c2446c0470496409243bc59d035921767b585db1edd21662ed90029093035406c8e2a8fcf03643f3477b8ef643aa423c75b0e5920fe1058a66870b094c1c2483d849643aa419c0450566044a418c41d20d120a612990ea8fff01343ff482580961ffa3a1c62b0e86) (ReplayFast.packedGroup 6 0x70452e868914b507761c585c10e3e1d1a08fc01519e206fc1b781c114b206f459689af167627b450c8d2b0d0e1a1410a84d9050e2aac62c828b02622f745ec858b06ae0bcc28b81a30fda077409080170032006c831877517a640fc08f8bf11a3a17942ec436f802a28646958cf10d0e06fc2e081c10566347410a84d9050e2aac145836f15f2036c53c868b14f52be657c868b15f50dbe38f836e967700540e181bf02e2326c00a81c1038633c44f68b1f81562ce250cc01519e21a1c2e381c30b82070423d84a7098a2c7c4f68a19167331dc59bc0b51a4d2cce1ec819c943300540e181bf01562b1a4f6c1c3037e070450c89fb01b627b258fc015162f3324589c01502ee349a565c0151a4d2b1e0b88c9a955f005469f8cd511e23492250c39103860e540e084a10465101e2e385cb080e20bc2004aa3838606fc1ce81711b0d018602785c70b9600440304a518412073a525c6770931206681081f08d57070c0df800900ed0c9e0de81bf02b505ce6a08d0502ca32b2075c5e921510056075802b037a0704068810f16260e0c19385c70b7206fc1c5815b000e0c742098415088a13dc55583b90b8e172c2e084cb170a2b2c3558b17002a040e027843081d7070c0de80bb064e03ac23d81030a920344342854b07060e2c18e82af059205cc66d8db906222062075c0d1037a070458f80ea903336e43178b3281d70e541c1832704f603442e385b90722070c0df838b0b82070481580eb162613dc52580b500160024261825b10322b1c6708b7d1a12357c135824b1736294406e8aae90330e541c5825b0b82171c2618391038606fc1c18d75194e35bc67e8d57094a092c40c8ab100a62842525d02b0b8e0c9c098852d038606fc2e08b3902e2003c2618b37072a0e44115838304f62cf45638d091abe0824525826b19c1292e0df81c116da292c06e8aa296730c9c59c8b3b167b2b1c6424b3b872a0e0c193827b037a0704068810d05920e440e1838b072a0e0c5638ce116fa09ac05581f5121e30dc4014b39826214b459bc76f1ae92cd63b78ce0966735c4584cb0920fd01c60e181bf077a01c403b47d9a0a61f6481b4b2f965e01c422f4b2f801e0ef2595c1c3037e05c2594c3b909352c9e049909f03e12c9610490288d570e440e1839503821aaa591c5c909ed2c7e266810e958f14b4098876e8f0b14b43c24a5b958e037452d4b13837a07045894b1984d6421a58bcaf31b0d2c56133901496270b740864b11917e2c2680888e0960f0e7406f4b05a01e23a2580c5c70b96062c58047e3838606fc3f14b0384d62fba580c5ef080d0e661c5839507312bfe1cf902491270e744494871873a070c0e081bb20c60f6481f887100811a7e33d869e95fb0e2c1ca807104c11e2e00f89ec85eb0bd42fb908c80e31e2c038824910362bf2577c02b0b8e16e40de838b0b960e0c5774afd95ee0e74003807d1aea33846df862d01bd2bde0e181bd01751e2e0e181bd0f1609dc04f478b80e22bdc003839d00fa36fc3c58ce095ef01c440d4af58c5a090a579cd7f1b512bbe18e80d502f52ba65a990ce95cf14b4184802a8337066c61988b2874b177c1d24ae58cfe0aaa571c29704652b8633c8b1695bf086415c8acd959a322256ec013156607a410b8c5e95b717743124a9199ee1c121aec68501b20d745484ad980262acc62981e895af041455585190b2a13fa2b7c53b0ade2aaa56ac68501b22b4c26882ef0582320c1434ad38e0a2ef42918498959f147c29284988c67149431946e78cfe403437383e38a3a0f8a566c0050406175c1554acb8a364022564c29d01992b161b181110355144e08881ac832b144c00e8605032a02f2561c5e503c9060e034818286db19e4160836c958317ec4204abf867a054a25cc4b90e0d2af6023877c95730e7c3c342df84ea0b7a04ac09504852ade33c82ac9473107451c48af8bda176207bc0d90d0a03dc83682c90f7622bc15545658aca164412a4a2b809228aa559c0131a292aae34280d909352a1e22e8a86954f0b042f181e28dcf19fc16d85f90dcd0bd613282f5042910e62b2843909892a7e54f8fa51f56129c7714a9f953e2da47734a9f895a12947dd4a9d99f6153a54dc4fd09f6146c1e94a9981aa03440d64a958bd2433a548c363055d21de04f88770145136634284d8951b078c0f085d5000a0aaa545c0d501a206a20c1c57503050db61b682ac8e0f19dc24d430d8a4e1bfa17dc30d0b920c3c17d85dd0e0d2a262eb8413093612742b68a878a321af2542c5650a32163412a4a7394e60f12540ca2921d2105253fc197085202b420a4a73878e065c24d4a6f878a0f0c28c8c9c94cb10ac1e1486b80de330a3e6c00f0f991dbe1cf886a816f1dbc05b484b8bde212a0bac62f02e927d631789f489a319f426841698bc205a205ac00d01690ca633b832894c717d41004a5f852e0d0c1304a578862103a527c62d1f19236613b844d11b2029a46bc1770c191f4e22290f88c37177c30d46718bde26ca111c5ef0446080a1d2c229011b002c0f3407d80fa02341d287d280fb01f4338808d11ad28160688ec88c5314b44f444b190de21342518628875303547ac408d875212c41d2803f073a0fbc252844f140a03548548f5d09ae1204437844d0bea3a040468f44949b18b47f946ef89ae3fda1d4c3a9094a)) (q (ReplayFast.packedGroup 6 0x1c46cf862f008e40dc80e824504a2365208fc11f0c5a18bc6e7411f823e1042145cda303ba350208fc071073a047c02384450f0e205c0f7c24504a236b20bdcd3719b5051e0e181bf07160e540a3411f838606fc1c58395023e051e03d8b2f04b9047e2088445195901c618481bd037e018c06c815900e2046e69f83111b3d01c618481bf00c608540e1839500e20c2403181bd037e03640ac839d0056046c6a9862f02622d5208dc309005604c4296805b062234646608165010633bc0bb8db8810706240a3407180f62cbc30b4063805616e40de81bf0b82153c06a815880b70054038841700c61f8c64d81ef00c600140388417002a016c69a85b9071617041c18a6101aa0e8c00a805b1a6a1784031800500e2105c1cc83c280c7005402d8d3507160e540bd828b0bc2018c00982c11135018e00a8d1d023e0054038841713ee346c02d8d35051605ec1b7811b19e2127c1c98d2b073e326c04184130a5a1f64031830905622ada08fc28b06de0e4c00a85b9071617041c18d39023e0e8e2a7825b863a00aa08fc01502f60a2c1b783931a56046c24f8c9b010606f40df815b0a5a416c125862f10d2047a08dc01500b634d42f08c9b00e2105c0e1838b072a070441583c7077e0034678811b00a6015c12d89e701ba284208dc0151a3a326c1c881bf07160e542ec8b0104b63484115824b02362a821ccc071082e005485484110796349a1c9c01500b634d42f08071082e171c2dc84bb06520f1c1df800d0bb20f3420384fe86df005402d86791a690a2e00a817b193601c40f7c36f1a4905ee0418071082e005402d8d35038606fc22f86ab00f605c468e8c77049234941ce8d270f0e1fe443988ed1a5a34842ed86790315020e0388417002a171c2dc81bd0b9604c404187e302f6346c693804902ee3322041c015072501c600a8083072601c208fc015037a06fc12281750612056468d411381aa056a038c0150106326c5898cc9022634941ce807110a231dc43880150106326c5898cc9022634941ce807110a231dc02d8d351a3a178c005906d20c633c482787a1023e017c57e81651a36077420986291a5501c600a808300e1044e00a80831936044c1258015022607140418c9b037e07bc68d8cf102ca017c3d19037128a0e644a741ef83ba00545898cc90106326c0e181c11a560e7c4288b388227005402d8d350bc2347400981130492047e00a805b1a6a0b040f44113802a34745898cc90386070459c80150026016c69a85e10106326c428888b0b9e0e7c3d38d2b115612ec42a8d3081c300240f786aa810700540df81c302e2349469381771992012c22283a316fd01c60898c9a80b7005402d8c9b0d0e020c03880db87220e2c5f54071802a070c0df807102e2349202dc01500b62c5a031c0151a36011406d405b80c6010c0418687002a0e440e181bf07160b1c67880e1093e129c2568d2b1a4a07744158d1b082e05944848b8f00b5038600a86870106038403180430562171c0e181bd0b82047c0ee8d2b098a0e7c504808f0f0e205c1928d30823f010c00a8cf1038606fc68d80db02ca2422070c0e1023e1a1c2e085c7098a132c2f2868521462b2a08fc0830d0e1b22070c0830d0e0e441c582c7002a0384678824900c6010c00a81c3037e047c68d816512122e3c02c411f802a06f40df80d5023e34ac0ad839f094e1e12089c2511a6103860318015038606fc08980e113f633c425384ad1a563494555840b1055038600a80630386070414589e701c22842145c01500c6070c0de81bf00ae33c40b28d1b01aa047c695815b094e102c517411380c600540e181bf038227e44f58a3301c303746784063802a02ac63b86870b8e070c2e081c100c62cdc26540db802a044c6784063802a02ac63b81c303822cdc00a80ab18ee33c402181bf1a4a0e742568063000621341d5805300aa2ac2031c01519e212b41ce86870722020c1c582c7038607040e980630081020e34380150b8e06f40df85c1072a0e0c070828b1626332406d80831936145c0e284cb0c16014c0558a931896021c13d8aba8c1700542e385c119e2132c4f64517802a347400a80831936036c14580e10d0e171c0df85c119e2132c159860b13d9020e07080db082e00545898cc90516349434385c7038606f40df85c100f633c42658b2f049227b468e82b321d62cb43fc80831aed036e145801501c2349434385c70b82070467884cb13da036c1d58afd109a417c28b8c9b077a2cbc0048d1d18ee0acc5f8801914b1145e00a80e11a4a2c4c664839d0fe1036e0df81c117aa2bb406d8a7486df10746984327863a0852145c01501c234942568cf083df2bf41de40e1802a038458b41138226346a0eec0d7023f152c19340e1802a28646958cf1038606fc0e0808103ba03841598d1d042a136455985e5002607a459583090592081c1248c9b023e346c0b281ef163e24220f7c165002a1e1c831802f10061e8402c80ab010e312c0f78d2081c302040ee80e1093e005467881bf1656326c08f8d1b208605943dd894720d9047e00a8c9b143234ac10a830919e20e2c1ca88231a7218bc08f8d1d0bca004c44d411f907a092c53e40e1802a33c450c8d2b01c2047a0eec0151992070c0df8043158d038634381bf042a13641438aab051607741b7868d01c21a3c585436f837e) (ReplayFast.packedGroup 6 0xc246dc862f03dd018600a812f073e0a2a02dc177099a00242e58395070617cc22283cf05da0fac13d866680570054097802b051600240df81c302e21ddc3b7402b802a077400481bf038605c402d81c1016a05dc0e380670056018c08c806080cf00540ee8009037e070c0b8839107160e541c1876f16f9018e00a81dd02ee00240e181bf02e2071c59a80ab001206fc0e1817102ee071c0e0801513de15343b7801503ba018c18481bf0382070c483800902e205dc0e38dc30c5e40f44f382511b7d01863b78d0880571dbc6424015801206fc0e18171005601842e380150b72019c27f805b037a06fc0e081731252250c0768954805701c40338009037e070c0b88cad008a1e1c033802b041d01c60338d40805701840338db500c2171c00a85b900ce13fc06d8009037e070c0b8807100b6368c26b8da3001206fc0e18171195a02ec3b788170a5a00ac18488b11b59036e06c8c5c80f7152420a4071809a01ea033c00900ce179403885d90d061a1408f4071801206fc0e1817100ce004c2f28391038202d42fd83950bda08cc0f2838b04c1019e2dc80150b8e018403384fb0fa5019e0338685001200541c8838b070601c416385e103160c7417a407180e2019e34280090382070c05a8061002a0e441c585c1072a0e0c2a48aab020a12ec16384d905c60b34033818b046a0ecc3a68c3b0cae1c8a033c5ed1199018603380610a92036a030c0670cfe002400a85c70b72172c41785f10b921d6c36b80610e81036e004838b0b82172434f85e10e9902ee55c8da280cf019c03ac5f1211901c61c58383064d019e1c5838304b600242f285e10b720e441c585c10706153c163832680c30bec22284f880470014594400980e217042e584310046035403385d707220e0c03085f7002a17ec17182ab0b8e17b438281bd037e1f942e981dd00e2002457e838b0b820ef406d87490951018601181bd037e03540ad813100c1019e011807100122bf420b81bd037e03540ad8131081602ec07083bd165e019c0dd83d907a601d205dc0710b961704218406780e2002420b85c70b96038420481bb07a62bca011c0bb00ce01c4004839d082e172c2e0843101c2419c0118cf518f2224c25286351a9e35146a485db0cee22ba011c0090b82172c038843115fa02ec0bb8067082e06ec1ec839d0efa1f1c81b875920ce0ef4002805b020618d40118d0d198a17b40c483d3023610cc00d809080470f640bb800900b6046408d81890046100a08dc3d900b6070c0de81c101ea2794266801d07aa0b1452085ed0941008e24f817700e2008c67187070bda102c1e9410380e2105c033800915fa172c2e08431073a038405d817720ce127c3be87c7077a001402d8c7318de224c2528189028a323464280dd0cee03d426684988177019c030c07100122bf42e585c1086203841de8b2f00c22bcc03ac00500120e740388417002a171c2dc8d051902356c03a9067093e12946d18677093203ec27f407b808e327a033c04d00cd01d60048071082e016c08c86f71b61002600481c3037a02ec0cf4009801210cc538807a801317042e580710862002402d81bd073e2a8c6c6817703ba335469f8189088a25aa004cd9500f614b40158309038606f40df9037203a2bdc0048d3f02b600140818074801340dc80e8d9500f614b4015830900b633540c48009020709243d640099b2a016c0de81c1077a003c0048d011ab231f408c824d148501ee1c9807b1b1a016c04081dd1a7e06240818aaf0612046c2a4802a820701ec6c681dd037a0e2c1c189710a92046c18e896680f717042e58071020632a41cf81bd037e01ec015830902f6051c0ad8aae828f32a403d847b028e06fc0de8a97038229242e385c11a02130c06e8b5a828f05ec66a805b0312035469f408584d61dfc45f407b80e2102c0988d95073e172c1ca807b001e0ef43168249010a335406f87871ade205c2fa824304ce2ba432e408582620e7c58a808480f701c420581c3037a01ec0508cd480f73654098839f0f0e01ec69f854d03f6367a03dc39f00b604c43c3881700e2102c0c48d591b2a070c0de838b072a0974316824d04862c740458a0080e3016c038814713ee34fc03d8249079a335402484071952117c35585cd082234046ac8c7d1b1a10cc55c839f0ff20664875887304d636646c886711add101e03d838b072a013c13043cd828e05ea03dc14700e227dc69f805b00f606241c9ccd502f705dc6c3407b828e070c0df807b072632a20a2c05b20da1ef40a2414780b60e2c1ca8147009e05ec1e6818904c20e4a1e6c0710b9a01c44fb817b028e010c1ce839107160e541c18b7b000621bc1e68cf5094a12021e6c4cd0fa635020bdc411088a05ea1e5c24b17690e8e1038a66828f01c40a38d9713ee327c1ce839107160e541c18a5310de104c296854916fa27a464b439387460e4a0a2c189028a2b9c04143a3838606f40df83a3151e014450343a3838606f40df805700aa27ca1b7c39d0005047e1c58383063a018a038c07100b6070c0df838b0706070408f8d9f0c5e0dbc654807b15de092409886ab048a31f440b8d0102321e1c498839f063a07746c6439989ae1dba1c9c1c3037a06fc58d8a8300a628021b7c11f00e2016c0de838b07062bdc66a836f073e36340ee831d1a7e06244b3436f823e))) (q (q (ReplayFast.packedGroup 6 0x1d6c64344c18d3e13040cc44518b2a1042220c4510881130628c8487098210941e1469f890e43521eac55107a91a7622687968d2b102c05c4347849a38d2172c34705c91a3e23983c28abb3c947da84d71f5911661358b2688831104038435b88c6119422c8c22869f0d6c012434d869a15741a7468d8ace163403844df873e1a921a8c6c109be0d422fdc41b1bf2082c6f944d187f60674292803a857f134416d85f90bf50aee15d82bf00cd1a1e2a4840c8ce319f424e414982ea0c440a4466f981243aa2b1c067026208940f0434b8f420d2a26ac5b509a90c4e16483128ac3151c50740f3809603ca1b3c0a106ce028a12ac5e104a9157610482131dd10d4636083508ab7115421a45598ab215842ad855d15e115862ac8aed0ac630d22acc5590abe158457d44d58892339220dcdef1efe08347ba434d9bc20d346ed401d8d3a106a00cc0190f16288a00cc01d003229a21a8c35109a9137e16284de8ccf1c7c6884635867a21aa150c47905422a52278c21309e22222319c0d5001118a6009817a8c37034c34282d90bf60aaa27cc5b50b8613e230cc0ad0785179e15988b30416179c46146178f8a230a06dc01101b518362128070861b0c3437f84b307890eb62558a6520ba11a41d6460b8a460bbc5d982aa8c130e7c88c45fb828609921cac5430b6a16c452b42fd8a8616d42d881050b2a295a030c43b00c1050e0a1820505fa0e522e5c5d311b21134353443f89d20da625b807086cb2fdc4594355808a1f6203cc07714da01e21a1c5d30bae1aca19bc46908ee0282193c5d50ba61b8c35082aa862b10fc20840238bc212ec33b83bf00460f120a9c3cd080a0cdc0a9409b88da026a189c2b1143d03d63be87c701e90a563c88661052a23f2176c2ab055a0c241648b0885030c442d2427584ea220c1b2820484df036400441d98bd21762041c32106d2020c1378067062e076416d83cf0e9616c42d981c083b3020c1b4832104de019c19a8395062a195c26c8c9503b215f40f441d98642020c137839506d2019c19a8a8d0cae17d40ec908d05021052041c369064209bc03382bd05da1a0c45382a903ee0c4c098834301050bb61b4832104de019c15e82ed05520b6c3a585b10b660c9a176c3690cae19fc1aa874a810709dc32b85f5042a1d6c3418823114e210c3ae82a90e562a6c0fb852d21520bb4559803f1c823f047778f4b1e4e3a5c023839f01050c861678ade862700145cb409d8b260c4c2a7809d0ace1042189c59317510b9619082e50f9e0c4a2e3c7950b8321e426e45b98a4e1c0a2cfc39f0ef907762ca81dc8b3b177c856444386b207a40f382f702350ff627a844307a10eb60a383ad0a8a104a015c3fd001a23ac01580068b0f17c43a8457d8ba6104420a8b6b0ace196414087610e42153a2bbc0130bca207c0f282b1040e2874638849f1665159633e849b093214e427180708a5f152c2158425085212cc038815b0b3a1bc20adc16102b60cdc661409b813618da28bc6eb1785031614e80c487171d6c3c88ce50cde2daa162c7d711fd047e61d82c508ce047a04fc09f0716029a27dc253085913c63da860889971b141d544c387b637f2250c5d50a96128424e44bf89e2018a254cbf70d2912862ea854b092f070c24d40638baa018c24e416b82d6130a240c549093511f624c85390159117e08281c315550a4e1498d2887a70dac1e941b18d062f941548363153106be0d89105035d0c0e181822a888b0a4c06444098bc219dc51b440786d21d2a201c3c1077e00142ea849a87eb125424b85d5142500260048ae087d70fe485f43e988da10421ebc6e10e950b8e5ca82e287ab11f42bc861887a7167c0d643cf85b60a021e6ca1b22090ef62b6846f00e102f623280bc87370e5c7c682511c650e5e126824b1c990e56199835b00cd0e4e354811a83df004c2fd820104062acc561836103dd0e4605d841281c310ac070438b88da2b221c1c52706e311a4038436d8b2e19621aac59108290d3e76c820d1dc10d361058ddc864f16440e042fb8b2a165c33042f58932163424d42e1958a06ba166c173051b14fc2094149902e1f740a4428b851a0a2c410852e851b3f347ec84a71de10a2e77888211e0502f614680bc8107059404140158a4a005213dc1a5021d09762c98599020908861888370843f087c110806684b719ec423425787ea0f0a12ac677097607ea06dc5dd078610bc06d42358a3213da0fdc1fb0931088e2d7853f00e1083e10688a2801300241b641fb801229ca0f7c009106107760048a6e838f002456e41c380122a1a0e0c009150106fe00486bc837b0024544419f801215920ccc0091509065e0048ad88317002453f418180121f320bdc0090c3505de004857c82e700241f44171801218320a3c009097d05160048aa88263002412b412d80122832095c009032d047e004835482370024629411380123342081c009199503f6004834e81c300241a640258012009206dc009073502b600480ac817700241cb40b580120b82038c00904a9019e004812a80c700242e983d70b1e28f424c81810aed0186212841080b700241e88a85082900ae111858701fa18ca00ac2f902590026004852d002900260048131002b00540de81bf02250026015805b00c2005400481c3037a06fc81b901d01aa05c465681590fca) (ReplayFast.packedGroup 6 0x106a10cc2170432019a2c4c58908691cae33a87450d5d069e69b80b9089a159c28480a7034e153a394c1711c811c5606c817688fb00fc2ea87150dea11f424d4715807e175463046f588ba1484038425d84ba231a379c24d178d0ebe25183af10691bbe2918286839f2f9c0e746df84162c62358c1711c991a8641a88cf0e291a6e0058635807e001a25fc0050636208c4fb854d0c6a057a0abd07f02ae2382031c4a100e901662e9805900961bba02cc5d300c6234402c86a10dde22f43b8839d007e175461b888d10060ac447082c90555016602c86b1007e1082031c0590d6200fc03184210d41018e45e824b0ee20e7401f85d50ba6418c81b888d207e40741588a67040e0804133823f06120ab202cc6df141627fc39f869b0ee2174c02c88a110b101663b8839d007e128425f806310ba22ec26680588dbf174c36f469b8ba61a6c377ca0b0dbf23744ff46b19c1e176c70646a19cb6176c72b469b8e521dc20d4c2d90b8d04fe2ea85d3027e0b740d445c7807e17542e983ef8d420aaa1f1c51f0d190f4e239868c876b01ac1da43a98b02141c2e3422b85ee08aa1d1c2b1056604f47f243918d723e243aa85e50bbe178c7e0832f1fca0c8426186eb0e023f947e08ef5098e41ea1a0c5e321850c5e025826b10310c3e023902c859f3e342ef8fea843f175456841cb8dd61ac20d4c75b061e17241f186de828b00fc0a2416388560e4425540f5807e417437b84ab00e71174290844b00e101b625a84e3092900fe0b8803e80b30624024811901e900fe01f85e500b2035406c8f8900da01cc01f85e500b217847c78edd01b23e240368341082501ce02c803f0bca0e7c79f842b1c660114816406d8c5a00fc2f2805902e23e3202cc03f0bc205c402c804b01b201b477c8ff11fc60e7c25380731572418c3fc87bf02c501b606c80d501a201640258171007e1784316806d03523d6c7988fe51f660e7c3ae82c905b61bbc3e441a9874601b4316824d01b20164025808102e200fc2ee85d50ba606a450283ef1dca3bd40c4839f0dea377c13a8a8b03960ac410f82c905b61cac77e421f84061a6c154821f062e046c19c8eff0e622c820e5c059010200fc2ee806d02e206a477283a3049a09d454585d3059e08141018267040e072c07942cf82e20fbc02c8a05031200fc2f085dd059e0b6c15287011dfa1bac59841a9849a036406a8059009605c415981a915fe3d520d4c2b300da18b412680d901aa034402c804b010205c409d8fad1e561d740c481a920490e8e06c80d502e200fc2f085dd1fda3bdc7ab813b1fc101b6316824d00b205c401f85e10bba09ac45f8811101e403c81f8bf51fda43ac77b405980b201b2039c171072e1bca036c171007e17842ee85e51fda3bdc06a80d900e63d5c3bb8fe080b30f4c0b8803f0bc217942e980d501b201cc1cb825f0eea01642e7839f1fca3bd47d682b310a60a944c4405982e200fc2f28073072e03642f080591fc63f943bd8ef480b305c406a803f0bca01cc3ba839707a6178402c806d1df20e8c316901680db1fd4875806d1fe101660b880d5007e17940398775072e0f4c2f0901d074601641d48f5b0ef718b43bd43a382e20e5c2e98ef91dca38843168af52232099c81f83a30401016680e87a302e2035401f85e500e61dd41cb80d10bc2174c3bb8ff11d52393c7d9862d15ea0594429826700b20b5405488768eef0acc09d84a7126639321e9c171007e179410580d101aa03640398397039a1fd480e8775101205c42e7839f04860f4c7514775809a011c714476f873e20223acc44900e11cae26b883a82c710ac0b14179885627da01fc0d90e561dbc0b881790eb203541cf803f0f263d2a3b7c62d007e1d860b88fc48e8f18b47e2472b807e172e0b88fc083930c440e44363808641b20bec17d11a505e647a8178827718b409d4179807e172c7bd85e31f8e3f141b1874702f202e21e9c2670ba6113405383d30cc1172e01f85cb01aa3d2a2e5c1c5007e0204097836300e60e7c3a38e41008a172c39585db1f8a3f1c12986f28b9707140408073007e3904068824b1012172c7d1475d8ba6306a3acc03f0ea305c474b4363807e0d8a337c1711e9504ee25382b3009a0934875866f0ff21fd43e1901d01ce04ec122436381b23f020d4c2a512ca0d8c0d44747807e05c47774741a0da1eec50e472b807e05c47e147218a7201c237cc6af0d6a148c5d946a182860aba312c521033d041e1b181068b07141c1ef422b852207dc1154505855a110c57240318df2176c2f580310c4a11d420043e38d420f8a1eac50507a90256316809486a3160c1a84149809a05221c5c5f1071509d62fa827484430134110405b888e016a373c2db0dcd071e2f281c6832b118c0ca46d3873a1b4a2adc5810ab503ce31680f289a30034268466f894e19ba297c0d70a5d088e2a282228ddb17e4376470786422b520cbc5e5032d102625d840889031a0424046ff80162b0213dc0cf04f51bde0088a648dc7002c42046c98bbe212a333c3390ccd128606b84a0897f034c25f43bd8a420ef2362c5ef18b50b7e2fa82de8d8311dc01a8a3e8d7b034416c81108d1f0e7451c4337800a029c05083370d1e2e62359c51d00e11aae02580471c211aa623b80c6866f0cdc5ce46a78d1a06fa1b6c59506d91a9623586608d3f)) (q (ReplayFast.packedGroup 6 0x21427e8fe301b63fa41038309073e093418881cd1eaa1fcc33f80d5201e0abc16482db16c9021607c80db073e021406281091fd23f8c0ac839f1f1203a40eb8f550f3e0694825906b013e0a4411583030219075e103839f2056004472487df04a61fd480e817482b30e7c06281091f5a036c7f4808501f2081c00991051eaa0a7c13381a68213021407c84e709ea111c3068410818b021446d808501f2036c1cf8fe9018a0424008902a82130e7c7c48fe3040e0e7c72487df0fea4074129835f02ea0c247aa82d902b1031604280f90026001c0848ca0810b0e7c0b88ea303ae02140628fac810b0e7c7248fe3040e173c1288084835339247f182071f12094c04240c582e20e7c0eb8e491d463f8c07c81a9005618a46fe80c51f1202ac12984f6835306a40b8839f03ae39247518fe301b63fa407c83411f122dbc10d82171bfa031412880ab121a098452f837d066a24942fa836d12261cc43868fe507ae249a1a0c171073e3f8c2fa82d9098106a60b8839f03ae39247518fe301f217742f28f8904a606a41cf8f891fc22c0c7d641d781f2004421580db000e441401f86f70d82075c03c873e83af00442158a9d082506f60a2904a81f305c41ce80f91e4e036c1a081bd073a0e7c7e080d3040e3f147e58f4b06220d7c7bd800703ae1a1428a435f8002173c37941bd873a03e47938341073e3f0406981bd0c350d061ce839f1f8203e479384e509da036c7e58fc5040e3e8c1a081f1053e20047a5901d180e0c940b98e4086830e741cf8fc109ca099c1358e971a6e02e422683d301450a7e2b781f081f3036c1ce80f902e23f2c14f83411f4607261ce8433073e3f042e7844d00c63a5c7a5826b03910d0607c85f9053e0e741cf81711f82138c33e84eb087a0d0403887210b8a104a14fc0f9073a0e7c0b88fc1053e0afc7d1429f840e05c41ce8fc501b63f2c07c839f1f8213ac271829f1c821bc47a585f1073a00042e78251062202140ba8bc71d2e20547bd80b90caa342c29685a51f8d0a7e0b9841081f30e7407c81711f9103e606d839d01f205c47e540f981d205c432980e901f205c427e829f0b86433c2f486110d0a17621a0c03f092503e607480db02e213f407c8aa50b2e1d2c0fbc35f04c903e61ce81711f8a03a427e820701b613342d88595089a13fc74b85bb0a3a03e47d185f50cb607dc2608f7b0682087439e8fc70a763f0a07cc171171a0b2c40187cb01f206247a586878a96117a2d8c171073a1bc432c865f1e9617d41338fa3171a15be400901d13e90cf619e896c875b0eb448d4555856610b229dc7310dd6278227bc25f1219130600085cf18350fb61f689db137a180c4c043ed87da25f42ff897e87db181430089ba875b248c3448924867b25cc3448974846b06244b5890b0116258a0b5c30111a9036e0b880da80b70184241844711ba351c2aa805b0b1a153425585d3067a0fb41c040db846a036c340816b0a7615bc391416b81b61a0411a83ad15a2152406dc3ad073a0e7c7f18fc11fca036c00880131c923bd47c4825310521fd480e84f702d6153410fc77b1ea905ae1cf839d1f82036c0098f891fc600447248253075a3f9477a88290fea407427b823515a2087c20981c30cf6062c0a984fc81b70e7c1ce8fc101b63e242f284c10b6216ec59140db873e3f8c06d87f5203a05ac7248253098213de11a80010b9e16c42dd853f09ee19ec44244c1875a08d4260868315a1130631a839f073a3f041d684c10ceb0f1c09583c4870b408c77a428d87ee01c20b5c39f073a3f04255842b051a02b41e083c30a3205aa06dc39f073a3f047f18385095610ac2ca828d015a0f0c06d803f08423f844448dfc870b0e7c1d68fe50cea3f8a11ac3ad073a0e7c2e784cd0e9e165c3ad877f1fc63f0411a8fe51fce13dc6b584fd033a16ec28e8f8902a617747f086eb0d8626f446488c50f7240fc34383c1082e10ac1c28e488d0f0e741cf8fc1002219d672488291de9054e1cf839d1f8206747c4800120ba0f141df8e49001a105c1298ef51bfa20a43fc87a72046222c7aa8ea30a9a054a1b8c005007e0f120a0c60d096e1a1c1b883c2826b050409a898b175e2512228c0010b9e093451643ad875a00fc0bb83ad0bc2172a1d6c4510b2e19d41cf85d90db21dfc2e583ad02e2392427d84f68b970e741cf85ca8eff15240e185491555114638a84508ef705fc12f816512891026204818b0045114633a839d073e173c0b8877b1fc63f0472486d709f617d42f88fad09ee1634228872d0e4602e420b83090e5e3a8c128908920fd1dee1ce839f02e23f043b3c5e1075b00441d644fb873a0e7c7e085e11fc6173c28d851d0a320efc3568343033a105c39782b109f63e221c0c367019a2e641c08b868c1b10a430641c98312072202ac31113ea42ac515405180aa0144029898e80ab253c02a89448e7f1654206412382460efa1fecd470ace120a19ec44707fa109419e83d0880b135c15984a7196e271a19ec4e700e1056606881a5080a0564153833d04c517ee402878d02ad06f62a581bc883717ec20d873f04263e9a11bd087223208dc3b34333855e0ccc15547778c5a18bc80245918b221352390c5430e411dc667284070e9619741c08b6a8ebb11c42184755894a252a3a2c4ad112d1c76025871c8a1f012c287473f8412) (q (ReplayFast.packedGroup 6 0x10ac1cf801d081610a430681051c9204ac0a7810f1e563bd40ad8f5502fe05944aa894301da03c4494894905f241ac093416b873e084c8358dfc821f192c0b58529021d05ae1cf80e902a63f847248ef502b63d540bf8165129a25642ff895b0a56043a0a9c39f1c92140c1ce85fd07f23bd40ad8f5502fe05944aa8957129a15e426e887d0ff60f841ee801708c2118c4ac82891211053e0b8839f003a102c214860d020a3f8c1b5869505ce192c328814f1fc217741fc861f0a461bec37e874b02a63f920a7c69505ce03a40b886510c9600742058429020a0dac095814f0e961ae40b5818b0bc20f5a0c5c39f1fd236946d08fe31fca1cf439889d913ae27742ec8665076e0f544e8416b8d720e7c7f48da51b423f8c36586731fca1cf439889d913ae27844ee86650bfe0f544df83bd13a1053e85483bb000d04ae0b8842b003a102c214860d020a04ac052836b153102960b8801d01aa0e7c77a85251c923d540bf8165125225544a180ed014904ae01f8005073e041428183eb078a3f841fd83830a5237f477a814f025e04aa0a7c39d073e1e7c08c8939127624dc49e85790aa214dc44087d50fae12bc37584da82570e7c7248f5502fe05944948119014b034479540959ca205947af4061924224542ff8922803f25544af86bb12b500760b8801d073a018400f8113082e00042e7812b014a198c2388643012a1a34456826701721e3474b88bf026b298c7d140a5814a1d3c09a85e90cb2119c0a7413582560e7400e839f1f8202943a781131f8604d41f6814f087a43f45d987ff09b1053e00e839d02561a341cf845f1f8104d623783fe82570074089839d0a361474095866301b504ae089801d003e0e742e1851b0a3a0e7c7e084e51e4e138c7e4812b014a1d3c030841700020254133866108162b5a095c39d0b9e17a42fa8fc31f460fb41658b6b0542202c588827d12f2266c4c681951219036e1f686271f85029600e80a502e20e741cf8fc101b63f2c2cb8aa5003e044c20b800102561d2c2f884e309e605cc7938e4104063e8c0e486f11e9605d440b87a720463bba095c39d073e07dc7e040a580c2007c00e80db073a0e7c4cf826d13c602944ef8471101605c42f48fcb1f821cc47e3867711f5029606d801f133e09b44f18061003a0e741cf81711f963f043988fc70cee0294777830712be070c4e9849b01ba00fc0698941050a1ab2052c0db003e267c13689e300c200741ce81711f961cd4398839f1f82044c4c2840b0256121c4e789c113a6115c301850d07ba21d42574061803a0e743b040238e6225d200fc1710492007408980db073a0e7c7e28fc1003e1244243840b0b1a09341288f7b1c82003c21381e50aca174c2ef8770803f00741ce839f1f823f141248113049a09447bd8e41001e07942ea803f092d0076212818b085604d400f856d0a3201c42cc8597076e0ee40ee81990226036c0b8801d004614bc27584ed0e7a0c340308c9903ca436c4058151014a0fb47528f2d046a3d5a00ec171003e0edc1dc81990ada04d428c80710b32165c20b811301b60564177814f156613f400e8061019e056a0acc39f1fc208ac1f6880b03c9053e2cb86d109a904d600f83b707720774575842b003e15b428c80710b2e0edc1dc819901b60e7c09a8fe91fc63924128814f04be265c4cf870b0e2e26744c583390e91053e0898c9903ca079c130838f0536188c31385eb0d46235209ac5990b2e15b41dc83b70226036c011852f09d61cf40308c9903ca079c130816b0536189a030c25f0736265c4b0899d133e04d43858f5e803f075c0ce84170226036c2158429043e018414884150a961c841f1851d029e0f140bf85e102b2007a0a7c21f03ae1054390851d06e216342b283e3091e152c2158429052201840ce84170226036c1dd817f003e09b44138158803f0e6c4c88979132626344cd892d128a11541788605003e03740a7429185221c840df421f8856075c1b8819d082e044c06d839f0b9e0a7c2ee88ef1dea3fa47f18f891c92094c10f851d06560e8c2eb84fb085a1cc47f2421f873e3e247f1842b1c92094c77a84290c1a1a342cc815b043d0a7e214842b033a105c14f86a684570e7c115429f82260e7c28e817104573f8c14f8f8883af06741cf81d704560abe0b88f8884571654306851d045610ac20b8113052205c414fc39f0b9e39247f0825307da198c40583f3131a18144cd42918a3a044c2f4832a84570e7c0b88fe282b3173c124880b07da3fbc7f58ef71fda3e2c398855482270214089815903af102c22f415981f20214089859502b208ac0eb851b045f1c84209422b8a320da20ebc0f9045a05640898595010a018406d83710782100c1df8a250aca00442a585390bc217745648d3302fe16f412f839b133a264c486899b0d1201447274159887a044e06d80f9010a044c2e185b302b217742e984e30ee210420acc08501f2044c28d8519082a123c0ce8675001a17640ac85f5045d056607c8085082a123c05f411381f21044212868d0829040e31c899880c3018427484e10c1a10ec1e4843f0e42100a030c4e909c2183403087210819027e04f8e5304963e5a04fc251068d02160b8808501f21b3c27c809f0206044c20a410d852e20da04fc39f1fc6081c7c4809f06bd04263fc80c58f4e0e1204fc39f1f12) (ReplayFast.packedGroup 6 0x4ac378808101d20972040c02b00ba05c400e891d120e142c48c858102561bc41ce839f1e4e1374069811110fe001c151911312220bac484857500de2eb2030c01d00d205c409580610eca0a1a030c01d025601842a1810480c301a404b805d073a05c474b8df7003a00ac09586f1175203f403081731c82024c055850712290186030802b02561bc45d48069012e01741ce81711d2e37dc2958081014a006c4db808912d1029649580891269025e239863680c300ac09586f1175201741ce81711d2e01a40308637003a00ac095805d073a05c474b86f117520184052850300d237dc7a580fd010202cc04b8969003624ac2928286812f0e741cf81910112062426e89b7139a21f43fd83dd0bfa17fc66b89ca810305c41ce805d0056140c00e8e9701fa04ac3788f4b073e0202049c01d005601741ce81711d2e03f40348df702561bc47a5839f1c8202ac040c9151232242c2c0818909ba21f43ed855a80c301a402e839d02e237dc00e802b02561bc47a5839f08a611c4239842701fa390405589151232242c030850707ba16040c485c1109d01a6034846f003a04ac04087210209020600e812b00d214841434069802e0074015812b0de20e740808097014a140c03489c9137211541ef884f10be10dc2c48081175225ba034c01d005604ac08083d100ba0294034864d0c92105414385bb00f60e747e584b50a46122c7e386dd1f8a1cf47e4873113c61aec4f04069803a00ac1e8839d00ba040404b812b00f63f2c3788f4b012601a204bc12b0056150c20a4093873a099c1cf80b904ee14b43908fa30a0627d411088110e9e403c87e81f51f920b2c1a84069803a00ac09586f1002e01741ce83d11e9602f404b80a9020201ec7e582670002173c74b8445076a05cc0348fc5082a140c2968149139625ac049899112a21ebc31d81330d3105261ce81530b020e7c4dd896908ae16240c48710812f025c5d440bd873a05b41ad814f0b0210d443088650fa216840a489bb017a02045d4815882db0e7448a891902a711540a9855a82b30e741ad814f0b02022421a896902a721843e8858282030e7402e801d00560f44095807b1f961bc47a58d891b0a005c22985b508e211cc2d78e411f8a053c08085a3086a21942d081530a0e26ec48a80bd010202245d4896882a7275448e8153017904061ce810113720f7c427885f086e054e0408ba901f904061ce8581020210d439a816d10c21f440a489bf03aa25320a7c39d073e27244db89cb1232141c1ef884f10ae21e42d080bd01022ea44b58191031213720a4c4550b0504ae02e85ca821f12cc390405d82e2017207ec91d139202244b740f181fa0f42064cef91dfe1cc477d40c5867e1d2204cc33b04c10176015801d00ba109404c80a58e42105204cc4b3050d0176215839f1fc63924128805c80bf05940a4405d81320e7c7f18425085600ac20b85cf014a03142f0805d0f461e9c3fa88ab0c8a1cbc02f81470a8a151c7f483111ea9017e33c839f0d6a08c415881d11f1101761cf842b018a3bd420b802b084a3f8c04c80a50612392400e800100be408c0b78f550a8e03543068ab70a060ac4160805c818b0264296842b073e3f8c00e84170b9e3f94062854d0a8e3fa42de860d0e62275c4ce864504be22a42f28cf70caa278438c86bb00ea3f9a062c39f1fca105c015842b084a3f8c04c80a506123924214801d0002173c7aa83111fd2151430680c90c8a031445540c9873e3d5472480010192127c2918ef502fe0594811895b0f4a1a2c3dd80e681930e7c7aa80c917ca06c41b880d107f603c479540c9873e3f8c39c85031c920ac402e8cf7057a098c77a816512a61a244ad405d873e39246d28da11fc600042e78f8904be07444c889950ff21fd42c087a70f7201743218465020102961cf8e490002173c1228817101e1e9c452805f0c8a1cbc0528fe50e623fa43cb83851ea902961cf8e490bc219e477a81651eaa151c0a386b504620ac42288f88813300ac20a40919d5a3a9c70a8e811d520594398895c80833b240c48ece807712ec33b8494805711241ce817100560074205839f020a3f02015c1710816119c00e8417073e10ac30681051fc63924087802b1fc202640488f89014a37f400683fb008200ec003852506e101063068171073e0074233840b0856041420b8fe31c9200ac7f0810f013202447c480a51bfa0fec00682530b9e3a8c0648fad041606a411589790a560ed402040c984ea06ba048c1050a0617940098cf701220fec0ce81590a4a089401d80c909a102461cf80911fc502660b8801d08ce102c215860d020a0e7c0158fe1021e39247f18503082e02646fe80a51f1233dc048c0b9073e37f472484331d46031c0558091123e247449389230afe0d5c35d909b058a136a052c39f04a621cc3fc87a71116113475140998c1a00341fd8007003a102c3068105014900ae00e840b02e210ac306810507f204ac475852301720e7c0158fad0b9e3a8c2f48adb045206a201dc099007504ae00e840b02e210ac082839f1c923f8c21984171bfa04ac0c3809101723a8a048c001015602441a587a8825718341fc801d081605c42158429020a02940a9815b01e10296214842b014a0dc2078c39f1bfa3bd408c80e91c923d540bf816512aa250c49480f1024e0be44a4410f82e2))))) (q (q (q (ReplayFast.packedGroup 6 0x205432a83111f8a10f400080d3011614b439085a509ca292c7e3400180d2005400084b709761cf404b854b021e0154096846b08da01e40bf825f073601444c78945121a014c7264079802201e202ac0150002025c0878315012e000402a8013091a001a02ac097090e0004087854b0a8614b425d84b700d216bc229873d003600541cf817f04be0e6c4c3898f128a26444ca899d1752157c0db876b0192258404880950112243423c847700a226347ac80550751025e00084b70966005404b400180d200541ce8fcb0d0a000418483111e960364132854b02c2057c24e840f021615c428c844080030e747e280691f96006c00085cf048e205c40a87dd0caa022c296854b0b4a3d2c7e384b51dde1c8482985af1c81025e206843d0eb1024e19c818c811f178425d8329015a0efa028c01500a2023c31d863f1385023e00a89c50c7a2772043c4b7010e023c08783e900f1023e25984b7037e0412043c54b0942041430c8a0e81030f041e3846908f9014600a899d0206263a020c0f52095007e02889171212015c486401b803e006c1cf839d02e200547e08c071e9601a47e58d371d2e099c6aa868501b209ac1888fa30bea1b1430d82010eae081415f8ad31e4e03e47e48189020a25bc4b38973079e1aec4bb40238a42146c143401b873a05c400a8d371d2e099c0208081003609ac7d1401b873a0e7c0b88fc1020a150c00a8c071a6e35546fb8f4b1d2e17d408a8f270312008c11a890b087a1bd439089690a4a006c495402382e2005469b83770cba196c21e8625033e032c291829d00450206020839d073e05c41438fc0808300541ce81711a6e3a5c133811304d604d200fc01502e2007c69b8041105602042f083bf20ba048c2088413010e0ca428d8720810f163c354839f1d4637f47c48ef51c9202ac047838d00e224242a08086811f246c1cf8ef50b76149c29483a3120e244406e8abf121102060b8801f0082099c0408085802a01840428011180e05fc02e806910561cf41cd825f132626744a280c901ba24b428f8286810b01841e083c70ba6175401f849b0932150c28d80ad00e211d432e4081873e3f941cf8015008234dc751826b1f5a0e7c7f1801510563e246fe8d370822104c2c7843d0102004482e85b7078217542ee856b07b202b47f0838309e21bac3768fe681030e7c7f18f89049a37f47518e4904be031c055890c8083005469b839f0082178425d8ea304d63eb42fa8d8e8083005469b839f00821a0c03480bf1d463f8c7f28ef5073e3f846fe868304d63eb42fa80290bb23f9c01f83910dd642ec30582b3049a084c4cd89b1016a2602020c0151a6e099c1cf804101023f9475484b30d0a09ac05f822f010a3eca020c0151a6e0e7c77a80c91cd6301c25b826b1aaa1cf477289750bea186c0204081802a34dc133839f0102023c3988fe31d4e12cc342826b017e08bc0428fb0811f005469b8267073e3fa475684b30d0a09ac05f822f1f6e021613a88830b6a0afc3a54081802a34dc1cf80811d4637f422e826b010a3eb2043c1651ea902161cf84c50e7a146429286bd127e04647954081802a12cc02e407b800a00fc1e14069802a173200fc08102e2007c00a8068803f007c01bc00d002a18d41e1401f80f6005469b839f1d4602c41fd83f7010e00fc2f083b31fc63f94045859100e215a42a0853f1fd21cc44c18085006a00dc2ab82e1003d022e00a8412810f0fdc006807b002a099c1e384130c4a02ec330407b802a34dc1cf807a810300540068171073e02042e983c3078e14841fb822f1a6e01ee2fa807a810305c41338207040200541cf8d3700d201ee7d6826b1d4501a602f805c80c314e4209405f89661c9a02ec411082610f4390402b8496017a00fc3ad010e0cf200ec5d7002e1c141c383011a1d005e2eb8343018a1ab200ac01d005604ac00a8105050e005c05184730e42148c00e802b025604142a18287077a005c1e8805d002a028c06c801f0046001c013c29d08e6019401380cc803f00ac095801d0de200540828543002e028c02e839d050e0ef41e88f4b01b21a142e2807b08e21c845678eef014e001c1ae8065035a144c720817f05ba05947e4874b003d008e1ce80da802f01741ce8751002e0074015812b0de235540828543050e0ef406c8685073e008c4e4896b136e16140da8353010e141c48c8473076a1c844c88acf0a4609fc49a89cd01da1db417984dd10fe122418f832d03062542011c017003a00ac09586f11aaa04142a18287077a036434285c500f601741ce8061011e11cc39084b507a23f2c7e38fc50e7a008a00bc01d005604ac3788d55020a150c14383bd01b21a1400a805d073a0e7c4d289a712c626842c2850708aa01a4044890f08e61c845678523125e26ac07682f309ba21fc43e91130ff604841ee80170bfe0ddc4d44069873a1d42030c08f0116242a00ac12b00d200542398b9900ca206a00ac06100d201741ce81711bee00ac00e812b00f63f2c3788f4b0102005408282870a5a1d940498311136a006c498409384ce000418489f5102e1f74303814a802b007409580690d0a036414382ff002a0aaa040c05d025605c400e802b0de20e747a5807b1f96024c040868501b2041456785430e4205cc2388fc50cce1e2449089250c762432049c3111225020601580610142) (ReplayFast.packedGroup 6 0x2ec1e1401f821201cc4d988e300f204bc00f4079809a01e400184b11f8a0934092401f936617f423d90a911c6007c479844d089e240a092ce97032a3f1203ccea91fe218b409a407380e60424092839b045617a405c852d032208bc03e81bb046a082c0e687f9207e21b407c905b093e01e411b4235845a3faa117c1250322113411782350416073481f80f9037641ac11bc62d1c0106ee09281bb1c8108d66ff906b1f8508be227876f1ded08b6316801a845704942f481331fd6065475241bb9f86092c0994125825e1dd2039c109024a01cc0dd85e91f86058c7e241ab8c5a06aa0ddc5e9009a01f42108d37082e06fc0c881bb049a0f6c7f541bf9c0237fc0b1c62d049a082c0df81cc824b04dc0928e97030e17a41058fc2824b042403e812502c618b47538e010412061a0e0c62d0351058e2eb813501963752039c01100e504de2e984230022058a092c07d084101ce2e9842320ba12ac09b8072821304242f981c08183049406041c18e2a04247f185e903823f82114c4211bf9070602681c08077102401d4221835a07ca0fbc62d1fd50746026801a821304240fa817103ee3a8c05c8d370ace11344d990a9009a175401f85dd1fc618b412681d1084206446fe41d19c9210c42e1866d0f2207443078207033907de85485dd1fc63f04316824d160d065631680de821305c40fb81f5021200fc8544109832a3a8c69b84170212392427784211f823f8c6fe824d0e650426026883f049604220cac195043f18b47f141f782e23f840fac1ed007e05da0f8c5f31ead077616882aa83af17d42f98f4483ab032440b4115849604520e8c703155a0c0415541cb81a202c2038c0d10d060b64038884281bb1b1c06e41c98f5a2f3c2d241c38bc21b820e0c24d026506fe82f8100836f04043c687ac836b1e3408041b1a09e040a0d7d03501f106b6064880281a70c2406941ab81f240fc61041a9849a0452000c001046d067e0008364833b0004334419980020c3a0cac0010dbd06460008c1c831b00043bc418b800218720c4c00106c5061e000831683070004814417f8002072a0b7c0010e8105b6000883a82d700041aa415f80021d0a0acc0010a2d054e000901e829f000455e414b80021fba07bc00101ed05260008c368287000447840df8002037a09dc0010f9104d6000879282670004404412d80024092095c001148d00b6000802c8243000451a411f8002310a08ac00110b5044e000877c82230004831410b800240da081c00120d9040600084d281fb000482040f98002446207ac001203103b600085d081bb000444a40038002000a06dc0010f0100be000802e81a70ac486440c589b2031413240cd80022c92065c00109a6417c10481cf016d03260008786818b0ccc18e837f058d02f66f284211c51026e105809a816f082404d40b58b8e42a2059c11f045902c633f82db07dd02be000878281570aec55b40a5800200b4398841711be1a5a04dc0010b550266000841d2235025e0008209112a4464807903f03e60c4c52840958bbe02ba048c21d058209bc5538215001e1e245a9408f8436322c1a781fc81170004254408989b2110c10a4085a03a20140ab407b896a015203cc00d0a8a14fc03c8371000d01e61fd828c80e3050c1554069882628a42b9405f8d0210c425d84b303822b42028c24b160500de2c686b2804319f424d81c30ce1007e7e38eef1ef63d2c7e2813b1f81006e000902c802b000425184a88003017c00f828f000205c41cf80371c920e747e0801b002a3f8c86d825f01320c9411685e5156620441ec82070f3a403c0f88fad194a37f40388020803f00040b8839f006e3924034801f113200040b8839f00be00547f180510c9e104200fc015003d01a600a805f006e341c208405f800205c41cf80371c92006c02f898704a23f8a02fc001073a0e7c0b88fc1002a017c058801b006e01a4487801500020e741cf81711f8200dc02f8e49016237f4038c0ab1a6e3a8a034ca5508ee08b412f405f800205c41cf8fe3000205c41cf80371c920e747e0801b002a017c4d480691f12094c12f898680d32c3c116405f82e200041cf8fe1002a006c4d18037073a3f0431e8639130e26b452f825f12f62acc415860105de26aa01bc5af00020e741cf81711f82004400a803713ee3fa404585470a8201c47f180691fca1cf402f873100f2148429183c3137e27842ee84ab1fc2193c2ff89dc80f305c4000839f073a3f0401b808b0a8e3f8c00a89f71fd2150403880691fca1cc402f873d00220f04255905d07d60e0c28d86570ba617547f089e10dba1bac7f340698bc212f482e405f82e200041cf8fe31fd2006c7f2873d0e6226b201bc015006e104a029c335214d00de000839d073e05c47e08011095600dc31a80ba806f00041ce839f02e23f0425580e11f12005469b8011003601ec1e185dd1fc201e40b58037013628fc4bd400182e200546038001002a1042000c01500a610f4000806101121c8402f84e5050d017e00a8053087a000403080890e42017c281854300d2023c39e882b1a6e02140d586570c9e026c03c817f04be0e6c2ac896100a2267c4cc890d0b1602da044c3f5015a100a02ac67d05ea1592029c43300d2006c00a839d1f963d2c4fa88110f56014c7938bdf1a6e3a5a029c069073a3f2c00d8f4b13ea)) (q (ReplayFast.packedGroup 6 0x88c2098415089205ca0a0c50f048d030625b854904b603040a041cd809a07320ffc24d0356090410381fe85c3128416642778c5a09da168c5e1059b17d42ec40459d06011470b42cb8c2e039a163ca3b0c2e288209cc62b04260f6c076810101f2445482f87b102710b1625186d28577127c36942a18bea1b5a14fc04311210a7602c81a4835f06bc6584155807e055213bc24d0c8901a637c871f00d105562fa90a8820f01341164027804e09dc2fa8ca101721134053815518aa041a14dcab9102d04563178114852b18bc0cc429185662872013c027000d0a367248047045a3f8a08ac047022909161228622804f17d40134201842606aa013c44d04ee34dc051802704010a262a785b508962e7213fc27f0a11095e21782568457128c04c415b91d608aa02cc05902b509ee5558caf020906962a5849b093a146427f85950729056e2a581a502b6301a02cc54b00b2301a0f8c2bb143d06de31681b683ab011c45c41b7808e06da0e1c44b0ac105d60ea817480f7052c128881702e9007600e807b0c5a3de203dc07b0039055e022810280f7007c3c7401d9eee007c7c9807b1f12007403a803f0c1203b407e87b310da19540ab81c31ef627a476e41c38be219fc0e18f8f1f1a1cc4242871b0e321334184874f21921b7415886e90d25055e03a8101100a03d480e803f0cfe14b405c81571d0d00767bb807b1f1200747bd87fd1db9052625283e513d1007676e8f8b003e3e4c7c480ed10da3e440f88f8f0cf217842ec81371c66052474380b91a6e14b4214882d090a127c2668887003a005c2d9852b04f6153a0f8c6090f661bac25386910e623e3209ac4f305ba07c203dcf77003e3e4c3438f3f062201ec7bd80d91f163b74076911501fa1ef409a8e87017234dc296841720a632c471984211be101ee3438f3f01da052c09a8e3309de3a1a010c5af004201ec390428589ca0e0213fcb990831021e297827e810310ac0088087010212aa13fc441081d09f6252889684eb03d4080901d20be201c3d6426d8612098e60f8100818710c4061836684bf09242bb425d844a41c212dc04118b9091e317801a848b16e4310423f8c5e02ba11ec31102bd08ee1888152831b079c57181e8830f037c45b8186823304640c64239940603b211ac00f00110506259814083771d6c0dd40878022021a00bc5d3002d08be1598630845700fc19b41f78cfe1412091c425024507c601f8326816317e4058406188520182036c67d00d9072e2fc81ca837b071400f41bb8be20a520d6cbc7049a092c35840d781ae14f425c419d8cba101c32c40518d0601420cac4211bbd064650b81118f360442079c20b000208ec11e8bee81e3082c0ce40ad835a2e32039c75b0be21a942c3406f8eb619ec12d805f8e4a15a43a6405b8bd61f82028cab5055901063408549000a00fc2e6841500be10a424a80ad0789007e38a801f00a2010405d8f40803f016c34e8715003e014402d88d71ea9016e38a801f00a2016c05d8e8280b702ec025826b021640740798f6280b3441403783cc80a302ec02d8051037a0654337805100b203c4027819500fa01cc05e844d1eb20de41268f5b03ee2e140dd4059832a19bc02c81711d010166341804b04d6047c08980c90962403c40b8bf500b2176407581f080a302ec028805b832a05c479f405180a21a7402d41618c5a040202dc05102c2016c0ca8775045a3d620b0c0510d3a01440ca81611c4e38a4223844f1c350586028819502c20644115883f0ff2445469b88d7082e21ec7a5422b9eae204c7a741f79a6e235c20b87331e9506ee46b8f568323235c767416183223d2c0c886131d9d02ee06a81f680a301443cb854d02c2033c0fb4051817606540b88e291d021a0c02880bf1ead02ee0dd80bb0f2e15340b0c0d50d060c6c0b0859b0e590586881831b111e058205dc1bb032a19bc0ca807d02e23a043ba8f190b3e2c1405d41f7897e001a0ddc195037607da05dce291d021dd405d8f5c83ef03a43b48007097e19ba0ddc19500fa001c25f81bb094a20cc08f8003039b011c70941bb82e23b3a0dbc251036d065623d8040825f05c47914041825e065400f81bb02e203c42e180411ef506ee0b881ba837f3b6c0ae8f828377007c7198045045a3e320cac01f055e007c0b88646832317b446e412f803e169c097801f03220aba042c0f5010a04020c8c6830092007c55c8803102e06540dd8171032106ee01f80d1215204dc7bd8f210bee23a47c24195902e200c0b8807d0d0606465278156827f04fc2e4412f82e2007c5278e87024b0e6c06f41099006205c0ab40f181e2104420a854502e503c622582cd0881034e69b844d071503362a4803a80bf10942b6854900bd03062cb8ad080d701ac1b3407391ba17b403984471a8e07ac060844f0699030620b85b300fa001c03280a306ce099c27383d107b2218c1d382c920722112039c4470b660fc4060405984d603cc5fa805880b7120c2a283fd088e351c02d80f0803f05c4069801f00e60424854803f084206fc02680cd03222ae4158824d10062f6c7f582c914ed034e03990a9003e04241cd80d3007e08ba069c01f00e60424854803f009a2ae440b88030ff21a0c0698ea704723a92069c18702ae082c0fb40bb84960524135812d102e034c11f4079802210ac25584130bba) (q (ReplayFast.packedGroup 6 0x3f92091c171024505ae085801a82af061c7514123805e3fa401780df1dea00bc7f28e4902463f8a082c1051fc9037e06f800f005e1ddc0708fcf1fa63f34003803f01aa061c7a68e99062205462bd815e81bf00bc06f8e55008e084206fc0df005e042c12340df805e18bc0a88fcf1c863f34128802d01be105c69b8e9882a3004c895410b809a011c71540eb8216044c80e900f01d5053e18888488297061c2ea8084823b0ae46594105895a14442618fe08207040c08982630f761e7412f40e381c603de0a780c9201e205c075c1a103e5038e72a80cf1c5502fe44e810d156500be343802e80e30af4535402f84fe00bc00985e5008200bc00985e501120ac434280d903f6127c137827f02e201c47ad8efb0182393a038c02f0026179404482b10d0a03640fd849f02e201c47af80ef1eb101c6342802f0bca004c06c81fb01120ac424f80e300e23c4431680bf00ea03aa038c6850bca004c06c81fb01120ac424f827f018209040388e59033e01d473040e38d0a00bc2f2801301b207ec24f8089056203bc07b862f017e01d407140f78d0a179400980d903f6127c04482b104fe030412081d081d73c2c0cf8f1481c73c240cf8f0e818305440ab402f805e002c40d402f8e2a00ba03fc5df01d500be0b8802f1ebe05c413f8254805f05c413f877500fe09fc0b8802f1ca23fe4160814b042a205c18481251fe900be06c868502e207ac0c2802f01823bea017c3110c5e05c413f8775038a0324081815304c6200c3dd826904d60924119816502d6093c017852d0a66041455584cd093e03dc07180e70346047415a87ea846709fc06c81711c9e2b845b38aa6830b036434281711c06030657085e3058208541ac831d07120e1c19a818503b208ca03fc0c104fe05c41238e511dfe12b403f8ff4818305c406042838eea006a13fc00f10350446026811084733a5c75282391ba90976033813104b9062e335808a81df1cc4077818a84f70f1c1e283fb0c1909563ba82468183091c7e540418082095434080410182120213bc04b039909d602680471c4d07fe22681ff1a6d092e2f181c5008e2d54001862d109a0b3c77c8a271fe1048e2568122847f00140bb423b831612b42df41ff84fe11cc20c41518f76410a01cc1e51932054401c41f18cfa42820eac443055906767fc88251d5905d63708fde82d3385404c8ea682ab10846ff405f8ebe017a0a6c67b0be21a7a039c58700e6202a02fc05f0e59011614f80448287207401641398e6209da097c4211c9902960f381e50562092405240cf809a05d202cc0cf00b1049631681d481d3009c01440498bd2067200ac5a700920abc014801502e23dda00ac029002a05c406e4015803e03a40b88f8f1f263dec025826b0c5e01f42518085020203f40a9867f100a413c3e083091f22238416482a7056200545bc86bf0e2611fa091c62b013103a60b88029003a01e47c9862f0249037600e80b58bd20a0a02ec0bf0039015633e85f10bb202d402a85c3084a017205ac4b3076e017201dc6770bc212ec01d85d90246018439080170a4e00dc0b44049809205c4014801d00e31a1405f404980521c5406c868500961e3c08085fb06de3dd2014c0290b4e012401482af005201c409785f50c3501c6038804901b901c60388029009605c407485f5029a3cfc38a8f930c5e0c4411d814304ce14b409c4071809200a415f82ae809307fc01485a7005201240b88f90809300a40b88049005205c42fa8071110e02ec79f80b51e4503760b880291f11012611f8f92805300a40a68029009205540b88e811d5a3a9c317804d01b9055638a8028829b1a14170413982e2041417d827a81bb1a1409c4049805217d430d81710092012c34280dd1e5d04e606c81a8809300a434282e10091037606c81c0809300a438a868501b205c40248f5f009618bc0d48f588093012434280d902e207047fa8311028614b422f4029805205c4751804b02e200a406e82471fd1037602581710d0605541754029805205c42fa80dd00fa092c75681391cee0b6416f814d040607c41038ea9096205c4264413982e201f409c8ea9094612c43e28003008e38542108dd5052239aa09cc1710c5e17d403e867905063a9c75281a9008e385421081391ba9092e01480dd104a012c0b8807d048e3fd41798ff88053037405d868302e200a4740804d00fa070475340298bea01c40b8802900961a0c03e81c11e5d00a60b8804b0d0601f408f81c110de092c0b8802900961a0c03e81c11fe5092e47c8b9084231ddc00d413b8cf20b4205ac13b059202d206ec2e702e23a5c06e81ff80ea00fc05840dd9d46037475681ff00f20a5470a41ff8c5e3aac752860901fa40fc827824b09ae35cc74080d520d637544448ea681bb3aac2fa8cd919ba1c243418155054202fc0388ea91d4a3a9c73b86eb02c2093431681ab09ae03743c6827501b6084416481ff009a0b92125ce7701a20b64125904b1c29092e023824a85e719e40e042e782e20b9c11f8a45015d0bc63178a448497092c08a85d710a50b9e341817102aa0bc405f82e685e302ec341866f00920bbe0e08fc485cf17d40b880710052055434182a100960b9c175c1c11fc50b9e025868305ce07047f542e780961a0c0e08ff31fe23cbc2028ef884b718bc3168fda848318bc3168e5e8447) (ReplayFast.packedGroup 6 0xd8432f8433089a102c38e805080bf07ac0198003003200d42f186e101ee00e403e80050d6e0b0405d8683031a0bdc182830b187a1c7c05c871d0e8e037a028c0770152116407f4035805e00cc0018035043e037a01cc2c10bc61a0c5708ab720ee01a201ac2c10bc602ec085850f001e088c2268d37205607a42d9806a803303dc2f186e105821a0c3b3889d1566006411380be8033004c2f2810c8007000c34d805080070064001803300fe05c405d802f008a01bc0b8803301760a0c01c801b009600d2028c019006605c40f58071023a02b415882bd00be0974028862d1df2000c316802f05160064019807f02e202ec31680730e8e39347ac8feb058e3fc2039ce5d01823dc202fc68300bd0146038805102e2000c005803301760254003407180a20064019807f000605c405d802f00e201bc039803982e200e40504073801e05c40c38035806a1b541f34071850601be316828b149a1d1c7008feb041e3fc2028c03302e202ec0178045843e07447aa4019800600cc03f81710d0607ac03a875b027e034c01f8051114e038c184806f055606ec169843d00e6049c83b80c7008a00cc01f9077065e1a0c15582c9005e131c038862d05161ac402381130442403c00c88e11bb101c601f907700e21aac00d4071806602ec01f907700e2011c0a9826304d6094475340719c9639043ba83751ba10116019807f00ea00fc453806f0eb60144071868305560b4c03980d3000605c401980bb005e00fc83b80450d0601c43168fcd1c0e092c358407185560b24038400382e2000c075862d1df103ae07580030bca01d401980e100fe05c405d81eb0c5a042405682b11c9a29347ac8feb1fe2059425382cb1165042631680130bca07ac72681090562043644e8ab3031a0e1c5c541099eb23fc425380c0800703ac01980e10176000c07681411571000e07580330176004c07085e5030e066408080ed10da04240e68002821305c405c852d11a6393a075c02f02e200cc07080bb043e05aa06fc0330d06037c10380ea81ef17a440640e386320b5c85c40df954e1adc124826d03b501ce033800b0ac608940f0878900e501be15c806e815b1a0c005811d03d2079c05680bf971604341be82e3055102b6098825900bf0c6402f406f80de0a8c0a6407181920884038820d02123aba038c1091bad00ce019800f00e219e42f182c10d6e07a412c818f060a048c37081d90e0901c60b88070812b01f4080812b1e9501c601980df01c201c401f807d04b63bbc070800f012901c601980df00e23bfc06f803300e2037c05684a510660f9c20f811f089a133a056c0df00660384007825b1fba05740a5852d01723a82038c0e10c5e01c4050ceef001e052c36a8e6b0366225a038c0e100e102560c3803480e318bc00780fd0296413c0a4862f006b03f48278e97017214b40c2403382e200cc16085e30cf201c401a800515c22adc16486e1033a076437c8113201e238404a8eac806b00d403880df0066178c00486b701a201f439482071e52011c056817480e300d401982c10bc6037c3178071000a2b8455b86790dc2076437c82ed012a02760d1801a812b199c05c40718c5e002435b807d0e52081c02380f6806b00cc16085e30cf207ac44e8ab3052e098405f837d070e1fa437082e2806705c401a803300e2002c06f8007007301f477740358066025406f8071001600e401a409581be00cc038800b0072002c31a862f0202000c02380948073001c05c807d0e5214b402381b1030900ce038802f013a00cc01ac2f102a2006a019c5e5001602e4226912b08722a741e28593014200d40198038813b091c3ba80d520d5025631781871c2901c60b880df029e004c038815701be01c40a780131c4218bc7778efb04563be2038c14f01be038c0098005005e067404e867f00ea17c404a81df055a0aac18482c905a6394403880c91006205c47081251d7d06760238e50813b068404e819d1f95038e31780df029e004c002802f01c619fc04a80750be2077c15582d300e206bc00d4071800a077c15682ab06b2004c22681050afa01c403340e381c6027412381af8096068e0238e14813b07fc05c8d37034e159c04e828881c718bc0d0804b008e038c70a41a1800603244378803030a14b405c8413082e1d547e48e9711d23c9a0c2c9e911a63f1a0abcf131c463bcc251868f1e21053e0a782f1033239420a8c04b1461053e00380d504a9050602680471c35041605c8d37089a09c42b3875d0cb9038e05c844d0a5a113c0ae8e4681bf037c07182c10bc619e400781e9031e09640918105001e1adc18285e305820e943708704824716ec29187490461041600786b70582178c33c81e9031e0c140f581d90319038e0b880e3005e3fa2071c171005e18bc06f82c10bc6038c00580090d6e18cc0f482070216092413180f7029d038e01781050c5e037c16085e30cf2038c00282ed0c5e07646fe8ea31fc234dc20b81ae820b18bc06f802f01c6004c7e040e3805e0b042f186b70c6607a4103810b0492038a06fc0df005e048c082800f0eee0404095912b1ed104160b8862f001e00bc0828f051e06001c01f87e7030e0c440a88e6c820b00bc3178101001e04ac082912b1ec90416082802f0476105c69b82e902810416017862f001e04142ef8185082e34dc0ab41858e8a)))) (q (q (ReplayFast.packedGroup 6 0xb42f985f51f4600540eb80370be617d47db8ee50be617d47d184a50be617d47d189f7082e010c44b40378be617d431780370a5a104c20b827d1dc9005601685f30bea3e8c00a862f0a6a00da00ac02d0be617d42f88fa30bd201f400a85d71f6e3ec4026862d007206a47bb4037961a20b2016c5f50be63eb200cc0f3048d00562f985f10bd217d400c802d006e00540018edd037a016c77f4015802a000c2f9801f00b63fe200ac04f002a12b415985010be617a47f54015800617a400a88f31f29013e00185f30be2013c7c4800300c1013e25680590566082c19883b102f900de2f485f50be217cc00c802d000600dc7be81bd00b63f4a01bc5e90bea17c42f98019005a000c01b8f7a805b2a7c7d18fad0bae3ebc7da8fb31dca013c2ae802d01f2010e3168fb0805b01f43d9822f11663ddc158800f00ad00662fa85f3005a000c7d985f50be600b40018fad0bae17d42f485f10be600b40218003153e131c7d78fb5009e15740018faf1f6a1bac2eb80190e0216a402a40578bae174c0ea816680ab3ebc1978df507b63092027c6eb00fa1a845f383ae8087000c7d1402d8be617c42f4802d00863dec7e080379f863bbc01b8fc6808700b4027805500be01840de84ad0be617c4021822f0bce03e43178ffa80871e6415984ad0be617a472688f31d4a062402187bb129604b402b80e680c323cc00a405f80aa17cc2f485f5003a17cc2f885e9037a016402ed00100b718bc00b4059895a179c7f340558be63f942f98f8f037a01f42f985d71c9e04547fc404f8be63bd42f98edd037a01f42f985d71c42045477f4037856606f4253820b0bce2fc40be8fdf0fee40fc3e086090e1e1a5a016c5f30be217a42fa8a9f1f5a3ddc7d18faf1f6a3ecc77282b30dd632e41d884ca8043067c4658158802f05c4000c055002e000403e8021012e00b40ca819901ea1ee4076886d0f8601f425281b913d2225c288837308b6154c283857900b609340d586410416227a016c199015e03b44368e151c4215ec4f44021805a0f9c03e84a308422d540108e02805b06640578e1511e6393a000c01700aa04040278001006e19e404b810120be00b405a8154806f19e404280ed222a2d540cc87751c9200dc70a4001802e0154080804f00020162027c0d901aa04ac7aa4001809e04045aa812b0002082405e86870451016602a8017015e04041d08b55033204ac3ba8e491c2a212402c8685034a19fc06581bd0332393c7288e210a62016e0978e0080ab000c00b80551f12000c323801480ab000c00f80031f26000c0f5801d00aa01343438f3e80ab000c34280150192239c05c80610d0e14b47c78f8d05023cfa028c22117ce060a01bc3a101ae0a742a58aab00da127c22088b50755005e00b8037015e3a740018015049a058482f80511d36000c00a8e6921d602d474f40518006058c00a4037802e02bc753803700f2027201bc003002a058c752402d8416073c04d4017806e06f4016803f002e035406880511f823f2c7a58f270a6a01341cc80751f91014606a803f000a014402a804d037a13bc05c844d072e2a742c980a704ce0a6c121405581aa06642778e2880a303547aa80d5037a00fc0028003009a032440b84ef0172113404f8a9d0486164c13380a6806f00b400b80031ef6000c06a803f000a07ac00f803509de02e4226801d0cf22a7421c859302b500b600b802d006e01447e48fc1037a3f2c05c844d1a6e14b402a8007034e099c0da89f51e96106403283cb1c81015626f8f2680a334dc20b867f037a3f2c0cc8e41084201447e28df701e609347e188ed00c21fd47e387b90271014633f82ee809306d41214037805a005c00181eb1efa02e406e852d037d00c618481b6805b00b4825906b033200c2016d04b005a19e401a402d8006005c00f80b91a6e14b420b802d033238740ae8e36805b3e647cd8f97013e00b2018cdd1041206ac72640218412000200bc0d9006200840248051037a015433b80b9089a34dc03085af0a8614e40b98771096a126401b801680ab19dc14e82750035014600181eb01b9012602481bd0075012633b8068806300840018685003e014402a805b08420bf401880b9089a34dc29c84310cda012202dc0550d0a1a1c06586db035237ea02ac003003e3e0c7c380b90d0e14b402f8f8080a30204342805b20d602e42268d370a861094306810f050a126201ac00303d60172018c1bd0202417c01880f1022a3f5a018ce471c3e1cec722402180aa008401f86e080430154028867d00d2008421082fd03e202e42268d3700c604d401a4021806217c42268d3700c6008407d810516d643f43b180ab061209d40d64069800607ac00e80618bb6076202ac0d900a20184001842105fa007c33e80b9089a34dc031853900aa0b74061406180a20184001801f0cfa018c02a82c9016e37da030c003003e19f40f58f87003a3e0c2fe81d90172018c39b852d00bf08f479e405b80c2152c24d84b3010d015606c80c480a307c401f80548063000c0f582070836016c01180308083051c13d40358a72030a019c5e5008100be0b882f08033034415c81dc800700cc00188390066000c16085e301761a0c01781eb0dc203dc00c8039000a1adc0f48207052e00d403e805f023a02fc11185af04b204c42dd880b06321d7c87082a90692) (ReplayFast.packedGroup 6 0x12c0244003802a03a419082a5057a00a416082b1007a007c06a803f000a081c10d81d3000637ac76a8f5b003231d41ec82730526011408c403d803e0054074800f06420014000807d01aa00fc7a988e511ee00f415882c1054a0af47b98029094e3d7437f81ef003231d46f681d304e60a4c0b780458d9a09da01ec00500fa3d4c01f801d03ce37b41038f5d00320f6408c8047028a38ba014c03f000a086403381e5051e07f2006c2c10019009600a80e9004a064c0284015802e035400f801500b2006a00ac0d5000201f400b8145003e3d0a000c0170002036400f89048003035406c803f000a03a40bd800f002a3d9c7ff89fd1e0e013401481e7054a0004101402981d2081c10d8e0b0322044c7e8879d18e20f640598fe6804b03a400286b7042e00fc16081e90cf2003c190817b0302019c08d8a5f0df21fa200ac0150cf200fc1664015802a0364074800502f603540148025040e006c0268f651ec23b447a68d7b1bcd00a606c80e90642034406a803f000a00745f9821b194a00f41528249053207f4033826700b9005606c80e9000a05ec00a8029004a081c10d8044804b03640748321000a035401f81e503ce092415281fd04ce009402ec2730a1e0122022c0451c0a013c704404581a2035406c805d009e3c0479980451ec101767828f351eca01160888c70805303a41ec80b301aa0364022400f801e0b6c014405b809a01660238e248077033401d405781de008202ac1711c7603640bb81711f6e015c296854b00aa0c447a2405782e22aac24f868f1f6101560b880471f6209440e4402182e23eca001c0030041014e001819e809f000c0ac40398006225a01ac00306e500ce08f86148063000c080402f80061b92016c04b003500260b88008801f0c842fc867f05b62b9456682a9000a00fc1c981e8801b003c33c85e306422a4400686af217a071a014cc95058217e437380830409003e160821d0d922d4c3b982350f122ada004cea300123ab4001800f00661a0c014859d01fa413c01682b11cd6129c4e3808b0072133437486ec805b000c014800f006600b470a80e112023a5a016c68300523a9c02781b71d2e0c242f28ab3055207e4854400f8d0600a42f182cc8013000c751802900a600d40048e97005e00c401984a3005a003c0b440319d4e00a411a8ab700623852007c21d0bbe003c0f3402f806a002474b8dd51d4e00a415882c100660dec735875311821f0c4368a1d01ca271c73b8117099a1af2004c0030052004c00480330bca3a9c07e87c1005e081c10e8ea500aa07dc0f48eab0492050c0ac4055856203bc2538e6a805f1794017403580063a9c014800b006a086c05880091d4a3aac01980fd0e621bac3e0869116e2128c1588ab31d2d014e0018ea30052001407f8e6b01aa0344740804d062214d4029821b0d6e05740194053800639dc0818dd480a30b54185404980060122027c003083a026411582510242127c09480328087011c00d4041a07e000c07c4037894a000c1f3402f80260292011c00300460afc01b4023800600bc0118037006b0adc01440238046005c30a4023805e05c40148321006a17bc10e85df048a0104191802308ea18a4200404191aa1bbc381402f800600dc15f8029005e004c2f280890562036434281fb093e00d401981710073000c0c5402f8006005c30a803500661a1406c871502e23a5c7568ea500720b2416d8eab01f205b43d984cd005e1274296815f1d4d00e601a803300520c840b884d904ca023c1588dd51cd60f6c2568c510336213475587c50396287473b40178006005a01ac0030e2a00d401bc0170c2900d606c8677005202442f182c10e0e2adc61e8093027900ce0b88ea8805f000c184821504ca0ac41648b710e1a05fa016c0030471007e026801a803b086c046401b8006006a00cc0b301d1000e01780370c5a000c0b88fb10bea009c0148ea7101a012c7f88019043e01fc8548feb0bca0b147e240198c5a05c401780371f62009c753804b005217d4001801d003207b42a486811fd61d1c01f82bb093500762f781f4803308fc070803280070064001801f005d00660b882370032007401485f50d361b8a00ec027003318b40b88fb0802b004c16185e500120b0435b86c9002a42f410c81970e560c2c16d8a90802b0b0444e801300121b2433c863305860054548800c802b0b6c2fc830b00a60812006c5e500310006000800d0be6175c01a800d0be6000c00f85e9002a016c7f74015800200342f9813700060e6c0798132801b17cc2f485f5003a3ebc7d8800d040237d2006c001001a17cc2fa8ee5003a3ec409b8e3b04a600542f885d3007203b406d886d05663ecc815802d0aba16b201cc5f30bea010a00ec01d0bea17cc7bb402d887a1124020401d8be617d400080e11c76011c1168fb08033063c44e40158bea000400a8019008e04dc71e4019845a3ee200ac003003e1ddc00b4001800200542f98039003a005400c802c8073000c7bd81bd1f9500b60008015000617a47bf81bd00b63f5a000c0150bd2000401681bd00ba17cc00a8001005a06f400c8fe8805b005400180010be63e22000c0150be617a401c807d0bae0004317802d041603cc02840398002000c317801f1f2500de001801e803b005400185f30bd217d400e402d80063e2c0de8fee802b)) (q (ReplayFast.packedGroup 4 0x1c13c8271080e019c32c82bd004a174c2f482151aca1e240f1403f804e00bc2f88d0b00aa0082017c0b90b5e1c8469b84170a96150c277844d000a01941b384e5050e127c0138039005d009e01680270045001e1bf8387063a001a01ec00b000900d63db8010805f05c400b8fa280530104875400180020702012c0010665007e000906a803b00040fd40199c7610747d8401580260012008c1711f6d003e0009076801b000421040098022095a003c001142900160008006800703a47bb400181aa001400a80e902f6007c1a2803d0002002426b8005002a03a401f800303ce081c00e801f00fa0354006800f0032127c1b883d9009e37ac76a8119008e05147164019800200f40178008801f27c401a400d803e000403e80d5004a3d2c09d80148013001400a80e9007e000c0f38207007a007c007817b000201f406880d50ed23c6c004800d1e39002602783d901663c62001c03d003e0054074800502f6000406880d505620b040018ec71e36002478e4003802a03a416082b1007a007c002817b0002035401f84d700063db476984a7138e219c3df8a1d1bd21bfc7ab4003802a03a416082b1007a007c000807d01aa000c7a889f100a5002625380528007005406c80e906420a9415e8029007e001400181e503fa092413382730012) (q (ReplayFast.packedGroup 3 0x1784004400b802e38ea004d05d0012051a003c0150036011c003800f1c81001e0058037000d002e000800f0519001e00780431c41001600b8005007a03a2002c005003e3e8a002c0011f5a0034002800b01d23b94252801900710006000802d0045000600b8007004e00047bc802f1c7e00d405c854b0a5a3d240158eea8003010c0178685004e001c718868700b60002003c03d000e004c2f280890f6e001c2f28013004a1a1400e4025800e00ec0138171093e3ec401380110562015a003c02f004e00d405c854b000e3ea471c807b1e85001e69b802f017214e4218847308e2152c2a187b7089a00fc01786850146) (ReplayFast.packedGroup 2 0x5c400380e90002010c0054001800e03a400b8003002200047d181791f62041c7a24001802e001c0748ee50002001c07480371f59000e000800701d2005c0018fa31f5a00dc7724003800e03a400b80031f6209340678f45000e03a400b8ee500063ec412680051bea00c40d580290066084c01081c31f5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34498 : (runProg 6 (evenMask 217) (s34498,get4 s34498 0) p34498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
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
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h35 h50 h51 h57 h67 h69 h74 h85 h89 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s34498 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3501,Z7822,(R u1 Z14 1)⟩,⟨(R (R Z985 u67 67) u81 81),Z4769,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1866,Z5707,Z1866,Z1866⟩,⟨Z2646,(R (R Z6851 u35 35) u118 118),Z2646,Z2646⟩⟩,⟨⟨Z300,Z3737,Z300,Z300⟩,⟨(R u32 Z1209 32),Z5057,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5994 u35 35),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u113 Z2936 113),(R Z7073 u35 35),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z544,Z3884,Z544,Z544⟩,⟨(R u96 Z1452 96),Z5183,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2241,(R Z6194 u74 74),Z2241,Z2241⟩,⟨Z3100,(R Z7272 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R Z720 u74 74),Z4303,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1645 96),Z5363,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z6446,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3321,(R Z7526 u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3533,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1023,Z4854,Z1023,Z1023⟩,⟨(R Z1948 u37 37),Z5760,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2676,(R (R Z6908 u35 35) u74 74),Z2676,Z2676⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3794,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1247 96),Z5073,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2138,Z6044,Z2138,Z2138⟩,⟨Z2987,Z7136,Z2987,Z2987⟩⟩,⟨⟨Z590,Z4035,Z590,Z590⟩,⟨(R u32 Z1520 32),Z5220,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z6242,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3147,Z7310,Z3147,Z3147⟩⟩,⟨⟨Z748,Z4383,Z748,Z748⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R u48 Z2456 48),(R Z6573 u35 35),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3372,(R Z7560 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3620,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u21 (R Z1064 u17 17) 21),Z4921,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u119 Z2013 119),Z5834,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2756 u50 50),(R Z6992 u35 35),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z380,Z3848,Z380,Z380⟩,⟨(R u89 Z1342 89),Z5117,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2183,Z6098,Z2183,Z2183⟩,⟨Z3018,Z7170,Z3018,Z3018⟩⟩,⟨⟨Z634,Z4119,Z634,Z634⟩,⟨(R u96 Z1559 96),Z5261,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u101 Z2330 101),(R Z6314 u35 35),(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3182,Z7404,Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4587,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1760 u97 97),Z5574,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2480 112),(R Z6636 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3417,(R Z7734 u35 35),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z284,Z3683,Z284,Z284⟩,⟨(R (R Z1145 u85 85) u118 118),Z5001,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2047 48),Z5874,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7036,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,⟨Z1406,Z5146,Z1406,Z1406⟩,⟨Z2217,Z6142,Z2217,Z2217⟩,⟨Z3048,(R Z7209 u74 74),Z3048,Z3048⟩⟩,⟨⟨(R Z670 u69 69),Z4195,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1603 96),Z5304,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),Z6378,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u119 Z3254 119),Z7468,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z930 u81 81),Z4723,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1842 u35 35),Z5652,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u113 Z2556 113),(R Z6758 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3452,(R Z7776 u35 35),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3512,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z4777,Z992,Z992⟩,⟨Z1870,Z5720,Z1870,Z1870⟩,⟨(R (R Z2652 u50 50) u51 51),Z6866,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z309,Z3760,Z309,Z309⟩,⟨(R u32 Z1218 32),Z5061,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2113,Z6008,Z2113,Z2113⟩,⟨Z2958,Z7088,Z2958,Z2958⟩⟩,⟨⟨Z554,Z3979,Z554,Z554⟩,⟨Z1466,Z5189,Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R Z6206 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3105,(R (R Z7278 u74 74) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z735,Z4319,Z735,Z735⟩,⟨(R u96 Z1649 96),Z5375,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R Z6535 u35 35),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3326,(R Z7532 u35 35),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z180,Z3566,Z180,Z180⟩,⟨Z1031,Z4865,Z1031,Z1031⟩,⟨(R u101 Z1955 101),Z5780,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2680,(R Z6937 u35 35),Z2680,Z2680⟩⟩,⟨⟨Z353,Z3814,Z353,Z353⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5078,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2154,Z6062,Z2154,Z2154⟩,⟨Z2991,(R Z7142 u35 35),Z2991,Z2991⟩⟩,⟨⟨(R Z614 u74 74),Z4051,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),Z5236,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),(R Z6260 u35 35),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3155 u117 117),Z7361,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z771,Z4407,Z771,Z771⟩,⟨(R (R Z1736 u2 2) u50 50),Z5493,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2462 48),(R Z6578 u35 35),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3382,(R Z7592 u118 118),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3637,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1095,Z4932,Z1095,Z1095⟩,⟨(R u119 (R u101 Z2017 101) 119),Z5849,(R u119 (R u101 Z2017 101) 119),(R u119 (R u101 Z2017 101) 119)⟩,⟨(R u119 Z2820 119),(R Z7002 u35 35),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z403,Z3853,Z403,Z403⟩,⟨Z1360,Z5125,Z1360,Z1360⟩,⟨(R Z2187 u74 74),Z6106,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7179 u35 35) u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z4143,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1574 32),Z5265,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u101 Z2338 101),Z6326,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3207,(R Z7418 u118 118),Z3207,Z3207⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4627,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1796,Z5585,Z1796,Z1796⟩,⟨(R u112 Z2484 112),Z6670,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3427,(R Z7739 u35 35),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z288,Z3701,Z288,Z288⟩,⟨(R u21 Z1159 21),Z5014,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2061 112),Z5951,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2865 u55 55),(R Z7043 u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z512,Z3872,Z512,Z512⟩,⟨(R u32 Z1420 32),Z5152,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2226,Z6158,Z2226,Z2226⟩,⟨Z3052,(R Z7221 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z678,Z4215,Z678,Z678⟩,⟨(R u96 Z1607 96),Z5312,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),Z6394,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7473,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z934 u81 81),Z4741,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1846,Z5671,Z1846,Z1846⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6787,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3460,(R Z7781 u35 35),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3519,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1002,Z4806,Z1002,Z1002⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5738,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2667,(R Z6884 u74 74),Z2667,Z2667⟩⟩,⟨⟨(R Z322 u3 3),Z3764,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1232 96),Z5065,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2122,Z6026,Z2122,Z2122⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7098 u35 35),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z3999,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u21 Z1486 21),Z5197,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2255 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3114,(R (R Z7286 u74 74) u118 118),Z3114,Z3114⟩⟩,⟨⟨Z739,Z4339,Z739,Z739⟩,⟨(R u96 Z1653 96),Z5405,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),Z6546,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3333,(R Z7537 u35 35),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z184,Z3591,Z184,Z184⟩,⟨Z1039,Z4875,Z1039,Z1039⟩,⟨(R Z1976 u118 118),Z5787,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2736,Z6946,Z2736,Z2736⟩⟩,⟨⟨Z359,Z3827,Z359,Z359⟩,⟨Z1307,Z5095,Z1307,Z1307⟩,⟨Z2162,Z6074,Z2162,Z2162⟩,⟨Z2995,(R Z7153 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z620,Z4079,Z620,Z620⟩,⟨(R u32 Z1535 32),Z5244,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,(R Z6274 u118 118),Z2305,Z2305⟩,⟨Z3163,(R Z7367 u35 35),Z3163,Z3163⟩⟩,⟨⟨Z775,Z4459,Z775,Z775⟩,⟨Z1751,Z5511,Z1751,Z1751⟩,⟨(R u112 Z2472 112),(R Z6590 u35 35),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3388,(R (R Z7600 u35 35) u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z261,Z3654,Z261,Z261⟩,⟨(R u21 Z1105 21),Z4952,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u119 Z2023 119),Z5862,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2830 119),(R Z7008 u35 35),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3858,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1389 89),Z5137,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2199,Z6116,Z2199,Z2199⟩,⟨Z3033,(R Z7195 u74 74),Z3033,Z3033⟩⟩,⟨⟨Z650,Z4159,Z650,Z650⟩,⟨(R u32 Z1579 32),Z5272,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),Z6340,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3232 u55 55),Z7450,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4667,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5603,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6722 u35 35),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3434,Z7752,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z292,Z3708,Z292,Z292⟩,⟨(R u119 Z1184 119),Z5019,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2070 112),Z5960,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2892 u118 118),(R (R Z7048 u74 74) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z531,Z3876,Z531,Z531⟩,⟨(R u32 Z1431 32),Z5163,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2230,(R Z6170 u74 74),Z2230,Z2230⟩,⟨Z3073,(R (R Z7252 u74 74) u118 118),Z3073,Z3073⟩⟩,⟨⟨Z690,Z4235,Z690,Z690⟩,⟨(R u32 Z1629 32),Z5337,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),(R Z6414 u35 35),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7481 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4750,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1853,Z5694,Z1853,Z1853⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6797 u35 35),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3488,(R (R Z7788 u35 35) u118 118),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3525,Z158,Z158⟩,⟨Z1017,Z4831,Z1017,Z1017⟩,⟨Z1937,Z5746,Z1937,Z1937⟩,⟨Z2672,Z6900,Z2672,Z2672⟩⟩,⟨⟨Z335,Z3771,Z335,Z335⟩,⟨(R u96 Z1241 96),Z5069,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2133 u97 97),(R Z6036 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2978,Z7130,Z2978,Z2978⟩⟩,⟨⟨Z567,Z4019,Z567,Z567⟩,⟨(R u89 Z1505 89),Z5211,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2269 112),(R Z6230 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3126 u57 57),(R Z7298 u35 35),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z743,Z4355,Z743,Z743⟩,⟨(R u96 Z1657 96),Z5417,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),Z6558,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3341,Z7549,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3616,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u21 Z1046 21),Z4904,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z2002 u35 35) u55 55),Z5813,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z2748,Z6961,Z2748,Z2748⟩⟩,⟨⟨Z375,Z3831,Z375,Z375⟩,⟨(R u89 Z1335 89),Z5105,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2168,(R Z6084 u118 118),Z2168,Z2168⟩,⟨Z2999,Z7160,Z2999,Z2999⟩⟩,⟨⟨Z627,Z4099,Z627,Z627⟩,⟨(R u96 Z1549 96),Z5257,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u101 Z2326 101),Z6290,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3175,(R Z7383 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4567,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1756,Z5540,Z1756,Z1756⟩,⟨(R u112 Z2476 112),(R Z6598 u35 35),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3395,(R Z7613 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3672,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1138,Z4984,Z1138,Z1138⟩,⟨(R u48 Z2039 48),Z5869,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7026,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3862,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1400 89),Z5142,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2208,(R Z6133 u35 35),Z2208,Z2208⟩,⟨Z3042,(R Z7202 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R Z665 u69 69),Z4175,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1599 96),Z5287,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),Z6362,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3236 u55 55),(R (R Z7456 u35 35) u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z925,Z4703,Z925,Z925⟩,⟨Z1818,Z5635,Z1818,Z1818⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6743 u118 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3445,(R Z7760 u118 118),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3716,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u119 Z1194 119),Z5039,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2076 112),Z5970,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7061,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3880,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5175,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2237,(R Z6178 u74 74),Z2237,Z2237⟩,⟨Z3080,(R (R (R Z7260 u35 35) u74 74) u118 118),Z3080,Z3080⟩⟩,⟨⟨Z697,Z4255,Z697,Z697⟩,⟨(R u32 Z1636 32),Z5357,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),Z6426,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3317,(R Z7496 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z971,Z4760,Z971,Z971⟩,⟨Z1858,Z5701,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z6842,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R Z7795 u35 35),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3505,(R Z7824 u118 118),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R Z986 u67 67) u81 81),Z4773,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1867,Z5712,Z1867,Z1867⟩,⟨Z2647,(R Z6853 u35 35),Z2647,Z2647⟩⟩,⟨⟨Z302,Z3756,Z302,Z302⟩,⟨(R u32 Z1210 32),Z5058,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z5996 u35 35),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7075,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z545,Z3885,Z545,Z545⟩,⟨(R u96 Z1456 96),Z5184,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,(R Z6196 u74 74),Z2242,Z2242⟩,⟨Z3101,(R (R Z7273 u74 74) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z721,Z4307,Z721,Z721⟩,⟨(R u96 Z1646 96),Z5368,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),Z6448,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3322,Z7528,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3536,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1025,Z4861,Z1025,Z1025⟩,⟨Z1950,Z5764,Z1950,Z1950⟩,⟨Z2677,(R Z6916 u74 74),Z2677,Z2677⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3799,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u89 Z1281 89),Z5074,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2144,Z6046,Z2144,Z2144⟩,⟨Z2988,(R Z7138 u35 35),Z2988,Z2988⟩⟩,⟨⟨Z591,Z4039,Z591,Z591⟩,⟨(R u32 Z1521 32),Z5224,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z6244,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3152 u117 117),(R Z7311 u35 35),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z749,Z4387,Z749,Z749⟩,⟨Z1723,Z5463,Z1723,Z1723⟩,⟨(R u48 Z2457 48),(R Z6574 u35 35),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3375,(R Z7588 u35 35),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3632,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4922,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u101 Z2014 101),Z5837,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R Z2757 u50 50),Z6994,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z386,Z3849,Z386,Z386⟩,⟨Z1348,Z5120,Z1348,Z1348⟩,⟨(R Z2184 u74 74),Z6100,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7171,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z638,Z4123,Z638,Z638⟩,⟨(R u96 Z1560 96),Z5262,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u101 Z2332 101),(R Z6316 u35 35),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3184,Z7413,Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4607,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1761 u97 97),Z5576,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2481 112),Z6650,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3418,(R Z7735 u35 35),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z285,Z3684,Z285,Z285⟩,⟨(R (R Z1146 u85 85) u118 118),Z5002,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u48 Z2048 48),Z5883,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,(R Z7038 u74 74),Z2840,Z2840⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3869,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1411,Z5147,Z1411,Z1411⟩,⟨Z2218,Z6146,Z2218,Z2218⟩,⟨Z3049,(R Z7217 u74 74),Z3049,Z3049⟩⟩,⟨⟨Z671,Z4199,Z671,Z671⟩,⟨(R u96 Z1604 96),Z5305,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z6380,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u119 Z3255 119),(R Z7469 u118 118),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z931 u81 81),Z4731,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1843 u35 35),Z5658,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2557 113),Z6783,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,(R (R Z7777 u35 35) u118 118),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3514,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z993,Z4779,Z993,Z993⟩,⟨(R u101 Z1899 101),Z5724,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2660,Z6867,Z2660,Z2660⟩⟩,⟨⟨Z310,Z3761,Z310,Z310⟩,⟨(R u32 Z1219 32),Z5062,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2115,(R Z6012 u118 118),Z2115,Z2115⟩,⟨Z2959,(R Z7090 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z557,Z3983,Z557,Z557⟩,⟨Z1476,Z5190,Z1476,Z1476⟩,⟨(R u48 Z2249 48),(R Z6208 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3108,(R Z7282 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z736,Z4327,Z736,Z736⟩,⟨(R u96 Z1650 96),Z5380,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R Z6536 u35 35),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3327,(R Z7533 u35 35),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z181,Z3572,Z181,Z181⟩,⟨Z1036,Z4866,Z1036,Z1036⟩,⟨(R u101 Z1957 101),Z5784,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u49 Z2686 49),Z6939,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z354,Z3816,Z354,Z354⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5083,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2155,Z6064,Z2155,Z2155⟩,⟨Z2992,(R Z7143 u35 35),Z2992,Z2992⟩⟩,⟨⟨Z616,Z4055,Z616,Z616⟩,⟨(R u32 Z1532 32),Z5237,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),Z6266,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3156 u117 117),(R Z7363 u35 35),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z772,Z4411,Z772,Z772⟩,⟨(R (R Z1737 u2 2) u50 50),Z5502,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2465 48),(R Z6580 u35 35),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3384,Z7594,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3639,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1101 21),Z4938,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2018 101),Z5852,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u119 Z2821 119),(R Z7003 u35 35),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z404,Z3854,Z404,Z404⟩,⟨Z1380,Z5127,Z1380,Z1380⟩,⟨(R Z2188 u74 74),Z6108,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3026,(R (R Z7183 u74 74) u118 118),Z3026,Z3026⟩⟩,⟨⟨(R Z644 u9 9),Z4147,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1575 32),Z5266,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u101 Z2339 101),Z6328,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R Z3208 u118 118),(R Z7444 u35 35),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4635,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1797,Z5586,Z1797,Z1797⟩,⟨(R u112 Z2485 112),Z6672,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3428,(R Z7740 u35 35),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z289,Z3703,Z289,Z289⟩,⟨(R u21 Z1160 21),Z5015,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2064 112),Z5954,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2866,(R (R Z7044 u35 35) u74 74),Z2866,Z2866⟩⟩,⟨⟨Z518,Z3873,Z518,Z518⟩,⟨(R u32 Z1425 32),Z5156,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2227,Z6160,Z2227,Z2227⟩,⟨Z3054,(R (R Z7222 u74 74) u118 118),Z3054,Z3054⟩⟩,⟨⟨Z679,Z4223,Z679,Z679⟩,⟨(R u96 Z1608 96),Z5330,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),Z6398,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7474 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z936,Z4743,Z936,Z936⟩,⟨Z1847,Z5679,Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6790,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3462,(R (R Z7782 u35 35) u118 118),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3521,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,Z4812,Z1005,Z1005⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5743,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2669,Z6886,Z2669,Z2669⟩⟩,⟨⟨(R Z323 u3 3),Z3765,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1235 96),Z5066,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2125,Z6030,Z2125,Z2125⟩,⟨(R (R Z2968 u50 50) u57 57),Z7100,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4007,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1489 u25 25),Z5198,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2259 48),(R Z6222 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3115,(R Z7291 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z740,Z4343,Z740,Z740⟩,⟨(R u96 Z1654 96),Z5413,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z6548,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3335,(R Z7538 u35 35),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z185,Z3613,Z185,Z185⟩,⟨Z1040,Z4876,Z1040,Z1040⟩,⟨Z1977,Z5788,Z1977,Z1977⟩,⟨Z2742,(R Z6950 u35 35),Z2742,Z2742⟩⟩,⟨⟨Z360,Z3828,Z360,Z360⟩,⟨Z1327,Z5097,Z1327,Z1327⟩,⟨Z2164,Z6076,Z2164,Z2164⟩,⟨Z2996,Z7155,Z2996,Z2996⟩⟩,⟨⟨Z621,Z4083,Z621,Z621⟩,⟨(R u96 Z1546 96),Z5247,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2311,(R Z6276 u118 118),Z2311,Z2311⟩,⟨Z3165,Z7377,Z3165,Z3165⟩⟩,⟨⟨Z777,Z4511,Z777,Z777⟩,⟨Z1752,Z5526,Z1752,Z1752⟩,⟨(R u112 Z2473 112),(R Z6592 u35 35),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3392,(R Z7602 u35 35),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z262,Z3656,Z262,Z262⟩,⟨Z1114,Z4956,Z1114,Z1114⟩,⟨Z2030,Z5865,Z2030,Z2030⟩,⟨(R u119 Z2831 119),(R Z7017 u118 118),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u65 Z447 65),Z3859,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u89 Z1390 89),Z5138,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2201,Z6118,Z2201,Z2201⟩,⟨Z3035,(R Z7196 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z651,Z4163,Z651,Z651⟩,⟨(R u32 Z1580 32),Z5274,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),Z6346,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3233 u55 55),Z7451,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z920,Z4671,Z920,Z920⟩,⟨(R (R Z1814 u67 67) u97 97),Z5610,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2506 113),Z6724,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3436,Z7753,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z293,Z3710,Z293,Z293⟩,⟨Z1191,Z5020,Z1191,Z1191⟩,⟨(R u112 Z2071 112),(R Z5962 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2921 113),(R Z7050 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3877,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5164,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,(R Z6172 u74 74),Z2231,Z2231⟩,⟨Z3075,(R Z7256 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z693,Z4243,Z693,Z693⟩,⟨(R u32 Z1631 32),Z5342,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2388 112),(R Z6416 u35 35),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7486,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4751,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z5695,Z1854,Z1854⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6808,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3489,(R (R Z7789 u35 35) u118 118),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3527,Z159,Z159⟩,⟨Z1018,Z4839,Z1018,Z1018⟩,⟨Z1941,Z5747,Z1941,Z1941⟩,⟨Z2673,(R Z6902 u74 74),Z2673,Z2673⟩⟩,⟨⟨Z336,Z3773,Z336,Z336⟩,⟨(R u96 Z1242 96),Z5070,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2134 u97 97),Z6038,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2979,Z7131,Z2979,Z2979⟩⟩,⟨⟨Z573,Z4023,Z573,Z573⟩,⟨(R u89 Z1511 89),Z5213,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2273 112),Z6234,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3130 u57 57),Z7301,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z745,Z4359,Z745,Z745⟩,⟨(R u96 Z1658 96),Z5424,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),Z6560,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3351,Z7551,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3617,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u21 Z1052 21),Z4910,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u101 Z2004 101),Z5814,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2749,(R Z6962 u35 35),Z2749,Z2749⟩⟩,⟨⟨Z377,Z3832,Z377,Z377⟩,⟨(R u89 Z1337 89),Z5108,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2170,Z6090,Z2170,Z2170⟩,⟨Z3005,(R Z7164 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z628,Z4103,Z628,Z628⟩,⟨(R u96 Z1556 96),Z5258,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,Z6294,Z2327,Z2327⟩,⟨Z3176,(R Z7389 u118 118),Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4575,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1757,Z5541,Z1757,Z1757⟩,⟨(R u112 Z2477 112),(R Z6600 u35 35),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3397,Z7615,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3675,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1142 u85 85),Z4988,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2041 48),Z5870,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7028 u118 118),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z471,Z3863,Z471,Z471⟩,⟨(R u89 Z1401 89),Z5143,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2210 u35 35),(R Z6134 u35 35),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3044,(R Z7205 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R Z666 u69 69),Z4179,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1600 96),Z5293,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R Z6366 u35 35),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u119 Z3248 119),(R Z7458 u35 35),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z926,Z4711,Z926,Z926⟩,⟨Z1834,Z5636,Z1834,Z1834⟩,⟨(R u113 Z2550 113),(R Z6750 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3446,(R Z7762 u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3719,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1195 u85 85),Z5040,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨(R u113 Z2930 113),(R Z7063 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z539,Z3881,Z539,Z539⟩,⟨(R u96 Z1446 96),Z5176,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,(R Z6180 u74 74),Z2238,Z2238⟩,⟨Z3086,(R (R Z7262 u35 35) u74 74),Z3086,Z3086⟩⟩,⟨⟨Z706,Z4259,Z706,Z706⟩,⟨(R u32 Z1642 32),Z5359,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),Z6428,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3318,(R Z7522 u35 35),Z3318,Z3318⟩⟩,⟨⟨Z980,Z4761,Z980,Z980⟩,⟨Z1859,Z5702,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R Z6843 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,(R Z7796 u35 35),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7826 u118 118),(R u65 Z21 65)⟩,⟨(R (R Z988 u67 67) u81 81),Z4774,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1868,Z5713,Z1868,Z1868⟩,⟨Z2648,Z6863,Z2648,Z2648⟩⟩,⟨⟨Z303,Z3758,Z303,Z303⟩,⟨(R u32 Z1215 32),Z5059,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6002,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7077 u118 118),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z548,Z3886,Z548,Z548⟩,⟨(R u96 Z1457 96),Z5185,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),(R (R Z6198 u35 35) u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3103,(R Z7275 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R Z723 u74 74),Z4311,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1647 96),Z5369,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),(R Z6533 u35 35),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3323,Z7529,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z178,Z3542,Z178,Z178⟩,⟨Z1027,Z4862,Z1027,Z1027⟩,⟨(R u101 Z1951 101),Z5771,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2678,Z6933,Z2678,Z2678⟩⟩,⟨⟨(R Z351 u67 67),Z3810,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1283 89),Z5075,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2145,Z6048,Z2145,Z2145⟩,⟨Z2989,(R Z7139 u35 35),Z2989,Z2989⟩⟩,⟨⟨Z600,Z4043,Z600,Z600⟩,⟨(R u32 Z1522 32),Z5225,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z6254,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3153 u117 117),(R Z7323 u35 35),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z761,Z4391,Z761,Z761⟩,⟨(R Z1734 u2 2),Z5478,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2458 48),(R Z6575 u35 35),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3376,Z7590,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3633,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4926,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u119 (R u101 Z2015 101) 119),Z5840,(R u119 (R u101 Z2015 101) 119),(R u119 (R u101 Z2015 101) 119)⟩,⟨(R Z2759 u50 50),Z6995,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z400,Z3850,Z400,Z400⟩,⟨Z1351,Z5122,Z1351,Z1351⟩,⟨(R Z2185 u74 74),(R Z6102 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7172,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z639 u9 9),Z4131,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1561 96),Z5263,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u101 Z2335 101),Z6322,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3191,(R Z7414 u35 35),Z3191,Z3191⟩⟩,⟨⟨Z883,Z4615,Z883,Z883⟩,⟨(R Z1762 u97 97),Z5581,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2482 112),(R Z6656 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3420,(R (R Z7736 u35 35) u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z286,Z3688,Z286,Z286⟩,⟨(R Z1147 u118 118),Z5007,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2050 48),(R Z5887 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2852,(R Z7039 u74 74),Z2852,Z2852⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3870,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1414 32),Z5150,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2219,Z6148,Z2219,Z2219⟩,⟨Z3050,(R (R Z7218 u35 35) u74 74),Z3050,Z3050⟩⟩,⟨⟨Z676,Z4203,Z676,Z676⟩,⟨(R u96 Z1605 96),Z5306,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R Z6384 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,Z7471,Z3260,Z3260⟩⟩,⟨⟨(R Z932 u81 81),Z4734,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1844,Z5668,Z1844,Z1844⟩,⟨(R u113 Z2558 113),(R Z6784 u35 35),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3455,(R Z7779 u35 35),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3515,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,Z4789,Z999,Z999⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5727,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2664,(R Z6869 u118 118),Z2664,Z2664⟩⟩,⟨⟨Z314,Z3762,Z314,Z314⟩,⟨(R u32 Z1221 32),Z5063,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2116,Z6018,Z2116,Z2116⟩,⟨Z2962,Z7092,Z2962,Z2962⟩⟩,⟨⟨(R Z559 u67 67),Z3991,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u21 Z1480 21),Z5191,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2253 48),(R Z6210 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3109,(R (R Z7284 u74 74) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z737,Z4331,Z737,Z737⟩,⟨(R u96 Z1651 96),Z5381,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),Z6542,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3328,(R (R Z7534 u35 35) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z182,Z3578,Z182,Z182⟩,⟨Z1037,Z4867,Z1037,Z1037⟩,⟨(R u101 Z1959 101),Z5785,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u49 (R u21 Z2688 21) 49),Z6943,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩⟩,⟨⟨Z356,Z3817,Z356,Z356⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5087,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2156,(R Z6066 u35 35),Z2156,Z2156⟩,⟨Z2993,(R Z7144 u35 35),Z2993,Z2993⟩⟩,⟨⟨(R Z617 u74 74),Z4063,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z5240,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,Z6270,Z2295,Z2295⟩,⟨(R Z3157 u117 117),(R Z7364 u35 35),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z773,Z4415,Z773,Z773⟩,⟨Z1749,Z5505,Z1749,Z1749⟩,⟨(R u48 Z2466 48),(R (R Z6582 u35 35) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3385,(R Z7598 u35 35),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3641,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1102 21),Z4939,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u119 (R u101 Z2019 101) 119),Z5857,(R u119 (R u101 Z2019 101) 119),(R u119 (R u101 Z2019 101) 119)⟩,⟨(R u119 Z2822 119),(R (R Z7004 u35 35) u118 118),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z405,Z3855,Z405,Z405⟩,⟨(R Z1381 u25 25),Z5128,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨Z3031,(R Z7192 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z645,Z4151,Z645,Z645⟩,⟨(R u32 Z1576 32),Z5267,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u101 Z2341 101),(R Z6332 u118 118),(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R Z3210 u118 118),Z7446,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4639,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1799,Z5591,Z1799,Z1799⟩,⟨(R u112 Z2487 112),(R Z6680 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3430,(R Z7749 u118 118),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z290,Z3704,Z290,Z290⟩,⟨(R Z1173 u55 55),Z5016,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2065 112),Z5956,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2872 119),(R Z7046 u74 74),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z519,Z3874,Z519,Z519⟩,⟨(R u32 Z1426 32),Z5158,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2228,Z6162,Z2228,Z2228⟩,⟨Z3055,(R Z7224 u74 74),Z3055,Z3055⟩⟩,⟨⟨Z680,Z4227,Z680,Z680⟩,⟨(R u32 Z1627 32),Z5333,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2385 112),Z6400,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7476,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z941,Z4744,Z941,Z941⟩,⟨Z1848,Z5686,Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z6791,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3463,(R Z7784 u35 35),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3522,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1015,Z4816,Z1015,Z1015⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5744,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2670,(R Z6892 u35 35),Z2670,Z2670⟩⟩,⟨⟨(R Z326 u3 3),Z3767,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1236 96),Z5067,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2130 u97 97),Z6032,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7104,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4011,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u89 Z1498 89),Z5203,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2260 48),(R Z6224 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3120,(R Z7292 u74 74),Z3120,Z3120⟩⟩,⟨⟨Z741,Z4347,Z741,Z741⟩,⟨(R u96 Z1655 96),Z5414,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),(R Z6550 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3337,Z7546,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z186,Z3614,Z186,Z186⟩,⟨Z1041,Z4900,Z1041,Z1041⟩,⟨(R (R (R Z1998 u35 35) u37 37) u55 55),Z5800,(R (R (R Z1998 u35 35) u37 37) u55 55),(R (R (R Z1998 u35 35) u37 37) u55 55)⟩,⟨Z2743,Z6952,Z2743,Z2743⟩⟩,⟨⟨Z366,Z3829,Z366,Z366⟩,⟨(R Z1329 u25 25),Z5101,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2165,Z6078,Z2165,Z2165⟩,⟨Z2997,Z7157,Z2997,Z2997⟩⟩,⟨⟨Z622,Z4091,Z622,Z622⟩,⟨(R u96 Z1547 96),Z5248,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2314,Z6282,Z2314,Z2314⟩,⟨Z3166,Z7380,Z3166,Z3166⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4515,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1753,Z5529,Z1753,Z1753⟩,⟨(R u112 Z2474 112),(R Z6594 u35 35),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3393,(R Z7603 u35 35),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z263,Z3658,Z263,Z263⟩,⟨Z1121,Z4969,Z1121,Z1121⟩,⟨(R u48 Z2035 48),Z5866,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2832 119),Z7021,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3860,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1397 89),Z5140,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2202,Z6130,Z2202,Z2202⟩,⟨Z3037,(R Z7199 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z657,Z4167,Z657,Z657⟩,⟨(R u32 Z1581 32),Z5280,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),Z6348,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3234,(R Z7454 u35 35),Z3234,Z3234⟩⟩,⟨⟨Z922,Z4679,Z922,Z922⟩,⟨(R (R Z1815 u67 67) u97 97),Z5618,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2508 113),(R Z6739 u35 35),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,(R Z7754 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3712,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u119 Z1192 119),Z5022,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2073 112),(R Z5964 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2924 113),(R Z7052 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3878,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5167,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2233,(R Z6174 u74 74),Z2233,Z2233⟩,⟨Z3077,(R (R Z7258 u35 35) u74 74),Z3077,Z3077⟩⟩,⟨⟨Z694,Z4247,Z694,Z694⟩,⟨(R u32 Z1632 32),Z5345,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2389 112),Z6422,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7491,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4757,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1856,Z5696,Z1856,Z1856⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6809 u35 35),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3491,(R (R Z7790 u35 35) u118 118),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3528,Z160,Z160⟩,⟨Z1019,Z4848,Z1019,Z1019⟩,⟨Z1943,Z5749,Z1943,Z1943⟩,⟨Z2674,(R Z6903 u74 74),Z2674,Z2674⟩⟩,⟨⟨Z346,Z3774,Z346,Z346⟩,⟨(R u96 Z1244 96),Z5071,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2135 u97 97),Z6040,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2984,(R Z7132 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z579,Z4027,Z579,Z579⟩,⟨(R Z1516 u85 85),Z5214,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2274 112),Z6238,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3131 u57 57),Z7304,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z746,Z4363,Z746,Z746⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5448,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2436 112),Z6564,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3352,(R Z7552 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3618,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u21 Z1058 21),Z4911,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u119 (R u101 Z2006 101) 119),Z5815,(R u119 (R u101 Z2006 101) 119),(R u119 (R u101 Z2006 101) 119)⟩,⟨Z2750,Z6964,Z2750,Z2750⟩⟩,⟨⟨Z378,Z3842,Z378,Z378⟩,⟨(R u89 Z1338 89),Z5110,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2176,Z6092,Z2176,Z2176⟩,⟨Z3006,(R Z7165 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z632,Z4111,Z632,Z632⟩,⟨(R u96 Z1557 96),Z5259,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2328,Z6296,Z2328,Z2328⟩,⟨Z3179,Z7401,Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4579,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1758,Z5547,Z1758,Z1758⟩,⟨(R u112 Z2478 112),Z6632,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3399,(R Z7618 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3677,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4989,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2044 48),Z5871,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7029 u118 118),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z472,Z3864,Z472,Z472⟩,⟨(R u89 Z1402 89),Z5144,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R Z2211 u35 35),(R Z6135 u35 35),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3046,(R (R Z7206 u35 35) u74 74),Z3046,Z3046⟩⟩,⟨⟨(R Z668 u69 69),Z4183,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1601 96),Z5298,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R Z6368 u35 35),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u119 Z3251 119),(R Z7459 u35 35),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z927,Z4715,Z927,Z927⟩,⟨(R Z1839 u35 35),Z5637,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2551 113),(R Z6751 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3447,Z7767,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3721,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1201,Z5053,Z1201,Z1201⟩,⟨Z2084,Z5990,Z2084,Z2084⟩,⟨(R u113 Z2933 113),Z7067,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z541,Z3882,Z541,Z541⟩,⟨(R u96 Z1450 96),Z5177,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2239,(R Z6182 u74 74),Z2239,Z2239⟩,⟨Z3092,(R (R Z7263 u35 35) u74 74),Z3092,Z3092⟩⟩,⟨⟨Z717,Z4275,Z717,Z717⟩,⟨(R u96 Z1643 96),Z5360,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),Z6440,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3319,Z7524,Z3319,Z3319⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4763,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1860,Z5704,Z1860,Z1860⟩,⟨Z2628,(R Z6849 u35 35),Z2628,Z2628⟩,⟨Z3498,(R Z7818 u118 118),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3510,(R Z7834 u118 118),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z989,Z4775,Z989,Z989⟩,⟨Z1869,Z5714,Z1869,Z1869⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6864 u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z308,Z3759,Z308,Z308⟩,⟨(R u32 Z1216 32),Z5060,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2110,Z6004,Z2110,Z2110⟩,⟨Z2946,(R Z7086 u35 35),Z2946,Z2946⟩⟩,⟨⟨Z550,Z3975,Z550,Z550⟩,⟨(R u96 Z1458 96),Z5186,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),(R (R Z6200 u35 35) u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3104,(R Z7276 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z724,Z4315,Z724,Z724⟩,⟨(R u96 Z1648 96),Z5370,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R Z6534 u35 35),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3325,Z7530,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z179,Z3564,Z179,Z179⟩,⟨Z1029,Z4863,Z1029,Z1029⟩,⟨(R u101 Z1954 101),Z5776,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2679,Z6936,Z2679,Z2679⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3813,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5077,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2146,Z6050,Z2146,Z2146⟩,⟨Z2990,(R (R Z7140 u35 35) u118 118),Z2990,Z2990⟩⟩,⟨⟨(R Z612 u74 74),Z4047,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1523 32),Z5230,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),(R Z6258 u35 35),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3154,(R Z7353 u35 35),Z3154,Z3154⟩⟩,⟨⟨Z768,Z4399,Z768,Z768⟩,⟨(R (R Z1735 u2 2) u50 50),Z5480,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2461 48),(R Z6576 u35 35),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3378,Z7591,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3635,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4927,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u101 Z2016 101),Z5841,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u119 Z2818 119),Z6998,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z401,Z3852,Z401,Z401⟩,⟨(R Z1359 u74 74),Z5124,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2186 u74 74),(R Z6104 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7173 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z4139,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1573 32),Z5264,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u101 Z2336 101),Z6324,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R Z3205 u118 118),Z7416,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z894,Z4619,Z894,Z894⟩,⟨(R Z1763 u97 97),Z5583,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2483 112),Z6664,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3424,(R Z7738 u35 35),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z287,Z3697,Z287,Z287⟩,⟨Z1148,Z5012,Z1148,Z1148⟩,⟨(R u112 Z2058 112),(R Z5934 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2864 u55 55),(R Z7040 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3871,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5151,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2224,(R Z6150 u118 118),Z2224,Z2224⟩,⟨Z3051,(R Z7220 u74 74),Z3051,Z3051⟩⟩,⟨⟨Z677,Z4211,Z677,Z677⟩,⟨(R u96 Z1606 96),Z5309,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),Z6392,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3264,Z7472,Z3264,Z3264⟩⟩,⟨⟨(R Z933 u81 81),Z4736,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1845,Z5669,Z1845,Z1845⟩,⟨(R Z2574 u118 118),Z6786,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3456,(R Z7780 u35 35),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3517,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1001,Z4796,Z1001,Z1001⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5733,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2666,(R Z6875 u118 118),Z2666,Z2666⟩⟩,⟨⟨Z320,Z3763,Z320,Z320⟩,⟨(R u96 Z1229 96),Z5064,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2121,Z6020,Z2121,Z2121⟩,⟨Z2965,Z7094,Z2965,Z2965⟩⟩,⟨⟨(R Z560 u67 67),Z3995,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1482,Z5192,Z1482,Z1482⟩,⟨(R u48 Z2254 48),(R Z6212 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3113,(R (R Z7285 u74 74) u118 118),Z3113,Z3113⟩⟩,⟨⟨Z738,Z4335,Z738,Z738⟩,⟨(R u96 Z1652 96),Z5389,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z6544,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3331,(R Z7536 u35 35),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z183,Z3589,Z183,Z183⟩,⟨Z1038,Z4869,Z1038,Z1038⟩,⟨Z1963,Z5786,Z1963,Z1963⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6944,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z357,Z3823,Z357,Z357⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5088,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2157,(R Z6068 u35 35),Z2157,Z2157⟩,⟨Z2994,Z7152,Z2994,Z2994⟩⟩,⟨⟨Z618,Z4067,Z618,Z618⟩,⟨(R u32 Z1534 32),Z5242,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,Z6272,Z2302,Z2302⟩,⟨Z3158,(R (R Z7365 u35 35) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z774,Z4443,Z774,Z774⟩,⟨Z1750,Z5508,Z1750,Z1750⟩,⟨(R u48 Z2471 48),(R (R Z6584 u35 35) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3386,(R Z7599 u35 35),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z247,Z3652,Z247,Z247⟩,⟨(R u21 Z1103 21),Z4942,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u119 Z2022 119),Z5859,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2823 119),(R Z7006 u35 35),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u65 Z443 65),Z3856,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 Z1388 89),Z5133,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2193,Z6114,Z2193,Z2193⟩,⟨Z3032,(R (R Z7193 u35 35) u74 74),Z3032,Z3032⟩⟩,⟨⟨Z647,Z4155,Z647,Z647⟩,⟨(R u32 Z1578 32),Z5271,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,Z6338,Z2344,Z2344⟩,⟨Z3211,Z7447,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4647,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1812 u97 97),Z5597,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u49 Z2500 49),(R Z6686 u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3433,Z7751,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z291,Z3706,Z291,Z291⟩,⟨(R u119 Z1181 119),Z5017,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2067 112),Z5958,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2876 119),(R Z7047 u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,⟨(R u32 Z1430 32),Z5160,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,Z6166,Z2229,Z2229⟩,⟨Z3056,(R (R Z7248 u35 35) u74 74),Z3056,Z3056⟩⟩,⟨⟨Z689,Z4231,Z689,Z689⟩,⟨(R u32 Z1628 32),Z5336,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),Z6410,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7480 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4746,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1852,Z5692,Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6796,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,(R Z7786 u35 35),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3524,Z141,Z141⟩,⟨Z1016,Z4828,Z1016,Z1016⟩,⟨Z1924,Z5745,Z1924,Z1924⟩,⟨Z2671,Z6894,Z2671,Z2671⟩⟩,⟨⟨Z334,Z3769,Z334,Z334⟩,⟨(R u96 Z1238 96),Z5068,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2131 u97 97),(R Z6034 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7128 u35 35),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z4015,Z565,Z565⟩,⟨(R u89 Z1499 89),Z5205,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2261 48),(R Z6228 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,Z7297,Z3121,Z3121⟩⟩,⟨⟨Z742,Z4351,Z742,Z742⟩,⟨(R u96 Z1656 96),Z5416,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),(R Z6552 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3339,(R Z7547 u118 118),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z187,Z3615,Z187,Z187⟩,⟨(R u21 Z1045 21),Z4903,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R (R Z2000 u35 35) u37 37) u55 55),Z5801,(R (R (R Z2000 u35 35) u37 37) u55 55),(R (R (R Z2000 u35 35) u37 37) u55 55)⟩,⟨Z2744,Z6956,Z2744,Z2744⟩⟩,⟨⟨Z372,Z3830,Z372,Z372⟩,⟨Z1333,Z5104,Z1333,Z1333⟩,⟨Z2167,Z6080,Z2167,Z2167⟩,⟨Z2998,(R Z7158 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z626,Z4095,Z626,Z626⟩,⟨(R u96 Z1548 96),Z5253,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2317 u37 37),Z6288,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3167,Z7381,Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4559,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1755,Z5537,Z1755,Z1755⟩,⟨(R u112 Z2475 112),(R Z6596 u35 35),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3394,(R Z7604 u35 35),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z267,Z3660,Z267,Z267⟩,⟨Z1133,Z4981,Z1133,Z1133⟩,⟨(R u48 Z2038 48),Z5868,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2833 119),(R Z7022 u118 118),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u89 Z1399 89),Z5141,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2205,Z6132,Z2205,Z2205⟩,⟨Z3041,(R Z7200 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z660,Z4171,Z660,Z660⟩,⟨(R u32 Z1582 32),Z5284,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z6350,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3235 u55 55),(R Z7455 u35 35),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z923,Z4687,Z923,Z923⟩,⟨(R (R Z1817 u67 67) u97 97),Z5624,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2512 113),Z6741,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3439,Z7758,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3715,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u119 Z1193 119),Z5028,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2074 112),Z5966,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2927 113),(R Z7059 u35 35),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3879,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5173,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,(R Z6176 u74 74),Z2236,Z2236⟩,⟨Z3078,(R (R Z7259 u35 35) u74 74),Z3078,Z3078⟩⟩,⟨⟨Z695,Z4251,Z695,Z695⟩,⟨(R u32 Z1633 32),Z5353,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2390 112),Z6424,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7492 u35 35),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z967,Z4758,Z967,Z967⟩,⟨Z1857,Z5697,Z1857,Z1857⟩,⟨(R u113 Z2615 113),(R Z6839 u35 35),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3493,(R Z7794 u35 35),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3531,Z161,Z161⟩,⟨Z1021,Z4849,Z1021,Z1021⟩,⟨(R Z1946 u37 37),Z5752,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2675,(R Z6907 u74 74),Z2675,Z2675⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3793,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1245 96),Z5072,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,Z6042,Z2136,Z2136⟩,⟨Z2985,Z7134,Z2985,Z2985⟩⟩,⟨⟨Z588,Z4031,Z588,Z588⟩,⟨Z1519,Z5217,Z1519,Z1519⟩,⟨(R u112 Z2275 112),Z6240,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3141,Z7305,Z3141,Z3141⟩⟩,⟨⟨Z747,Z4367,Z747,Z747⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5453,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2437 112),Z6566,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3359,(R Z7558 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3619,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4916,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u101 Z2007 101),Z5816,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2754,(R Z6966 u118 118),Z2754,Z2754⟩⟩,⟨⟨Z379,Z3847,Z379,Z379⟩,⟨(R u89 Z1340 89),Z5116,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2179,Z6094,Z2179,Z2179⟩,⟨Z3009,(R Z7166 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z633,Z4115,Z633,Z633⟩,⟨(R u96 Z1558 96),Z5260,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u101 Z2329 101),Z6310,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3181,(R Z7402 u35 35),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4583,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1759 u97 97),Z5548,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2479 112),(R Z6634 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3412,(R Z7624 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3680,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4992,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u48 Z2045 48),Z5872,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7030 u118 118),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z475,Z3866,Z475,Z475⟩,⟨Z1403,Z5145,Z1403,Z1403⟩,⟨Z2212,(R Z6136 u35 35),Z2212,Z2212⟩,⟨Z3047,(R Z7208 u74 74),Z3047,Z3047⟩⟩,⟨⟨(R Z669 u69 69),Z4187,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1602 96),Z5303,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),Z6374,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u119 Z3252 119),(R Z7460 u35 35),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z929,Z4719,Z929,Z929⟩,⟨(R Z1840 u35 35),Z5649,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2552 113),(R (R Z6755 u35 35) u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3451,Z7768,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z299,Z3724,Z299,Z299⟩,⟨(R u32 Z1203 32),Z5056,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2105 u9 9),Z5992,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7072,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z542,Z3883,Z542,Z542⟩,⟨(R u96 Z1451 96),Z5178,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,(R Z6184 u74 74),Z2240,Z2240⟩,⟨Z3099,(R (R Z7264 u35 35) u74 74),Z3099,Z3099⟩⟩,⟨⟨(R Z719 u74 74),Z4299,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1644 96),Z5362,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z6444,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3320,Z7525,Z3320,Z3320⟩⟩,⟨⟨(R Z984 u81 81),Z4767,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1865,Z5706,Z1865,Z1865⟩,⟨Z2645,(R Z6850 u35 35),Z2645,Z2645⟩,⟨Z3500,Z7821,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34498 ok34498)
