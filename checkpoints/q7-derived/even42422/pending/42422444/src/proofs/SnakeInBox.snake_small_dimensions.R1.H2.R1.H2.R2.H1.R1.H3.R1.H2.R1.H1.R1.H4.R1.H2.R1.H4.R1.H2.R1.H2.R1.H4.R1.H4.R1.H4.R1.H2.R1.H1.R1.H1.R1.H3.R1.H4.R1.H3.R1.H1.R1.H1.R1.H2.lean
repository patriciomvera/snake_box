import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s25706 : Store4 := (node (node (node (node (node (node (lf 1597573) (lf 9150503874056812068880) (lf 1597573) (lf 1597573)) (node (lf 1378133375436881971) (lf 738678859104550926) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 119311307415701) (lf 7748542316153569624078) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727732002875) (lf 9224317903835385970762) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 82209907429036952849072140) (lf 9372026939125384740892) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16845856923) (lf 909818389160312865) (lf 16845856923) (lf 16845856923)) (node (lf 138003407790235) (lf 1044916485195890708) (lf 138003407790235) (lf 138003407790235)) (lf 3457297)) (node (node (lf 1286173) (lf 7822338316140471222316) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 1157560359734657128) (lf 1728707) (lf 1728707)) (node (lf 2105561) (lf 9224480007033692536858) (lf 2105561) (lf 2105561)) (lf 3195211)) (node (node (lf 10920940896786848227366) (lf 9150566947541339553850) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 61028197556295) (lf 7231790287708884205582) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735727) (lf 8781596026274342125606) (lf 140203907735727) (lf 140203907735727)) (lf 3219847))) (node (node (node (lf 11342585989) (lf 6641539521041959993372) (lf 11342585989) (lf 11342585989)) (node (lf 1499191) (lf 1157516373631746068) (lf 1499191) (lf 1499191)) (node (lf 135804653068499) (lf 6051225691885624573972) (lf 135804653068499) (lf 135804653068499)) (lf 1135045111048782010)) (node (node (lf 86321931657349) (lf 7896044219945569435678) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685058205) (lf 10805100594) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 747682205236772890) (lf 8389369885) (lf 8389369885)) (lf 3391773)) (node (node (lf 8117414157133615890572) (lf 8043618184630142189620) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8412670170696942895236) (lf 639588120685297676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 9076680879959936892964) (lf 1908841) (lf 1908841)) (lf 3359063)) (node (node (lf 1523886) (lf 9372062992111659581512) (lf 1523886) (lf 1523886)) (node (lf 1071971074416656526) (lf 8781343811501069385742) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16846348531) (lf 115454224416818) (lf 16846348531) (lf 16846348531)) (lf 981891931351760920))) (node (node (node (lf 42334217707533) (lf 9297933718055750565916) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974287311014) (lf 141297579343898) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384981) (lf 7231871355800711905300) (lf 14564384981) (lf 14564384981)) (lf 9445881521099734106334)) (node (node (lf 12215107736) (lf 9371927861033094037534) (lf 12215107736) (lf 12215107736)) (node (lf 12819292335) (lf 111055641034785) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 1125984577425653786) (lf 8523604047) (lf 8523604047)) (lf 3391789)) (node (node (lf 270361) (lf 9297996782744185028662) (lf 270361) (lf 270361)) (node (lf 15638143177) (lf 738667308058443788) (lf 15638143177) (lf 15638143177)) (node (lf 1080992018976014504) (lf 9224443983734231646244) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342691)) (node (node (lf 11879702695) (lf 9150666037728258162766) (lf 11879702695) (lf 11879702695)) (node (lf 14027448465) (lf 7231871352502177021966) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 107759924723780) (lf 69826975031351) (lf 69826975031351)) (lf 963877534855512118))) (node (node (node (lf 2080514063) (lf 7600896313666168111132) (lf 2080514063) (lf 2080514063)) (node (lf 16711622837) (lf 1107974029354909722) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694811) (lf 882786895523250196) (lf 67626072694811) (lf 67626072694811)) (lf 3252619)) (node (node (lf 32437673631771) (lf 9298077839840896450600) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564849) (lf 141304022384710) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 8560199061995336056858) (lf 761945) (lf 761945)) (lf 3408193)) (node (node (lf 1026919682631049348) (lf 9372062982216054931510) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388921869) (lf 76973598982156) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554573095084) (lf 9076680881059448520742) (lf 138554573095084) (lf 138554573095084)) (lf 3539313)) (node (node (lf 7583703085) (lf 9372063014101892137072) (lf 7583703085) (lf 7583703085)) (node (lf 1089988771796639938) (lf 1107963581577969678) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1144050661371592886) (lf 1044950569250865222) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 1144046259834699888)))) (node (node (node (node (lf 1351813) (lf 5829873772398985314328) (lf 1351813) (lf 1351813)) (node (lf 1482805) (lf 88520216068110) (lf 1482805) (lf 1482805)) (node (lf 990910679573217428) (lf 9224281842053018107918) (lf 990910679573217428) (lf 990910679573217428)) (lf 13946306041455445753914)) (node (node (lf 14026940559) (lf 6862963501421172195358) (lf 14026940559) (lf 14026940559)) (node (lf 4094124061) (lf 945847192018108454) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029609626) (lf 6125057707475405668378) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277077)) (node (node (lf 33537051025421) (lf 9371765740242601426990) (lf 33537051025421) (lf 33537051025421)) (node (lf 178125984563269) (lf 1157562559160598638) (lf 178125984563269) (lf 178125984563269)) (node (lf 9445732885817342951584) (lf 7453232293481722200100) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342667)) (node (node (lf 11879653543) (lf 9298239979323086733370) (lf 11879653543) (lf 11879653543)) (node (lf 61029271330887) (lf 8559955861018387841038) (lf 61029271330887) (lf 61029271330887)) (node (lf 139654084812974) (lf 8781695105466144456742) (lf 139654084812974) (lf 139654084812974)) (lf 3375485))) (node (node (node (lf 11342651537) (lf 7600770212876601507868) (lf 11342651537) (lf 11342651537)) (node (lf 34638307680295) (lf 81372518072340) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621101266) (lf 7453178241490100633620) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 14020102025499227422780)) (node (node (lf 117108525670533) (lf 9297996769550045495326) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341815) (lf 141302814277682) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 8781397861293667696666) (lf 14832853149) (lf 14832853149)) (lf 3408159)) (node (node (lf 52231030431771) (lf 8855364995867386429492) (lf 52231030431771) (lf 52231030431771)) (node (lf 5839069255) (lf 666609714020384780) (lf 5839069255) (lf 5839069255)) (node (lf 66527500509225) (lf 1071946878650204196) (lf 66527500509225) (lf 66527500509225)) (lf 3375457)) (node (node (lf 11068316686594672459788) (lf 9150539935839179931724) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465229) (lf 6125057700878335901710) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 135247849635890) (lf 68727597867093) (lf 68727597867093)) (lf 878304192522305566))) (node (node (node (lf 95118293082253) (lf 7379508363183486566428) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639543) (lf 909815645750247450) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 8560036929110215540756) (lf 16711885013) (lf 16711885013)) (lf 9445881518900173848766)) (node (node (lf 14362787998) (lf 7822230227550390878248) (lf 14362787998) (lf 14362787998)) (node (lf 17114325167) (lf 115454224416801) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 8781532969282489057306) (lf 14967070927) (lf 14967070927)) (lf 3162419)) (node (node (lf 1319065) (lf 9371873831031705026614) (lf 1319065) (lf 1319065)) (node (lf 58829979623499) (lf 747674507313201164) (lf 58829979623499) (lf 58829979623499)) (node (lf 8255266891) (lf 945847186716246054) (lf 8255266891) (lf 8255266891)) (lf 3506539)) (node (node (lf 11745419407) (lf 9150548947436481200212) (lf 11745419407) (lf 11745419407)) (node (lf 14027399313) (lf 8560036925811680657422) (lf 14027399313) (lf 14027399313)) (node (lf 136905775538391) (lf 909834884653596740) (lf 136905775538391) (lf 136905775538391)) (lf 981894683016511560))) (node (node (node (lf 3154370575) (lf 9150422815860589019164) (lf 3154370575) (lf 3154370575)) (node (lf 9150418326558640242840) (lf 141298250432548) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138003542139091) (lf 945837291111759892) (lf 138003542139091) (lf 138003542139091)) (lf 3416479)) (node (node (lf 1270046982769180699) (lf 9150512894450206359592) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1548465) (lf 1157555959674814538) (lf 1548465) (lf 1548465)) (node (lf 663585) (lf 8781596019677272358938) (lf 663585) (lf 663585)) (lf 3522881)) (node (node (lf 1324087980348211239) (lf 9150485882748046737466) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 51132458639373) (lf 909804095509413900) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 1044926379994955814) (lf 1957999) (lf 1957999)) (lf 3342709)) (node (node (lf 11879702701) (lf 88521021857818) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158341) (lf 7748515294555805351950) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 1126015363751493702) (lf 66528306077753) (lf 66528306077753)) (lf 6862891436130552741904)))) (node (node (node (node (lf 13221601413) (lf 8043492068447412797464) (lf 13221601413) (lf 13221601413)) (node (lf 33538661720085) (lf 1157552657113350158) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 9076743918260092289038) (lf 1761367) (lf 1761367)) (lf 139105067229403)) (node (node (lf 1220629) (lf 6862999530218191224862) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 1157555957258895398) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 7748371185964799000602) (lf 6241869901) (lf 6241869901)) (lf 3424537)) (node (node (lf 86322065875085) (lf 8855364992568851546158) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840344261) (lf 6051171644292049518604) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 747687705881919524) (lf 1990851) (lf 1990851)) (lf 3539277)) (node (node (lf 12416524453) (lf 9150512912042392404040) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 9224038647673139658766) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 1071947978564812838) (lf 1974385) (lf 1974385)) (lf 3473789))) (node (node (node (lf 92369178460292) (lf 9150296715071022415900) (lf 92369178460292) (lf 92369178460292)) (node (lf 11437512784544570728486) (lf 141297177231380) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8120901719) (lf 7231862348601457147924) (lf 8120901719) (lf 8120901719)) (lf 1153060609606779068)) (node (node (lf 954848893111279748) (lf 7822338308443889827870) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 4228309023) (lf 107756837699617) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 882790193923768346) (lf 16980353229) (lf 16980353229)) (lf 3260709)) (node (node (lf 12819095707) (lf 7896161325630509187124) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 666609718449569804) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361843598065704) (lf 7748542328248197529636) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3490145)) (node (node (lf 11611185293) (lf 8855401038958056620110) (lf 11611185293) (lf 11611185293)) (node (lf 7583965261) (lf 7453223274187839537166) (lf 7583965261) (lf 7583965261)) (node (lf 1675407239156768852) (lf 1126010965704917042) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 954870334929666092))) (node (node (node (lf 112711552835717) (lf 7896017197248293535772) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639529) (lf 1044923634571608090) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 9224119715764967358484) (lf 1794139) (lf 1794139)) (lf 1056889)) (node (node (lf 1261056277933719577) (lf 7600896320263237877800) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 499769) (lf 141302814277702) (lf 499769) (lf 499769)) (node (lf 17114587351) (lf 909811792090808346) (lf 17114587351) (lf 17114587351)) (lf 3309875)) (node (node (lf 1315079681447624741) (lf 9371909859828724056118) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1486246157188972619) (lf 7748380185467472363532) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16980517069) (lf 1107976775717503014) (lf 16980517069) (lf 16980517069)) (lf 3285391)) (node (node (lf 16040452239) (lf 9298140915524447191126) (lf 16040452239) (lf 16040452239)) (node (lf 185823237144659) (lf 9224119712466432475150) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775308983) (lf 9224444001326417690692) (lf 136905775308983) (lf 136905775308983)) (lf 1135020368882270286))) (node (node (node (lf 113811198828687) (lf 8043699236229295472668) (lf 113811198828687) (lf 113811198828687)) (node (lf 67624193450011) (lf 1157540563961659428) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356819) (lf 1107966880113016852) (lf 138003676356819) (lf 138003676356819)) (lf 3547567)) (node (node (lf 120407194837147) (lf 9298113868637915480104) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515681) (lf 1157552661676752978) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 1044919783730774042) (lf 1827025) (lf 1827025)) (lf 3260741)) (node (node (lf 12215189671) (lf 9150512904345811009594) (lf 12215189671) (lf 12215189671)) (node (lf 13758980293) (lf 76973599145996) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574767) (lf 1125991174495584294) (lf 69826572574767) (lf 69826572574767)) (lf 3309943)) (node (node (lf 11879686313) (lf 747674506507853836) (lf 11879686313) (lf 11879686313)) (node (lf 64327672045637) (lf 9224254820455253835790) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775325369) (lf 1126027458379579462) (lf 136905775325369) (lf 136905775325369)) (lf 6862900443329807499280)))) (node (node (node (node (lf 319503) (lf 9372026936926361485336) (lf 319503) (lf 319503)) (node (lf 103366442524820) (lf 1157560353694859278) (lf 103366442524820) (lf 103366442524820)) (node (lf 12618104422856315822150) (lf 9076842997451894620174) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 138005018534075)) (node (node (lf 1243022086335823893) (lf 7379535385880762466334) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685107373) (lf 1107976776456257574) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 9076536759274302636058) (lf 8389369941) (lf 8389369941)) (lf 3162395)) (node (node (lf 6936696433977169445004) (lf 7379517383576880857140) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111747289221) (lf 639588117598289932) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 882795691616272420) (lf 15638241445) (lf 15638241445)) (lf 3277139)) (node (node (lf 12550791341) (lf 8855401035659521736776) (lf 12550791341) (lf 12550791341)) (node (lf 131405532717199) (lf 7231817309306648477710) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194321) (lf 1125991174495961126) (lf 16175194321) (lf 16175194321)) (lf 3383707))) (node (node (node (lf 109962438312080) (lf 8043537106642709839900) (lf 109962438312080) (lf 109962438312080)) (node (lf 12819292327) (lf 747686059164614682) (lf 12819292327) (lf 12819292327)) (node (lf 5973385241) (lf 8781388850795878055956) (lf 5973385241) (lf 5973385241)) (lf 115457138711704186097745982)) (node (node (lf 12282224793) (lf 8043744273325080887326) (lf 12282224793) (lf 12282224793)) (node (lf 12819325111) (lf 1157552660737228868) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 1044919782925025306) (lf 8523604059) (lf 8523604059)) (lf 3260711)) (node (node (lf 8191210140627843104910) (lf 9298122882434240004148) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027399365) (lf 693631313126834188) (lf 14027399365) (lf 14027399365)) (node (lf 132506789159081) (lf 9224281854147646013476) (lf 132506789159081) (lf 132506789159081)) (lf 3195235)) (node (node (lf 1417357) (lf 8855419053356566134862) (lf 1417357) (lf 1417357)) (node (lf 7583965201) (lf 738668411999256590) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 909834881834991684) (lf 2023543) (lf 2023543)) (lf 954870335466537012))) (node (node (node (lf 918828891648401540) (lf 8043600157037493141532) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416639129) (lf 1071941382367461402) (lf 12416639129) (lf 12416639129)) (node (lf 67626341195851) (lf 945837291111596052) (lf 67626341195851) (lf 67626341195851)) (lf 2105593)) (node (node (lf 1515673) (lf 7600959370658021179432) (lf 1515673) (lf 1515673)) (node (lf 1056817) (lf 17247928390) (lf 1056817) (lf 1056817)) (node (lf 17114587295) (lf 84670180540442) (lf 17114587295) (lf 17114587295)) (lf 3359035)) (node (node (lf 99517413531813) (lf 9150666024534118629430) (lf 99517413531813) (lf 99517413531813)) (node (lf 119860459299010) (lf 9076545758776975998988) (lf 119860459299010) (lf 119860459299010)) (node (lf 16980418733) (lf 7748515307749944885286) (lf 16980418733) (lf 16980418733)) (lf 3441009)) (node (node (lf 8781505959783715618958) (lf 9372062999808240975958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 133605092925651) (lf 945833992576712718) (lf 133605092925651) (lf 133605092925651)) (node (lf 140204310192311) (lf 1071967769371164742) (lf 140204310192311) (lf 140204310192311)) (lf 1080983770423492698))) (node (node (node (lf 927837191354318991) (lf 8855419025868775440412) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16845873339) (lf 1157560355171254308) (lf 16845873339) (lf 16845873339)) (node (lf 138003676356763) (lf 9224281845351552991252) (lf 138003676356763) (lf 138003676356763)) (lf 3293453)) (node (node (lf 119857371906203) (lf 9372026945722454507560) (lf 119857371906203) (lf 119857371906203)) (node (lf 2105505) (lf 1157562557281550418) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 9076870025646728658970) (lf 1810641) (lf 1810641)) (lf 3293511)) (node (node (lf 31338833174565) (lf 8043744288718243676218) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027432077) (lf 5682263785514463297550) (lf 14027432077) (lf 14027432077)) (node (lf 13503584177088541573166) (lf 909818391979180070) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3473785)) (node (node (lf 16174686377) (lf 88520082227212) (lf 16174686377) (lf 16174686377)) (node (lf 119311307530437) (lf 1071934784022298638) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058409375531192) (lf 135247850012742) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 9371765723749927010320))))) (node (node (node (node (node (lf 1589380) (lf 8043708236831480463376) (lf 1589380) (lf 1589380)) (node (lf 168228903354419) (lf 1157516373229092878) (lf 168228903354419) (lf 168228903354419)) (node (lf 121510330671253) (lf 8560199055398266290190) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727731871803) (lf 9224480033421971603530) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10035389090458612408334) (lf 9372080982320913285148) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1126004373065261210) (lf 909818392851595302) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029675210) (lf 9224416953340374351892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490065)) (node (node (lf 15944730714125) (lf 9150503889449974857772) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1157562558757945448) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 747687701452734500) (lf 1777825) (lf 1777825)) (lf 3244363)) (node (node (lf 10920940896786848227364) (lf 9298140900131284402234) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 43435743043599) (lf 666610814874189838) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507191861423) (lf 945847188998209574) (lf 132507191861423) (lf 132507191861423)) (lf 3244411))) (node (node (node (lf 11342651525) (lf 6862900449926877265948) (lf 11342651525) (lf 11342651525)) (node (lf 31339772796967) (lf 141297176690708) (lf 31339772796967) (lf 31339772796967)) (node (lf 14967038163) (lf 6125012668180596998164) (lf 14967038163) (lf 14967038163)) (lf 1144052310303523002)) (node (node (lf 99516339658901) (lf 8043618172535514284062) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091061) (lf 17247551538) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 7453232287984164061210) (lf 14832853205) (lf 14832853205)) (lf 3473693)) (node (node (lf 1302559) (lf 9150422829054728552500) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 9224011624975863758860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642313) (lf 9224254832549881741348) (lf 66528037642313) (lf 66528037642313)) (lf 3424599)) (node (node (lf 1417261) (lf 9372081006510169096264) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 693632415725469710) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880275) (lf 127550328717362) (lf 16577880275) (lf 16577880275)) (lf 878288799225069596))) (node (node (node (lf 42334217805837) (lf 6862972507520915324956) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515577) (lf 882794047985975322) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 747678906701889556) (lf 14564384969) (lf 14564384969)) (lf 9445881521099734106302)) (node (node (lf 14362591384) (lf 9372026940224896368670) (lf 14362591384) (lf 14362591384)) (node (lf 12819292319) (lf 111061479538758) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 882790194058133530) (lf 6375989279) (lf 6375989279)) (lf 3457325)) (node (node (lf 270353) (lf 9371846809433940754486) (lf 270353) (lf 270353)) (node (lf 1044953874766045380) (lf 738667309400621068) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1117020815994978472) (lf 882796790993535014) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3178857)) (node (node (lf 11879702671) (lf 9298239990318203011150) (lf 11879702671) (lf 11879702671)) (node (lf 14027432137) (lf 747675608167006222) (lf 14027432137) (lf 14027432137)) (node (lf 1684412239320891446) (lf 1107993268392083524) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 981891933365026870))) (node (node (node (lf 25840603766799) (lf 7822257242551085383708) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 1157560354500165658) (lf 12416524441) (lf 12416524441)) (node (lf 67626072629275) (lf 7453367392674450538516) (lf 67626072629275) (lf 67626072629275)) (lf 3285391)) (node (node (lf 50029859676187) (lf 7896134297435675148328) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564833) (lf 1157540566511796298) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 909811794909413402) (lf 761937) (lf 761937)) (lf 3440961)) (node (node (lf 1368103) (lf 9372080996614564446262) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1125976880844259340) (lf 42336231399437) (lf 42336231399437)) (node (lf 131956697825452) (lf 9224254833649393369126) (lf 131956697825452) (lf 131956697825452)) (lf 3178869)) (node (node (lf 3288670225) (lf 9372081028500401651824) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970819895490) (lf 1125977980355887118) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1144050111280234678) (lf 1071972167417741382) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 1144050657881211000)))) (node (node (node (node (lf 1613957) (lf 6862891440528599253016) (lf 1613957) (lf 1613957)) (node (lf 29140480991253) (lf 141296774201358) (lf 29140480991253) (lf 29140480991253)) (node (lf 972894631594852500) (lf 8560235084195285319694) (lf 972894631594852500) (lf 972894631594852500)) (lf 13946297033705294348346)) (node (node (lf 11879456909) (lf 8043555122140730982430) (lf 11879456909) (lf 11879456909)) (node (lf 8389107771) (lf 945847189870624806) (lf 8389107771) (lf 8389107771)) (node (lf 9224362949183415074970) (lf 7231862351899992031258) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293461)) (node (node (lf 51129237069837) (lf 8043618181331607306286) (lf 51129237069837) (lf 51129237069837)) (node (lf 178126521434181) (lf 141303753916532) (lf 178126521434181) (lf 178126521434181)) (node (lf 2900074) (lf 7748380198661611896868) (lf 2900074) (lf 2900074)) (lf 3391821)) (node (node (lf 12416524455) (lf 9372062984415078187066) (lf 12416524455) (lf 12416524455)) (node (lf 61028197523471) (lf 8781316789903305113614) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436039342) (lf 1044926380800540710) (lf 131957436039342) (lf 131957436039342)) (lf 3391869))) (node (node (node (lf 13490135185) (lf 7822131141761518780444) (lf 13490135185) (lf 13490135185)) (node (lf 65425170161715) (lf 141297176854548) (lf 65425170161715) (lf 65425170161715)) (node (lf 1777753) (lf 8559982885914686996500) (lf 1777753) (lf 1777753)) (lf 14020102025498824769596)) (node (node (lf 117110136348821) (lf 9371783745845017919518) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228341807) (lf 141303216980018) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 747682208323780634) (lf 14832804045) (lf 14832804045)) (lf 3490079)) (node (node (lf 86441664369572614550798350) (lf 9150512901047276126260) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5839118407) (lf 666609715362562060) (lf 5839118407) (lf 5839118407)) (node (lf 1621361844068098120) (lf 90167738679332) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3408225)) (node (node (lf 11879686309) (lf 9150539936938691559502) (lf 11879686309) (lf 11879686309)) (node (lf 5436465225) (lf 738668407570071566) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 137447141326898) (lf 68727597867061) (lf 68727597867061)) (lf 981891931754414110))) (node (node (node (lf 112711552868493) (lf 7527082315773431414812) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639449) (lf 1157536165243994138) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 8781397857995132813332) (lf 16711885001) (lf 16711885001)) (lf 2105473)) (node (node (lf 1253401) (lf 9150404808059149271080) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 115459526115398) (lf 516157) (lf 516157)) (node (lf 17114587355) (lf 882790197145141274) (lf 17114587355) (lf 17114587355)) (lf 3195187)) (node (node (lf 1319057) (lf 9371900852629469298742) (lf 1319057) (lf 1319057)) (node (lf 58829979639883) (lf 7231871351402665394188) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630370142700265546) (lf 1044926379994791974) (lf 1630370142700265546) (lf 1630370142700265546)) (lf 3211631)) (node (node (lf 16040452263) (lf 9372026969911710318676) (lf 16040452263) (lf 16040452263)) (node (lf 16174948497) (lf 8781397854696597929998) (lf 16174948497) (lf 16174948497)) (node (lf 136905775538359) (lf 9076707919149887209540) (lf 136905775538359) (lf 136905775538359)) (lf 1144024269602144328))) (node (node (node (lf 5301854223) (lf 9297996768450533867548) (lf 5301854223) (lf 5301854223)) (node (lf 1531963) (lf 1157532867380150308) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 1044916484390305812) (lf 138003542139083) (lf 138003542139083)) (lf 3449251)) (node (node (lf 1270064574955225115) (lf 9298086847040151207976) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1548449) (lf 141300801110090) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 945840591928442906) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3547567)) (node (node (lf 100617059377319) (lf 7822338323837052616762) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249052440094493458444) (lf 945832893065248780) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574827) (lf 1071947978161831974) (lf 69826572574827) (lf 69826572574827)) (lf 3211639)) (node (node (lf 11879702697) (lf 10805583988) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 8781532962685419290638) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445145505848) (lf 1071984262045827142) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7822122127965194256400)))) (node (node (node (node (lf 11074183301) (lf 9371765728147973521432) (lf 11074183301) (lf 11074183301)) (node (lf 64324987297813) (lf 1157555955648282638) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 9224317870850037137422) (lf 65426781003847) (lf 65426781003847)) (lf 139105067229371)) (node (node (lf 29139004497941) (lf 8043591150937750011934) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107757) (lf 91270270582822) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 8560027925209495666714) (lf 8389369947) (lf 8389369947)) (lf 3473689)) (node (node (lf 121506572230805) (lf 9150512897748741242926) (lf 121506572230805) (lf 121506572230805)) (node (lf 112713432342661) (lf 6124958620587021942796) (lf 112713432342661) (lf 112713432342661)) (node (lf 16242213058) (lf 9224119724561060380708) (lf 16242213058) (lf 16242213058)) (lf 3162451)) (node (node (lf 15637749925) (lf 9298086864632337252424) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967695) (lf 6051225688587089690638) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380161132323012656) (lf 9076870032243798425638) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3506557))) (node (node (node (lf 109961364504708) (lf 9297870667660967264284) (lf 109961364504708) (lf 109961364504708)) (node (lf 12416639143) (lf 1157560354097512468) (lf 12416639143) (lf 12416639143)) (node (lf 5973401625) (lf 738671707447132180) (lf 5973401625) (lf 5973401625)) (lf 2089087)) (node (node (lf 954862087519273109) (lf 8043699237328807100446) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243487) (lf 107760797139012) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 84667093368858) (lf 14832738461) (lf 14832738461)) (lf 3309861)) (node (node (lf 122606218076303) (lf 8043735278220454035508) (lf 122606218076303) (lf 122606218076303)) (node (lf 57729259987013) (lf 6051225687487578062860) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899561) (lf 8781559996377811468324) (lf 136904835899561) (lf 136904835899561)) (lf 3514795)) (node (node (lf 1417381) (lf 9150548944137946316878) (lf 1417381) (lf 1417381)) (node (lf 5436448785) (lf 7748371179367729233934) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768820) (lf 1126015363751493682) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 981891932693938220))) (node (node (node (lf 112711552966797) (lf 8043591149838238384156) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639513) (lf 1157552657918656538) (lf 8120639513) (lf 8120639513)) (node (lf 51133398278219) (lf 882786895388885012) (lf 51133398278219) (lf 51133398278219)) (lf 1056881)) (node (node (lf 10330573028833030774804) (lf 8043618178033072422952) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 499761) (lf 130852689133638) (lf 499761) (lf 499761)) (node (lf 14967038111) (lf 945840589646643226) (lf 14967038111) (lf 14967038111)) (lf 3326259)) (node (node (lf 160531650773029) (lf 9150566945342316298294) (lf 160531650773029) (lf 160531650773029)) (node (lf 120410416455883) (lf 8560036924712169029644) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980517037) (lf 1125991174495420454) (lf 16980517037) (lf 16980517037)) (lf 3309935)) (node (node (lf 131404458746023) (lf 9371927891819419615318) (lf 131404458746023) (lf 131404458746023)) (node (lf 185823505580115) (lf 882783596854001678) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204310421719) (lf 9224480030123436720196) (lf 140204310421719) (lf 140204310421719)) (lf 1144027568137027662))) (node (node (node (lf 95668115996815) (lf 9150503880653881835548) (lf 95668115996815) (lf 95668115996815)) (node (lf 67623924949019) (lf 1157552658589745188) (lf 67623924949019) (lf 67623924949019)) (node (lf 122610245066907) (lf 1125981278890934292) (lf 122610245066907) (lf 122610245066907)) (lf 3178765)) (node (node (lf 120409073885339) (lf 9371909852132142661672) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105529) (lf 1157555960211685458) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 9076843004048964386842) (lf 2105567) (lf 2105567)) (lf 3293509)) (node (node (lf 12215238823) (lf 9298086856935755857978) (lf 12215238823) (lf 12215238823)) (node (lf 14832738507) (lf 1107962482066505740) (lf 14832738507) (lf 14832738507)) (node (lf 62129856700463) (lf 7748542329347709157414) (lf 62129856700463) (lf 62129856700463)) (lf 3408249)) (node (node (lf 11879686289) (lf 747674512614801420) (lf 11879686289) (lf 11879686289)) (node (lf 64327135043605) (lf 909805195021041678) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315186360) (lf 130849669234758) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 8043492064049366286352)))) (node (node (node (node (lf 581647) (lf 6198817663272125448220) (lf 581647) (lf 581647)) (node (lf 101167217803412) (lf 1157562552718147598) (lf 101167217803412) (lf 101167217803412)) (node (lf 135804250415315) (lf 1071934784425279502) (lf 135804250415315) (lf 135804250415315)) (lf 1144052860663513306)) (node (node (lf 1243039678521868309) (lf 7527109338470707314718) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12685107357) (lf 1157560355305472038) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 9224110711864247484442) (lf 6241820701) (lf 6241820701)) (lf 3244315)) (node (node (lf 8117288054694580748428) (lf 9371765743541136310324) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8412670172896167502018) (lf 7748272099076415275020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876165) (lf 7453367401470543560740) (lf 1876165) (lf 1876165)) (lf 3293523)) (node (node (lf 12483674284) (lf 9371909869724328706120) (lf 12483674284) (lf 12483674284)) (node (lf 131406606491791) (lf 693632412638461966) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175145169) (lf 9224480013630762303526) (lf 16175145169) (lf 16175145169)) (lf 3473791))) (node (node (node (lf 1155085) (lf 6862963500321660567580) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 747682209196195866) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 738671710534139924) (lf 8120901705) (lf 8120901705)) (lf 140204578889967)) (node (node (lf 14429708441) (lf 8855419026968287068190) (lf 14429708441) (lf 14429708441)) (node (lf 12819325103) (lf 1157555959272161348) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 1071941381091901466) (lf 6376087583) (lf 6376087583)) (lf 3424553)) (node (node (lf 1318945) (lf 9372026952319524274228) (lf 1318945) (lf 1318945)) (node (lf 128107668906181) (lf 7748326142271943819276) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835670185) (lf 945846089486581796) (lf 136904835670185) (lf 136904835670185)) (lf 3228003)) (node (node (lf 11879686285) (lf 9150566958536455831630) (lf 11879686285) (lf 11879686285)) (node (lf 14027448525) (lf 9076536752677232869390) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 945863679390826564) (lf 69827109511255) (lf 69827109511255)) (lf 981891933230809140))) (node (node (node (lf 918828892453732493) (lf 9371765730346996776988) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622839) (lf 1157555956453589018) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195803) (lf 1044916484390141972) (lf 67626341195803) (lf 67626341195803)) (lf 2105585)) (node (node (lf 1777817) (lf 9298059825442386935848) (lf 1777817) (lf 1777817)) (node (lf 96718788214909369626001440) (lf 135250735710278) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 1107970178647900186) (lf 778333) (lf 778333)) (lf 3506491)) (node (node (lf 125905424130181) (lf 9298239977124063477814) (lf 125905424130181) (lf 125905424130181)) (node (lf 119860593516738) (lf 9224119711366920847372) (lf 119860593516738) (lf 119860593516738)) (node (lf 15369609389) (lf 8560172046994641551398) (lf 15369609389) (lf 15369609389)) (lf 3457393)) (node (node (lf 3288719377) (lf 9298239996915272777818) (lf 3288719377) (lf 3288719377)) (node (lf 133605361361107) (lf 1044913185855258638) (lf 133605361361107) (lf 133605361361107)) (node (lf 1144050661371822294) (lf 111058459639878) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 1117012567442522202))) (node (node (node (lf 113261375897743) (lf 9150566931048665137180) (lf 113261375897743) (lf 113261375897743)) (node (lf 138001394393243) (lf 91270270042150) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407855819) (lf 8781596016378737475604) (lf 138003407855819) (lf 138003407855819)) (lf 3326221)) (node (node (lf 981886983952629915) (lf 9372062974519473537064) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9445588753034933305504) (lf 1157555961688080488) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 9224443978236673507354) (lf 2105565) (lf 2105565)) (lf 3457353)) (node (node (lf 57727112241189) (lf 9298122885732774887482) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758931085) (lf 6051198666989325418510) (lf 13758931085) (lf 13758931085)) (node (lf 13503521126143666798638) (lf 9076707902657212792870) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3506553)) (node (node (lf 16174686353) (lf 1125988426924900364) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530389) (lf 78073110773774) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056315) (lf 137447141703750) (lf 2056315) (lf 2056315)) (lf 8043618164838932889616))))) (node (node (node (node (node (lf 1155205) (lf 9371873810140984098832) (lf 1155205) (lf 1155205)) (node (lf 168229171789875) (lf 88520215904270) (lf 168229171789875) (lf 168229171789875)) (node (lf 990910679573217476) (lf 8781559984283183562766) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827243499579) (lf 9224480037820018114642) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10035389090458612408332) (lf 6862945487022662680606) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4094124085) (lf 1157536166049300518) (lf 4094124085) (lf 4094124085)) (node (lf 8191345281055680184474) (lf 1125981278891311124) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522833)) (node (node (lf 33537051025429) (lf 8043708252224643252268) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734412161093) (lf 141303217029230) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 7231871364596804927524) (lf 2105553) (lf 2105553)) (lf 3260747)) (node (node (lf 11342766245) (lf 9371927876426256826426) (lf 11342766245) (lf 11342766245)) (node (lf 52232104534031) (lf 7453151216593801478158) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203773255855) (lf 9076743931454231822374) (lf 140203773255855) (lf 140203773255855)) (lf 3277179))) (node (node (node (lf 13490135173) (lf 7379409283991684235292) (lf 13490135173) (lf 13490135173)) (node (lf 65424767508531) (lf 81368558346260) (lf 65424767508531) (lf 65424767508531)) (node (lf 16577650899) (lf 693635709831168020) (lf 16577650899) (lf 16577650899)) (lf 2072701)) (node (node (lf 117108525703317) (lf 8855274911780210950174) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992669) (lf 141300800766002) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 7748380193164053757978) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 34636696870927) (lf 9297996781644673400884) (lf 34636696870927) (lf 34636696870927)) (node (lf 47834058006599) (lf 6051198665889813790732) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 909817289648947236) (lf 66528037642281) (lf 66528037642281)) (lf 3391835)) (node (node (lf 33538124849165) (lf 8043708269816829296716) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978771065200782) (lf 9076491716680959082510) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16846315731) (lf 130849266253874) (lf 16846315731) (lf 16846315731)) (lf 954870333855924252))) (node (node (node (lf 1207006483456327693) (lf 8043564128240474112028) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3825655849) (lf 88521021374490) (lf 3825655849) (lf 3825655849)) (node (lf 16711885015) (lf 7453232284685629177876) (lf 16711885015) (lf 16711885015)) (lf 9445881521099733975230)) (node (node (lf 14362787992) (lf 6715425583125804515368) (lf 14362787992) (lf 14362787992)) (node (lf 17114325175) (lf 111059332055110) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 7453367395972985421850) (lf 8523603999) (lf 8523603999)) (lf 3506477)) (node (node (lf 1319071) (lf 7896134305132256542774) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 7453223273088327909388) (lf 1663051) (lf 1663051)) (node (lf 8255299691) (lf 91264163135526) (lf 8255299691) (lf 8255299691)) (lf 3211625)) (node (node (lf 16040468655) (lf 9298276019115222040654) (lf 16040468655) (lf 16040468655)) (node (lf 16174948557) (lf 7453232281387094294542) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537855774774) (lf 1126007667170000964) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 1144021519950659638))) (node (node (node (lf 43432789811215) (lf 8043618171436002656284) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 1125988427864424474) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 9224254823753788719124) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3318163)) (node (node (lf 50031738724379) (lf 8043708250025619996712) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105535) (lf 1157552661139882058) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 9076707896060143026202) (lf 1056857) (lf 1056857)) (lf 3473729)) (node (node (lf 3154452519) (lf 8043681238323460374586) (lf 3154452519) (lf 3154452519)) (node (lf 51132458688525) (lf 882782497476739084) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554572898476) (lf 909818389160575014) (lf 138554572898476) (lf 138554572898476)) (lf 3277173)) (node (node (lf 7583703081) (lf 9372081032898448162936) (lf 7583703081) (lf 7583703081)) (node (lf 1089990970954113218) (lf 882783596988366862) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 115456506216518) (lf 2039929) (lf 2039929)) (lf 1144052856904466556)))) (node (node (node (node (lf 10000375941) (lf 8043483061248158040088) (lf 10000375941) (lf 10000375941)) (node (lf 64324987412517) (lf 1157536164438687758) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 8781596013080202592270) (lf 990909030104334484) (lf 990909030104334484)) (lf 13946306040904549089338)) (node (node (lf 14026940557) (lf 6862972508620426952734) (lf 14026940557) (lf 14026940557)) (node (lf 4094074909) (lf 1157540564095877158) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956382669815962) (lf 738675005982015514) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326229)) (node (node (lf 85837127663781805736280084) (lf 7600959373956556062766) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178126521466949) (lf 1157562559697469558) (lf 178126521466949) (lf 178126521466949)) (node (lf 1990885) (lf 8560036937906308562980) (lf 1990885) (lf 1990885)) (lf 3457357)) (node (node (lf 128105521160359) (lf 9372080998813587701818) (lf 128105521160359) (lf 128105521160359)) (node (lf 61029271330831) (lf 666610817961197582) (lf 61029271330831) (lf 61029271330831)) (node (lf 1144046262788145326) (lf 9076843010646034153510) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3416479))) (node (node (node (lf 13490266257) (lf 8043492070646436053020) (lf 13490266257) (lf 13490266257)) (node (lf 65424633258023) (lf 1157540562887917588) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401685) (lf 693635714260353044) (lf 5973401685) (lf 5973401685)) (lf 16980599005)) (node (node (lf 117110136283269) (lf 8043681222930297585694) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228341791) (lf 17247928370) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 9076545766473557393434) (lf 16980353237) (lf 16980353237)) (lf 3178789)) (node (node (lf 10551960982613844549646) (lf 9298086853637220974644) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1468220762757857351) (lf 7453151215494289850380) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621361844068098088) (lf 1107975676206039076) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3440993)) (node (node (lf 11879686285) (lf 9298113889528636407886) (lf 11879686285) (lf 11879686285)) (node (lf 5436465169) (lf 7231862345302922264590) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 945866977925742642) (lf 66528305913909) (lf 66528305913909)) (lf 954870334661230632))) (node (node (node (lf 95118293049477) (lf 7600869292068403839004) (lf 95118293049477) (lf 95118293049477)) (node (lf 8120639541) (lf 945844442769276954) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 747678909788897300) (lf 14564270233) (lf 14564270233)) (lf 1056895)) (node (node (lf 1261038684137005076) (lf 9371765736944066543656) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 516153) (lf 115457378631750) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 9076680874462378754074) (lf 14967070879) (lf 14967070879)) (lf 3227955)) (node (node (lf 1351717) (lf 8855401025763917086774) (lf 1351717) (lf 1351717)) (node (lf 1486246156383649867) (lf 747674508655378444) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16980517093) (lf 1071947978161668134) (lf 16980517093) (lf 16980517093)) (lf 3244399)) (node (node (lf 12819226767) (lf 9372081013107238862932) (lf 12819226767) (lf 12819226767)) (node (lf 1728595) (lf 747675611254013966) (lf 1728595) (lf 1728595)) (node (lf 140204444672215) (lf 9224281871739832057924) (lf 140204444672215) (lf 140204444672215)) (lf 954875284275494988))) (node (node (node (lf 96217938927759) (lf 9371783744745506291740) (lf 96217938927759) (lf 96217938927759)) (node (lf 67624059232307) (lf 90170758578212) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733373595) (lf 1071938082557181972) (lf 121510733373595) (lf 121510733373595)) (lf 3482023)) (node (node (lf 1270064576834273307) (lf 9371873823335123632168) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 2105533) (lf 1157560357721391178) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 9076743924857162055706) (lf 1827037) (lf 1827037)) (lf 3178821)) (node (node (lf 100067236446375) (lf 8043699252721969889338) (lf 100067236446375) (lf 100067236446375)) (node (lf 12249052440094493409292) (lf 1044912086343794700) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 62129856929871) (lf 91267250307110) (lf 62129856929871) (lf 62129856929871)) (lf 3252619)) (node (node (lf 11879702673) (lf 137449759055994) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158293) (lf 882783600075374606) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955257345633878072) (lf 127551134302278) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 8043483056850111528976)))) (node (node (node (node (lf 13221666949) (lf 8043618169236979400728) (lf 13221666949) (lf 13221666949)) (node (lf 846777897163456660) (lf 88520216444942) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12617996333166656897094) (lf 8781695092272004923406) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 139105067032763)) (node (node (lf 46731190542357) (lf 6863008537417445982238) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107741) (lf 141298385190950) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 8781388854094412939290) (lf 6241869853) (lf 6241869853)) (lf 3490073)) (node (node (lf 121506572230797) (lf 9371873826633658515502) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377215173) (lf 639588116256112652) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908965) (lf 882795691481907236) (lf 1908965) (lf 1908965)) (lf 3195219)) (node (node (lf 15637881001) (lf 9371873840927309676616) (lf 15637881001) (lf 15637881001)) (node (lf 131406606491851) (lf 6125012664882062114830) (lf 131406606491851) (lf 131406606491851)) (node (lf 13577380161131920359472) (lf 9224443984833743274022) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3539325))) (node (node (node (lf 109962438246532) (lf 9371657643955939688476) (lf 109962438246532) (lf 109962438246532)) (node (lf 135802102669479) (lf 738678859909857306) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 7453223277486374420500) (lf 5973385289) (lf 5973385289)) (lf 69827243729007)) (node (node (lf 954862087250813060) (lf 8043708244528061857822) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8523341871) (lf 141300398080068) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 909811792090644506) (lf 6376087639) (lf 6376087639)) (lf 3326245)) (node (node (lf 12819095695) (lf 9298113875234985246772) (lf 12819095695) (lf 12819095695)) (node (lf 57729796874309) (lf 6125012663782550487052) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803273) (lf 909817292467552292) (lf 136905372803273) (lf 136905372803273)) (lf 3539297)) (node (node (lf 12684992653) (lf 9298122896727891165262) (lf 12684992653) (lf 12684992653)) (node (lf 7583965257) (lf 8560027918612425900046) (lf 7583965257) (lf 7583965257)) (node (lf 1675405039931916340) (lf 127551134302258) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 900827139937992756))) (node (node (node (lf 774704907479523460) (lf 9150395794262824747036) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416639157) (lf 1071941381091762202) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978123) (lf 81368558485524) (lf 67626206978123) (lf 67626206978123)) (lf 2105599)) (node (node (lf 1253525) (lf 8855274917277769089064) (lf 1253525) (lf 1253525)) (node (lf 499745) (lf 141303216980038) (lf 499745) (lf 499745)) (node (lf 17114587343) (lf 1044919782925189146) (lf 17114587343) (lf 17114587343)) (lf 3359031)) (node (node (lf 160532187643941) (lf 9298140897932261146678) (lf 160532187643941) (lf 160532187643941)) (node (lf 981897982156300482) (lf 8781397853597086302220) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16174915757) (lf 882796791127900198) (lf 16174915757) (lf 16174915757)) (lf 3342703)) (node (node (lf 131403384938639) (lf 9150666042126304673878) (lf 131403384938639) (lf 131403384938639)) (node (lf 185823505596499) (lf 78070023602190) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310421687) (lf 945866977925742662) (lf 140204310421687) (lf 140204310421687)) (lf 981901280086278228))) (node (node (node (lf 113260302041231) (lf 8043708243428550230044) (lf 113260302041231) (lf 113260302041231)) (node (lf 11585104751533025091610) (lf 1157555957124677668) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003676356811) (lf 909808496374530068) (lf 138003676356811) (lf 138003676356811)) (lf 3244301)) (node (node (lf 120409073901723) (lf 9371927866530652176424) (lf 120409073901723) (lf 120409073901723)) (node (lf 1450145) (lf 141301337981010) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 9224416956638909235226) (lf 1826977) (lf 1826977)) (lf 3342661)) (node (node (lf 1384489) (lf 9371873833230728282170) (lf 1384489) (lf 1384489)) (node (lf 13758980237) (lf 1125976880844423180) (lf 13758980237) (lf 13758980237)) (node (lf 69826438324303) (lf 8560199068592405823526) (lf 69826438324303) (lf 69826438324303)) (lf 3424633)) (node (node (lf 16174686381) (lf 141296639819788) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632852) (lf 945833992576876558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315055288) (lf 1108016358136594502) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 7822194185559232315408)))) (node (node (node (node (lf 581671) (lf 6346391615862070296604) (lf 581671) (lf 581671)) (node (lf 103366241058964) (lf 725164212334313492) (lf 103366241058964) (lf 103366241058964)) (node (lf 14564384979) (lf 9224443971639603740686) (lf 14564384979) (lf 14564384979)) (lf 1144052860663513274)) (node (node (lf 1243039680132481045) (lf 7600896314765679738910) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16980091067) (lf 1157562554328760358) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 747682203894595610) (lf 8389369933) (lf 8389369933)) (lf 3277083)) (node (node (lf 8117414157133615939732) (lf 7600896326860307644468) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7822338331541218279556) (lf 8559928838321111941132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876133) (lf 7748515306650433257508) (lf 1876133) (lf 1876133)) (lf 3342675)) (node (node (lf 1425580) (lf 9298239987019668127816) (lf 1425580) (lf 1425580)) (node (lf 1071978771065200842) (lf 7748326143371455447054) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16175145137) (lf 107756837699634) (lf 16175145137) (lf 16175145137)) (lf 3539327))) (node (node (node (lf 24740957921293) (lf 7822194192156302082076) (lf 24740957921293) (lf 24740957921293)) (node (lf 16577454263) (lf 1157516374034399258) (lf 16577454263) (lf 16577454263)) (node (lf 5973286937) (lf 9224110708565712601108) (lf 5973286937) (lf 5973286937)) (lf 140204310388959)) (node (node (lf 14429905049) (lf 9150566932148176764958) (lf 14429905049) (lf 14429905049)) (node (lf 12819325087) (lf 141300398456900) (lf 12819325087) (lf 12819325087)) (node (lf 6376054863) (lf 84670180376602) (lf 6376054863) (lf 6376054863)) (lf 3457321)) (node (node (lf 270367) (lf 9372080995515052818484) (lf 270367) (lf 270367)) (node (lf 15638012101) (lf 8781343810401557757964) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621449416) (lf 9076743930354720194596) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260771)) (node (node (lf 12684992653) (lf 9298140911126400680014) (lf 12684992653) (lf 12684992653)) (node (lf 14027448521) (lf 9224110705267177717774) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511223) (lf 1044942872669372484) (lf 69827109511223) (lf 69827109511223)) (lf 1080971125033140276))) (node (node (node (lf 918828892453707908) (lf 7379535384781250838556) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416622761) (lf 88521021751322) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694859) (lf 81371645493268) (lf 67626072694859) (lf 67626072694859)) (lf 3187075)) (node (node (lf 12416393365) (lf 9371846801737359360040) (lf 12416393365) (lf 12416393365)) (node (lf 1564861) (lf 141303753916486) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 1125984577425817626) (lf 778329) (lf 778329)) (lf 3350935)) (node (node (lf 1026915284316102788) (lf 9372026953419035902006) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1679437) (lf 76970511974412) (lf 1679437) (lf 1679437)) (node (lf 16980222125) (lf 8781532975879558823974) (lf 16980222125) (lf 16980222125)) (lf 3482023)) (node (node (lf 3288703017) (lf 9372063002007264231514) (lf 3288703017) (lf 3288703017)) (node (lf 133605361377491) (lf 1071934784022134798) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144050661371822262) (lf 1107996566926999622) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 1135026965952036954))) (node (node (node (lf 1187857) (lf 9298140883638609985564) (lf 1187857) (lf 1187857)) (node (lf 12819325083) (lf 141298384650278) (lf 12819325083) (lf 12819325083)) (node (lf 120410684874907) (lf 945837293393559572) (lf 120410684874907) (lf 120410684874907)) (lf 3375377)) (node (node (lf 119859250954395) (lf 9372080988917983051816) (lf 119859250954395) (lf 119859250954395)) (node (lf 1614019) (lf 127554154299496) (lf 1614019) (lf 1614019)) (node (lf 1810593) (lf 1107970178648277018) (lf 1810593) (lf 1810593)) (lf 3490121)) (node (node (lf 57727649128485) (lf 9371909862027747311674) (lf 57727649128485) (lf 57727649128485)) (node (lf 8117504253868195217548) (lf 6124985643284297842702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538449985582) (lf 9224281855247157641254) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539321)) (node (node (lf 8855234388183685070992) (lf 725160913396727822) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121510330785989) (lf 1107963581578133518) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827377979483) (lf 1126035154961088582) (lf 69827377979483) (lf 69827377979483)) (lf 9150485859658302554128))))) (node (node (node (node (node (lf 1220741) (lf 9372026932528314974224) (lf 1220741) (lf 1220741)) (node (lf 168229171806259) (lf 141296774037518) (lf 168229171806259) (lf 168229171806259)) (node (lf 8117540287063797563540) (lf 909805197839646734) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13946306041455445884986) (lf 1071984262448529512) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 9731956877) (lf 8043537107742221467678) (lf 9731956877) (lf 9731956877)) (node (lf 4094124077) (lf 945847186716147745) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 9224480003735157653524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178773)) (node (node (lf 51129237069845) (lf 7822239238048180518958) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459212463857270853) (lf 1157560360137310318) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1712289) (lf 747687702794911780) (lf 1712289) (lf 1712289)) (lf 3293515)) (node (node (lf 128104447402149) (lf 9150666026733141884986) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197556239) (lf 7748299121773691174926) (lf 61028197556239) (lf 61028197556239)) (node (lf 139654084813006) (lf 9224317884044176670758) (lf 139654084813006) (lf 139654084813006)) (lf 3309947))) (node (node (node (lf 13490266245) (lf 7526983236581629083676) (lf 13490266245) (lf 13490266245)) (node (lf 65424767508519) (lf 88520618721300) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577716439) (lf 693635711173345300) (lf 16577716439) (lf 16577716439)) (lf 68727732084829)) (node (node (lf 117110136316053) (lf 9150422816960100646942) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091053) (lf 141301337702450) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 8560036932408750424090) (lf 16980353243) (lf 16980353243)) (lf 3359007)) (node (node (lf 52228882915343) (lf 7822347327737772490804) (lf 52228882915343) (lf 52228882915343)) (node (lf 5302198343) (lf 6124985642184786214924) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 945846087204782116) (lf 62129453998121) (lf 62129453998121)) (lf 3318163)) (node (node (lf 1351112876781576204) (lf 8043735291414593568844) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1071978770998050958) (lf 9224065669270903930894) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 137455464243410) (lf 7785201714) (lf 137455464243410) (lf 137455464243410)) (lf 981891931620196380))) (node (node (node (lf 1207006484530167821) (lf 6862999529118679597084) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3825655833) (lf 141297579507738) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 7748380189865518874644) (lf 14564368585) (lf 14564368585)) (lf 9445881521099197104318)) (node (node (lf 117659959279768) (lf 7527082322370501181480) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819226783) (lf 141300800766022) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 7748515301152875118618) (lf 14967070935) (lf 14967070935)) (lf 3522861)) (node (node (lf 1319069) (lf 9150512902146787754038) (lf 1319069) (lf 1319069)) (node (lf 58829174317131) (lf 738667312487628812) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960523) (lf 909818389160411174) (lf 7449960523) (lf 7449960523)) (lf 3359083)) (node (node (lf 12819226791) (lf 9372062995410194464846) (lf 12819226791) (lf 12819226791)) (node (lf 16174948553) (lf 7748380186566983991310) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672243) (lf 7748542345840383574084) (lf 140204444672243) (lf 140204444672243)) (lf 981891933633462330))) (node (node (node (lf 43433863553039) (lf 8855274910680699322396) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622809) (lf 1157562553523453978) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 909808493555925012) (lf 121510733439179) (lf 121510733439179)) (lf 3350935)) (node (node (lf 50031738740763) (lf 8855364989270316662824) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 1071967772794011722) (lf 1548473) (lf 1548473)) (node (lf 1056849) (lf 9224281848650087874586) (lf 1056849) (lf 1056849)) (lf 3506497)) (node (node (lf 3691323431) (lf 8855337977568157040698) (lf 3691323431) (lf 3691323431)) (node (lf 44535388872717) (lf 8781532961585907662860) (lf 44535388872717) (lf 44535388872717)) (node (lf 138553767592108) (lf 945847186716409894) (lf 138553767592108) (lf 138553767592108)) (lf 3309941)) (node (node (lf 7583703057) (lf 88520082333708) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 7453367389375915655182) (lf 1744981) (lf 1744981)) (node (lf 66528440393833) (lf 1108000964973576262) (lf 66528440393833) (lf 66528440393833)) (lf 5829873768000938803216)))) (node (node (node (node (lf 11074117765) (lf 6862900447727854010392) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412501) (lf 1157540562485264398) (lf 64324987412501) (lf 64324987412501)) (node (lf 990910679573102740) (lf 945833994858676238) (lf 990910679573102740) (lf 990910679573102740)) (lf 140204713140467)) (node (node (lf 7674638256168252850316) (lf 8043564129339985739806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 1157552658723962918) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 7453223280784909303834) (lf 6241869909) (lf 6241869909)) (lf 3408153)) (node (node (lf 85837127663781805736230924) (lf 7896134300734210031662) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747322053) (lf 5460875833932270125068) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 8781397866791225835556) (lf 1876163) (lf 1876163)) (lf 3490125)) (node (node (lf 15637749927) (lf 8855365006862502707272) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967755) (lf 9076464695083194810382) (lf 131405666967755) (lf 131405666967755)) (node (lf 139654017433774) (lf 9224416963235979001894) (lf 139654017433774) (lf 139654017433774)) (lf 3441021))) (node (node (node (lf 13490266265) (lf 8855148809891132719132) (lf 13490266265) (lf 13490266265)) (node (lf 65425170161703) (lf 1157552657516003348) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973401673) (lf 6125057704176870785044) (lf 5973401673) (lf 5973401673)) (lf 139105067049149)) (node (node (lf 810733705035423876) (lf 9150485867354883948574) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8523341883) (lf 141303753916466) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 9224119719063502241818) (lf 14832803997) (lf 14832803997)) (lf 3195173)) (node (node (lf 10671579279) (lf 9371873829932193398836) (lf 10671579279) (lf 10671579279)) (node (lf 1646665) (lf 7748299120674179547148) (lf 1646665) (lf 1646665)) (node (lf 1621357445551554600) (lf 1125990074983956516) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3473761)) (node (node (lf 1450157) (lf 8043744299713359953998) (lf 1450157) (lf 1450157)) (node (lf 5436448841) (lf 738668408912248846) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 1071967769371164722) (lf 68727329169461) (lf 68727329169461)) (lf 981891932425502760))) (node (node (node (lf 112710479093893) (lf 7822230220953321111580) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825541145) (lf 1157540563290570778) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 9076545763175022510100) (lf 16711884953) (lf 16711884953)) (lf 1056893)) (node (node (lf 10330573028833030774804) (lf 7379535391378320605224) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 516145) (lf 141301337702470) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 9224254827052323602458) (lf 14967038159) (lf 14967038159)) (lf 3277107)) (node (node (lf 29140078370853) (lf 9298122883533751631926) (lf 29140078370853) (lf 29140078370853)) (node (lf 1486246157188956235) (lf 7453232280287582666764) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16175112365) (lf 91267250143270) (lf 16175112365) (lf 16175112365)) (lf 3260783)) (node (node (lf 16040583343) (lf 9150566962934502342742) (lf 16040583343) (lf 16040583343)) (node (lf 50033618231379) (lf 9076545759876487626766) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672183) (lf 9224317900536851087428) (lf 140204444672183) (lf 140204444672183)) (lf 981897981551394894))) (node (node (node (lf 113811198713999) (lf 7822338307344378200092) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624059232283) (lf 141298250596388) (lf 67624059232283) (lf 67624059232283)) (node (lf 122610245066955) (lf 81371645657108) (lf 122610245066955) (lf 122610245066955)) (lf 3514795)) (node (node (lf 1270064576834289691) (lf 9150539916047970631720) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1515697) (lf 1157562556744679498) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 9224317877447106904090) (lf 1827033) (lf 1827033)) (lf 3227973)) (node (node (lf 11678318759) (lf 8043708259921224646714) (lf 11678318759) (lf 11678318759)) (node (lf 14027432139) (lf 1071933684510670860) (lf 14027432139) (lf 14027432139)) (node (lf 69826572574799) (lf 1107976775717666854) (lf 69826572574799) (lf 69826572574799)) (lf 3277175)) (node (node (lf 16174686383) (lf 725164211797442572) (lf 16174686383) (lf 16174686383)) (node (lf 64327403610181) (lf 9076680867865308987406) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775456441) (lf 1108013059601662022) (lf 136905775456441) (lf 136905775456441)) (lf 9371648630159615164432)))) (node (node (node (node (lf 13221798021) (lf 7822338305145354944536) (lf 13221798021) (lf 13221798021)) (node (lf 103366442524836) (lf 141296774578190) (lf 103366442524836) (lf 103366442524836)) (node (lf 12618104422856315822162) (lf 1044913186661007374) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 140204578660539)) (node (node (lf 46732801187861) (lf 8043600158137004769310) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107381) (lf 1107976775717404705) (lf 12685107381) (lf 12685107381)) (node (lf 6241820749) (lf 738675009069023258) (lf 6241820749) (lf 6241820749)) (lf 3522841)) (node (node (lf 103914386137229) (lf 8855401021365870575662) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907571875973) (lf 7231763265011608305676) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 90164651507748) (lf 15638241477) (lf 15638241477)) (lf 3227987)) (node (node (lf 8560118009301034123428) (lf 9150539933640156676168) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439694991) (lf 693632411296284686) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194345) (lf 1107976775718043686) (lf 16175194345) (lf 16175194345)) (lf 3359103))) (node (node (node (lf 109962438312068) (lf 6862945485923151052828) (lf 109962438312068) (lf 109962438312068)) (node (lf 16577405111) (lf 747682203089248282) (lf 16577405111) (lf 16577405111)) (node (lf 8120901717) (lf 7748371182666264117268) (lf 8120901717) (lf 8120901717)) (lf 115457138711704186634616894)) (node (node (lf 954862087519248516) (lf 9371873817837565493278) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8523341855) (lf 1157540566109143108) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 945840589646479386) (lf 6376087631) (lf 6376087631)) (lf 3211559)) (node (node (lf 14966579343) (lf 9150548929844295155764) (lf 14966579343) (lf 14966579343)) (node (lf 12101532535098593321030) (lf 693631311784656908) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136905372803241) (lf 9076707901557701165092) (lf 136905372803241) (lf 136905372803241)) (lf 3162467)) (node (node (lf 1548461) (lf 9371909873022863589454) (lf 1548461) (lf 1548461)) (node (lf 5436416017) (lf 8781388847497343172622) (lf 5436416017) (lf 5436416017)) (node (lf 1675407238955171892) (lf 1126030756914511922) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 927848737702264884))) (node (node (node (lf 918820095555379332) (lf 6863008536317934354460) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416639145) (lf 1071945232335880218) (lf 12416639145) (lf 12416639145)) (node (lf 67626341195859) (lf 909808493555761172) (lf 67626341195859) (lf 67626341195859)) (lf 2105597)) (node (node (lf 12416393365) (lf 9150422822457658785832) (lf 12416393365) (lf 12416393365)) (node (lf 466993) (lf 10805477446) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 1071941381092065306) (lf 14966972575) (lf 14966972575)) (lf 3506487)) (node (node (lf 160532187676709) (lf 9371927874227233570870) (lf 160532187676709) (lf 160532187676709)) (node (lf 113263389532354) (lf 747674511742386188) (lf 113263389532354) (lf 113263389532354)) (node (lf 16980418765) (lf 7453367402570055188518) (lf 16980418765) (lf 16980418765)) (lf 3408241)) (node (node (lf 131404458745999) (lf 9372026971011221946454) (lf 131404458745999) (lf 131404458745999)) (node (lf 120410953392339) (lf 909805195020877838) (lf 120410953392339) (lf 120410953392339)) (node (lf 135805995245751) (lf 1044946171204288582) (lf 135805995245751) (lf 135805995245751)) (lf 981902379597906006))) (node (node (node (lf 113261375783055) (lf 9150548916650155622428) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685107355) (lf 141298250973220) (lf 12685107355) (lf 12685107355)) (node (lf 122610245001371) (lf 9076707892761608142868) (lf 122610245001371) (lf 122610245001371)) (lf 3260685)) (node (node (lf 102265185861787) (lf 9298239969427482083368) (lf 102265185861787) (lf 102265185861787)) (node (lf 2105521) (lf 1157560358258262098) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 1071941381495046170) (lf 1810649) (lf 1810649)) (lf 3211591)) (node (node (lf 26940786663461) (lf 8043735281518988918842) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432133) (lf 9076743917160580661260) (lf 14027432133) (lf 14027432133)) (node (lf 69826438324271) (lf 8781559997477323096102) (lf 69826438324271) (lf 69826438324271)) (lf 3449251)) (node (node (lf 11879653521) (lf 88520081850380) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400518164) (lf 1044913185855422478) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854497302006923448) (lf 1126030756914511942) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9150395787665754980368)))) (node (node (node (node (lf 10268844165) (lf 6420178592157042720796) (lf 10268844165) (lf 10268844165)) (node (lf 846777897163456660) (lf 747686058761961492) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16577667287) (lf 1125977980356427790) (lf 16577667287) (lf 16577667287)) (lf 1144052860663316666)) (node (node (lf 1243039680132513813) (lf 7822257243650597011486) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685058221) (lf 141300398063666) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 7231871359099246788634) (lf 6241755165) (lf 6241755165)) (lf 3293467)) (node (node (lf 8117414157133615939724) (lf 7822257255745224917044) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412634141899923931268) (lf 8781289767206029213708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 882795694703280164) (lf 15369543845) (lf 15369543845)) (lf 3391829)) (node (node (lf 1523884) (lf 9372026963314640552008) (lf 1523884) (lf 1523884)) (node (lf 999913480378728590) (lf 8559982882616152113166) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9445818464106941382832) (lf 111055641034802) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 954870333587488792))) (node (node (node (lf 42333143965709) (lf 8043555121041219354652) (lf 42333143965709) (lf 42333143965709)) (node (lf 16577388711) (lf 88521021210650) (lf 16577388711) (lf 16577388711)) (node (lf 8120901657) (lf 747678905359712276) (lf 8120901657) (lf 8120901657)) (lf 140204310388927)) (node (node (lf 14429905055) (lf 9298140884738121613342) (lf 14429905055) (lf 14429905055)) (node (lf 17114325179) (lf 1157560357318737988) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 1107970178647736346) (lf 8523604055) (lf 8523604055)) (lf 3522857)) (node (node (lf 270365) (lf 8043618185729653817398) (lf 270365) (lf 270365)) (node (lf 15638077641) (lf 6125057699778824273932) (lf 15638077641) (lf 15638077641)) (node (lf 1117024664621449384) (lf 9224317882944665042980) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3309923)) (node (node (lf 1433647) (lf 9371927887421373104206) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 747675606824828942) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 1071964470836248644) (lf 66528440148023) (lf 66528440148023)) (lf 1116999922052169780))) (node (node (node (lf 1171471) (lf 7527109337371195686940) (lf 1171471) (lf 1171471)) (node (lf 12416622745) (lf 141297579884570) (lf 12416622745) (lf 12416622745)) (node (lf 50033349713947) (lf 1125981278890770452) (lf 50033349713947) (lf 50033349713947)) (lf 3219847)) (node (node (lf 1269787) (lf 9150503887250951602216) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 137449758998598) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 7748542322750639390746) (lf 778321) (lf 778321)) (lf 3375425)) (node (node (lf 1026919682362613892) (lf 9298276005921082507318) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535388921925) (lf 909804095509250060) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554573095116) (lf 882796794214907942) (lf 138554573095116) (lf 138554573095116)) (lf 3506545)) (node (node (lf 3288702993) (lf 9298276037806919712880) (lf 3288702993) (lf 3288702993)) (node (lf 981902380739748034) (lf 78073110609934) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1117028513516011702) (lf 1126010965704917062) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 1144034165206794330))) (node (node (node (lf 44531361898509) (lf 9371927859933582409756) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845889723) (lf 141298384814118) (lf 16845889723) (lf 16845889723)) (node (lf 138003407855771) (lf 9224317874148572020756) (lf 138003407855771) (lf 138003407855771)) (lf 3440913)) (node (node (lf 119859250970779) (lf 8043618180232095678508) (lf 119859250970779) (lf 119859250970779)) (node (lf 1663171) (lf 141302814376040) (lf 1663171) (lf 1663171)) (node (lf 1777873) (lf 1125984577426194458) (lf 1777873) (lf 1777873)) (lf 3162443)) (node (node (lf 57728185999397) (lf 8855419042361449857082) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 666610813532012558) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 8560235097389424853030) (lf 140203907735759) (lf 140203907735759)) (lf 3187075)) (node (node (lf 32439284441139) (lf 725164211931660302) (lf 32439284441139) (lf 32439284441139)) (node (lf 117112149942421) (lf 1125977980356050958) (lf 117112149942421) (lf 117112149942421)) (node (lf 69827377979451) (lf 9076743951245441122378) (lf 69827377979451) (lf 69827377979451)) (lf 7822338300747308433424))))))
set_option maxRecDepth 524288 in
private def p25706 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ec2fc4a698b42144a52fc15914670a7c10b4a218a2a144a4cbca1f14420bea38bc1ff0e2d1e1e393878692930a544a4495b85fe0d6a4a9c63b0bc51b663cc86d89293193c25082db021e1b84484c78d0d41241e16d875b0eba1b9246bc71711ab1db43c147218f321c8239cc7390a15233e28282f905ee012c04748c78cb6196446b88cf0a462352381c5a31c311be639386f88ccf196428084fb081e0fcc4cb46658cce1bd20b2c1650cb619542c481d11ca9198600580028cbf004c001465d860215ce2d2851283ff1db4381416582c6196c32b86550a0213ec17982e503fe187c30d850d0a2216842d282410ae6101432e8aad154e2a7c1f4855f0ac223141ae81a3033229a418686f30cca1acc0a9816502ce241a32ec26b0cc209ac32d86590cae157c2b088c506ba068c463865f14ee1b2432e86ad02a605d429f8e26918f393453c88c71ca22326376877f0d91231e35c8a6a8ae709ac2b98aa70cc32bd457b8e510d921974356865b0cae158446281a314e208340ab457384d6231c2b987170e36198433287030da2197c4648e510cb6195c2af8e6f06ba24245528547069d23265578e43118a29e232fce53155915ce13588c70ae6197c556822d1615197e32f822d14c623247378aec9193151c22f83d307ce0fb4519801506460d741a787030cc223143668e4314f1197e32c8655155e39bc48483d50b7e17044ee457384d6231c172816305e60904464857307aa0f4473789090cbe2bac22f8a5e92132a9422f8a408cbf196c32b82070d96197c3b585c50b8616a446f856b12b5232632c8657155e2c2c5318e6f15da117c4a9898b12a915ce737865b0cae195446486630b7625744a48573121239d60cc856091931414279839c918f058c17282f304822aac5798b05160e08b410386cb0da2197c332876b0e36231c5798b070cae140427985c307a216a4214894e918f104c56a41ff918e07fc73a88c91cf123c61f4892291df199c35a48c9954e2a7c0b186590cae140427d82f705e60bb42028aad07d2147428a8a69042e2aa40cb817b119223c42d588ee9cf339d40ff88c708a2196c32b8aa7155a2a7c1f483d30e261974376855f1cef0d741864e7589f613cc46384851ce7146c7374e718a36144a737c65b0cae2622736c65d0d5a055a735c3e91cd30f4c733c30d1ccb387438948c58cb6195c4624699820603b404f86990d0f1dfc3434e63820603b2730c0ad0005397e20883d49cbb104c72c498b8b5616a44afc2051c7a0f4a4acc7270e35232e465850a9247142c1e988cb8e7a1c663a88718918b06cc2b041ff918e232c2d0861903fe007456746638cb6196432a896112b215bc4a341ff82c60b9417982410a1a13ec27984850cb6195c0ff8663160a157c1a98b0b0cb6195428084f308522b64209894d12a215bc4a2466389f613cc24281ff02c60b9417982410cc51ae61f4830c8cc7114449186630de21ae4286865b0cb2195c0cf81a1037e05a40ba853f118a0f4c38d86650da2080c106855f03660d741b8830d14d5231632d865705e60bb42af81b306e2085c46249238cb2195c36787190406257c1e941ff85fe11441168b0b124607fc0cf898b0cc61c641e983e907da2afc519898d802a000a4c5c1a30d6206cc0ab8a7893130dc42af4923845a2c2c58384510cb6196432a89231cba0f4c38c871b0cc6199439e86d1040a26244c589870ad6142a4c4c65b0cae19542d5850b131a15ac4c44e5d85fe0fa455f8925802e000a491cb0b0cb2195c17982ed14f2085c721820d0da2248c49286650b52396e38d83d29197231c27d84f3090a0bfc22886590cae195430e826b0a26232c110822d0bba2bdc48c83d30a3a1c6c5858a790cca1b447214e5987aa081c71ec71b0e4e1b42465c6590caa081c36486d10cba1994356871b1c7a0f5446584110bb538f628e851515ea29c45788e2d841a2aee0bd81549197081c36886650e360f4c1ea816305ca0bcc120891902c6196432a82f705e60bb428d851d0a2a085c0cb88c51c4e232c2dd88cc918b0bcc17b8163032e0fa45358e2d041a231248cc51b16160fa455f48c788a2195c32a83010b4a11ec30e826b0a2638644638919003a2b1a48cce3d02c60b9417982410a0a14041768547160e2b5428d851d0a2a08b4582821715760d0c53a8afb041a0ccc48c4e3d9c4a0d444708b0707022b72470c22d11bf142c71e8206918f0c04289845115562a942a38aa502c6196c32b82f705e60bb428d851d0a2a2ab410b8a691552065c0bd88c7037238e42b248c7953e2a9432c86570a0a13ec1be89f506c6238446f85ab118d257e2d685af12bd395e081809e9cab006400e8a0a9ca72c2c728c22d040d393e39e850a9c9b08347218e4b82ae1b24724c77f0d59391e7218e459c7a142a721c20d040919ce3bf86729c83382c3814e3f8a16081471ec73d1c771d443674e3986ba38aa71bc5bf138d38d671283509c67142c1c0873f1c5e0d42718ce1f061138be39387069c5b29ac0bd8ab89c5738941a74e298022000a713ca7702f62bfa712ce0f0e05388e1a78e21861a387e37f8e1d8efe1bb270dc08700ed386632c86551c2f10942ed4e158206011a709c00500051bde3c086f69c23296c574845f15e5383e3308e0d8e76142a705c76d0e751ade3c086b69c13196c32a81cb0b11) (q (ReplayFast.packedGroup 6 0x195c32a865913ca140427d82f305da087c207893d0b5a2732341c7330d051f860f383b901011e2e016853e8ee7196432d853c8dc3195c32a87e51c251aa632b86550fca3a72352c1c900f519a639986a48c9704bc0ec40ad815a21fc43680e7106910c61898002815b02b445580e3130909364838594815b039407088c0804b0bb474b84fb05f2195432d8025110204840038abe804b195c32a865b13c61284012866905e60934325865913c21e2c147893b05da0a54315821f0b52272c0568abe849b002471e40258caa196c09f865913c21a3c0128819087e094c06840258caa196c012893b01aa0bcc1768e3d0012087a012c6a90d1e195432d813f1d2e19644f0850505f20bdc7558819004a137421889d7017602f4461802b056204b402f808f100e195432d865913c2009421d899f0862275c3478eab10320934370865713c60a5409f864b017602f4461802b05620b6c0f1802f11f1009632a865b0cb227843478eab1032093432b89e30b561dcc3f0864b0bda000c012802310b53aae126813f087e024c0674e998282128404987e292c705044b146918eee1a4253bca771d3228c2754c6e305b5034e0a080d3010a3a8e34887770cfd3a5e0028e3d8cb6195455fc7e100051b563cc86d48ef71dec34ac7330d292af61998abf08262ada466c23f0bb91f8e14a810e851f16ac14747cb8fc616a472086550a0a140400388cd06862bfc55e8ad906661f2c00148cd8a2a38f456c485b8cb6195442d85231199216e32d865510b6267a3f1c0070caa19643f180029cc313ac340c6910eee1cb2336c66d0d011a9e3cc86a69c830bf44c64e3d8d0a007454a4ab9802a0c8a4b1c0d30cd6043a4b0c5c50d9625763c0876a92af09cc46f495187a238f4101494b81aa03124a1c3d111bb0ca418546f38de60c2a466c52911f1216e29288dc902708fc2f047f9867a0c7a3e2c6f302a91a1632d8659031e14fa338c6710d091de611082028eeb187414081648df708b401546bf8dda0c3235ec7370a151a862858e4106991a4e184866f8de6054a335c6a10f1a1a3a274c66d0eb510de3bc82518eba1bea086c5150a7902ae17b82f3032e029e00480028147024420740538ce21afa015c6550cb2258432b89630f8a140427d8ea90056146c28a8aff0b5216ac4a5891b1cc2103a015c6550cb2258432d86570a0213ec2af802b00a610dc21d843f1296250c409830f01aa101a029c02b0cb6195c2af86550cb225844b1864b0a0213ec27980530122028c2d485ab1296246c20280a701560dc4409885b0282128414a82510cd21a843c5810d0c52037c242895708c20f662318ae284a3195432c896104a6050475140a39d52195432c89610cb6257432b89630c96028c128885a8147014c0488ea90caa19644b0864b07b217b43b9877b0cd219bc3c586950146204c24cc14101a502960f383b90b29028e32b865512c6192c05280a31296246c24c828f851e18aa1ecc253049a204c051891a80a700ac32d86570abe158432a84fb05f20bb41ec84e910b6014c09044e99d52195432c89610cb6257432b89630c96094625082950c5607943c582d704a2094c33488cd10261d5c2ca802f076a250a1ecc6550cb2258432b89630a0213ec2d484091295079614a84a10bda18ac3b9804b8f1a1e2a015c65b0cae157c2b08ea90caa19644b0895d12c6192c27d82f905da3a5c466825103ca00ac04883d909d217b43b987750cd219ac3c587590b2a138c1dc862b0ff20a540258eaa89d3195432c89610f8a10ec21f89431026009400143d98056024432b86550cb225844b182f305da16ac10c891a8057195432c89611d2e233412883cd0cae3aa44b1864b1d622ae41ec86550cb625740f2865912c20944754864b03061aec35e866b0cda1d64349859509d20ed41dc80d312861fe4015881287b3192c32b865512c619644b08ea9079a3a5c46682511d62252c3e2843112a20f642894eb18b5210dc24c85ed07ea1c7c3b94ab99d2e196c32b855f06ba15840d18ea90caa19644b0896312963ac451783ff15fe2ae42d58eaf9d5e0c32758c6590cb614fa736c50b1cda1cda757c6f511de055a756c01d132d1bce35986b58e4e1bca332c6b50cca0c3274bc65b0cae158432a865912c2258c1798a5f123616ac74b4ea98caa196c4ae865912c2148c4a185251d52233234bc6710d2d3aae090885a9d531f14753c02700053a9600680029d471a3c0694ea186121bb628586ed1d3f1dfc39b4e9d800e000a74dc0d501813a5e32a87c505e60bb474b8a310006002453b821f12363a661058aac9d2f001c32a87c500053a5617682e502ca0a0a747c5a51d1d3a4e570838116113a4609780f89d1f195c32a861b08fe0592746c21302ad39e629b85f8908339e41458287108139e641d829310d5394e73c810e87ef13ac72983f69d17051c14d82b905f53a26223840886a70bf41de84c91d0a39fc2848353088e0c8a743c30f09560df2742c4a3094a0c8a741c353073d3a0637082da9cff0ef41cf432185fa0c8273ec6710e6939ee33587749cf313ac350878d0e551b063c686c09ca71cac38fc78d0e3d1cc6337873109d538661498e189c4f13bc1cf4e19893a06a41b686c50e1f1ccc3874d3f8d861d743c847978f321e5a575cd3f08be34e234dc76d0d352a7e28b832094d7) (ReplayFast.packedGroup 6 0x2b544c885450bba176c110841115461c0c56789c18a161cfc46f872713c627924c8cad1116e2b5421881630a0a140417b82f315ba18d443f851b032e0d0c42d49738a8a15245744431932210c417f89730a2616844e6497388620bfc45b801d15aa2b4456c85450a161cdc39e877f0ea21ab43678aa311ea067c0d1887f14de05ec0a848f5954609ac1028e43041e197e537865f1455007e0018075003e175e06085d7018510c62188991003a2b840b282811031192e17b82e50c95206632b8655103110c600e8ac71322058c3818acf08ba2b4445b8ad509f613cc2fd84830a0a0e7417b82f308621f4c4be856f10fe065c47a4431803a058c45b84f30bf614141ce865b0cae0bb41728283086239745058e7513a110c62188ad087b313ec27985fb0906141445b839d0fa639741c08aa5141a048427d84f30bf6120c32a83d9149625f4139856f13091f4e4b989e313811f4632b86550f9e1f442fe87d28863141445b84f3073a196c32b84fb05ee0bcc2af887f0ac206e40cb837d11b20bf421849c18cae19544f04991916e058c4e08e8f132138de555822d160d192e07f864b0341270628084f3085222dc0b182f705e60b944e082411c6e068453981d89c6f058c45b81651321382609780f7018602840014a3d92e2000a4e0c163116e3a541408991803a27624c7c2ff1441262e00d8a02928f195c32a82811386187a49cc5ad0b5224e2475c6590cae13ec27981651d2a121c00e8ae11546291c56c8acf04e611844c0898b130523a63818a7d151a28f432c865709f613cc17682e505062a74243827308c226044c1898b152905461068150916f382432a865b0b12074447480191d550c46282850106220d0a402c8b700c62012011c0230181170632c86550b8238dc01545c18b7617044a348db85f2141417b8005011d1ff647b885b0cb2195c3fe88eb0a4a17fc46d48af8bce170a3fec8af00ca1ff246cc65b11b226442948525131d264632d86591382149c4c84a7788fa0d6a48ac47b0c351dbe3a8876e8f0b1d443c249138cb2195448a85bb1225270e240816492530bcc17682150cb6196432b89c1138624a42d58a7691a323dc42d856f11a125164a289b69d073a0c58349718a0a1404189834291b3196c32c88d892d3017c17282f703b213cc28283a50a0210a44ec894f0716243a475c65912d2231a468c8f70cb2195c47585ff11a214944b84e9795c23a5c5864eb19d622a6a74fcad11602104c5784e5d9d3e397456a4eb194fe104c5464eab803629fa4b3c50109f6102432c82f705e60bb41728a8f151a2a544b389969d3f0e1c1c58ac69d2f104c57c4e8395aa104c5794e5d87062ba2719c5471c65281e5838ad51556397457949dd825e276e061801f00e526d62858e9f0d5926be0978075003e03024c9c007081d0f664c983d9149d264e230845d149523d632c8655004a277429288f492ab281c50d49419282278c32b802b128217fc4aa497d8cb6195c01289db0bfe25fa475c8eb0a4e264a4bdc6570caa26d44db85fd135d25e632b865512f2278c4be85fd12f538f622f89ae9c1f151431a8abe933b1524231835092f3195c32a899d12f12afe3068e0f0f05277e13588de92af255c52340a1800a0be427d82ed014125a62928968929f0b9417982410cae2c245488b0715562bcc11684130056253c2ff85fd1cb1276617282f304822b545708add14fe1bec55149c985ca0bcc120802b157e18d44eb49a181ea01ea4cdc5711381243e32d865513be243a4c3c6590caa00944ec8523133525164a285bd1365253632d865913aa16f44a6496787da179c4e448fb8b7a396247bc85b0cb6196447b85ff118e261c294896691ef196c32c865711ed216e32c8655004a216c47d85271341235e30688d707a92afe00e8a9a940f0b9417982411426280c50c8a070df718d437d4a73825e0322479c6590caa00944ec852511e5048609780fe814302840904a318b7a237a517c4131197232c1ea4a178e4e279638d83d491d3395450148e7803a2a4246cc8e711d2148c46c48fb8cb2195442d88fa922318d42be490d8cb6196448989110a4624324efc9b70ae226c24e8c12f00f51d2e3c0874a933b27442ff89d28e831d0428548f793be23dc294899c9283195c015893f0bfa25024f1c6050c06025a4f0c973137e17fc4de49738cae19544b789750bfa25ca4ebc01d1539273600e8ae093970ccc18449a394b6118c584406780ca019c447499f81520a94441493d83e6023a3a9c5470af60d3471787529277037405a490787763a0a47ec3c9011d23e62568630918b195c13085f49107051c0904807852a18a23fcc00b0a2e1fe23f2c51b063d1dce28d83228dc3050c01f849f021d1aa609f8291007a043a340c20d04263152067c253087e13ac34080ce812f0bb417984fb0a020be432a86570fca1dcc354840f0dc2201c4e681211106025c49e80a7043d201e3b986570caa1f9451880030012201a40cc5a10c391dce40c833d1032145c3b948198cae195432c89e50fca009440c85230a4a268c75388fc9033195c32a87e5118a249440c48c58cae19543f2898c918707240d0466f8cde0c2a40ccaff14e6195c32a82f305da2062440ca171422179c50c487f8a3a2312436c65b0cb2145429f4835812a126c4b14819945e087c109893c900f))) (q (ReplayFast.packedGroup 6 0x275203bc8b7004e01440a88077139e13cc280842912f6056e17f8357147a23ea0a8c02705fe014446d807680a314042798429116e195c28282f3074a01dc0e4899102de06840ce822104d6297c0288aa916023a7c5788aff040e1b2c36887810e4e1dac38d85c312720f42028c02705fe140427984290a0a22dc1d2807702b607240d086670c320d644c8822104d60a0418b819d034605bc0ba857100a22abc58582070d9e1d44358887f02a229e2028c41300a115c65538af5040e1b3c3a886b110fe054453840518442196c0018a3d00a2261c003857111be15ac2bb89168ccf22dc01384f30a0a0e9403b8991044207240d0826b05fe1404214815b05020c5c0b786570caa186c289845110ee199c5548e9f1cb22bc243bcaaf15ee081c36887271232396a333c26b04421404279842900063a9c002800b000e21dc2098abd145a2bd455b85e70ccd21de32d89870ae2396446f8ab70ad60ccc4cc457185da0be427d811d0cb22ab45208a2313ea179c0818876862f2bec5838aab1d06081c3658781160a1dac457415b8392068417682e513b60a0a03bc50109e610a421882f305ca2a6c1208eb11296259a013c0f5086222dc32b865505f2141427982e5073a1ff446880770602235c46388e30b4a186c30e847f04d604e4011822111ee144c28285010006009c0b588d9062e0d0a013c16f0a26000c476815b004e001c4868571125123de55488f715c923ee293865b0cb223644b8816b121e24342dd899a91c7006c50d48d78602236a03bc8d1086203d43fe8505116e13cc1ce86570caa14042148077118e235c47182810c3a187c0d0851108a223ec2938aed0a8e38d247dc50109e610a4282816b000623ec74f88d9128b002c1a148fb8cb226cc00d888091c703d445b84310ffa234403b88c711c62bdc5768a630a8e117c71a48e381ea141445b84f3073a10c43fe88d100ee231c46b86550cae13ec242861b0a1a187c13585010852149c11088e308262a9c57188f78a8e237a471c65b0cae39d448748d78a0213cc214865b0cb22c345818e970a4e26cc48789b10a4a05ac47140778a0a22dc279839d0cae195427d81c900ee274c0b7848511ee186c28888d691ef1414279839d15de3a4c27984fb090a14042148aef15f23a5c71e8a6691a310c407a87fd0a0a22dc279839d0cb20bcc1768afb160e2aac468830111b6284c72e887f14ea2c1410b85e711f5234645b89cf0a0a22dc279839d039226444e981a1044238441358a068ffb141445b84f3073a195c32a850105e60b945488a9b150a2a742a383810482149c21485a50c3617062288e348a4f170432c8655128903d645b865505f2141428084f305da0b942fd80f50602149c3fe88f711e60a0c0d0819f03920e9409c835b06ae0dc41a1855b0a260f74064816b11a22aa45808a53142218d4139838b12e9008e001802302e125c632c8655004a271c291899491ef10c4282850105ee0bcc5478a9b0c6a21fc0cb885b1ce60d0a3fec52701ea0c0421888b70a0a13cc1ce87fd11b6231c47b89138036284247bc9dd11d91e1e30687870e0d23b632c865511da0092467c1b9033d231e72e838114191ff632c8655151e2a6c54286350702271c2f38a948a4f03d418085fb086222dc28284f305da0b94548891311e60a0c0d0819f03920e941ad83570a4e0f742ad85128a4f10c445b8a9101ea2bec48985fb05da0b944798283034207240cf830109e614141d28357119e0be409c8a131556296c13980c9000605ac4b888c711ee236429387fc91e70c0445b850509e629dc1d281c91322276c0b78003017e23ca489c8b715562c1c2fd86590caa13ec27982ed05ca25cc574891309120a0c52d89a304e626145188980922722dc28284f3073a274c4e748fb841a24aa479c02100e5236e0e4807702de235e010800281eb23ec45b850509e625e417f88f311ae3a7c07a81a103920e941ab800312e225ec31a841310b6283c0b5838b0b8103d647d88f311ae3a7c4bc82ff0a0213cc21485fb116e141417682e50506276c1d2800306b60d5c46d897101ea03244bd86550c6a104c42d8a0f02d60e2c402891291af23ec479897905fe14042798429116e141446b81a103920e941ab89dd062319542828501136e0e2c508898706860c4473748d785fe140427984290bf622dc28282ed05ca09ac14189db074a0d6c22888d713bb18d44bd48d78a8a19544db838b11ae283a4edc1c9025e276c00148f38a0213cc214843105ee0bcc5478a9b1d6218d4479887f032d25e647d850109e610a42fd8431116e196432a850509f60bb4172839d090627344bc8e9f07b20a0c4e9897b0c6a104c0128ae307021f44476c9c70a4a148c4768ea7132925ee00d8a1892f3141445b84f3073a17ec17682e512f625e472e8381050628344e9c1c913a1273627d84f30bf6120c28084291d622a141c0897a91f7140427984290bf610c445b8a9115e62aac5838e8311f627340d081c9139f006c50949cd85fe22dc555850509e60bb4172826b050627341108e5908a2000c4ad83a5039227724e6c2ff116e14142798991074a0d6c07a80c891f72bcc2fd86590caa13ec279848315d225e422e826b139e23ec4e94991839205ca3bac2ff0a2510c632b8655086214344c8801d0eea2b824c8c4310a1a22dc32c8655003a) (q (ReplayFast.packedGroup 6 0x16ee1e18e868b3f0bf454f411d828e047218fc2fd063d023e0a5808e8237051c08d4119828e046208fc147023d0d5e17f83568aef196c2cf431d85fa0c72191c2fd06450f8618083e087bf0c041ef431b85fa0c6a1f1c30107c50f9618083e486ab0bfc1aa435985fe0d622bac6590bf115c632a86488adf19642fb45278cb217d2282c6590be504e60a281388a03195432344fb8caa1912279c6550c8510c632a864087b3195c31843a785fa1fe21d0c18105b61b8c3bb86ba86b70b6c2758e7d0dd10c5e36f82da85f30b6c37586e885ef04bc03a42f3810e0162176c08700e50b96209816588ba0d44055c71707a900962858e0b0e99008e1d384f10741007e00f8703003e0c040118025012f16945104025804a02ac011402b8a8a2442012c8b713b2025c45b802500362552012c505116e13cc1ce801f060213ec17982e5048200940158488804b0b9417982410a0a22dc279839d003e0c040158505116e13cc1ce802502ca0b94176828305f227241168a9d05ee2a1217ccb0d15da0bde1c087d282cb007453e402585ca0bcc12088b715222c2471b8aab12e625041358024805726bc001402591c22c1a00fc0230cae195427d84f3003e00942d088190c360a044c78484804b008c055850109e610a400f88b70a0a0bcc1728241004a2b545518add14fe08b40b2802b128e0e7429386630ade16ec4a64025803e0b9417982410a0213cc21488b70a0a009417f82f7074a0d6c4e18a911536280c1c5852685ef007c17282f304821404279842914e605947588a8d14fa140427d82f705e60bb4172894b132e08642048a95041e0fb44984025803e17ec00e87fc803f008c055801f14fe395400f8ae1116e2b542a28acf14fe009417f8ad90a161cf43a886cf0e7e1c9c38d88f511d6192c2288e5f1c11009600f8ae1159e22dc28284fb09e60e74563848308ba22dc56a8ae1004a196c32a87d10fbe15bc3ec4025916e2b54551854515b2142c39d873d0eda1d443c186cf11ea1f4c325897d148e15bc139860c803f009400f8023004f08fc086401f812e275c45b801f09f613cc2418505073a008c32d865911ce231c3e88026803f275c0128505116e13cc1ce80230cb6196417682e511ce0f64141812f00ea007c17c850f0f1614f217cca210045007e0978511003d05461dc84eb0e5e1d743ad80a4821b063c0b8402580460094055c5150d09009645b802512aa25a400e8eb0804b009404bc2ff0046196c32c802790da3a9c0864025916e141427982ed05ca0e7401288c313a60a0a012c4fb09e6120c28288b7073a1404214894f13ae0b941798241139a00941c08aed0df62a92012c50109e610a43e98a731d29008e45b802715aa009404b86550cae169430d847b158e151c551847f0a0a13cc1ce861d04d60c042188a7f05f20b9446b813911be08840114097916e009c56a8ae10a8a009418086590caa14142798097074a282c0a885a31546177411080ab14ee255a055cad50a8a02ac5634151804e025c50584f30a0a22dc1d28ad515c21514012830115a2140456e863510fe29bc0a88e5d06ae0d6c1b884510686216c28581750e761cdc3b6877f0f061ab43068153062309ac0adc1a3033d054656886590caa271c2f38ad8812f10c40138a7f039205bc0ba819d034622dc56a8ae10a8a21fc5378051936a054a012c431004e29fc32c865500a200942d088cc804b01440138311141613cc28288b7074a2b3c5518ad515a210c453f850115ba10a404b82ff06b6056c22880250a161cfc393871b07a62b641f683e91456263455a40258aea15b4012409795aa195c32a8ac71cba151c293850b04421cfc46f872704d61c1c30f845106a101460138311141613cc28288b7074a2b3c5518ad50cb2195457085450a161cfc39e87270ea21c1c38d86cf00a2025c17f835b08a20f541e984110bc2088456c820307da083432f409795aa15145638e5d08ba0d42028c027159e22dc56a8ae10a8a142c39f87270e360c4450584f30a0a0e9456e8635012e014417f835706b60dc42288ab502a20f4a188c431004e29fc0e4816f02ea26441108aa31186067413581a3040e1b3c3a886b110fe054c537415187d61f2c515405195c22b3c32a84fb09e62b1c2418e5d08ba26fa013c6590caa009c02885a31c2d03d62a383508157397446f8e2513c60d42028c0270862196432b865500a2168440c861b0bba176c13584510442104411f8a7d1cb22a32028c0270cb2195402880ab01ea0544208823f0bba05cc286851111c613cc28288b7074a1514188835b08a2142c39f87270e36006c1ea8a0e8623196c32b8e7507b1054605580270cb2195440940f5916e01444e740ab80a210c44c54051804e01dc02840a185fe26841ad405180a20bfc0138431116e2a444748a9d14fa2a342a2812f000602ac20880f50bae028428580f90e7e114450b40f58cb219542ee8221138102ae32c86550bc2382411089de80a3009c0288077847e2642028c4fb09e6120c28288b7073a10c432d865915222a3c54e8a8d150a11741c087cf137226ec29280ab11c9009e32b8655004e014403b85a5122901de028802701ea10c417682e5153a23cc14181a10392238a028c151122622dc01382ff00a20d5c0a889cf0a0213cc214865b0cb201dc1c58a0f1432104c188856f1102) (ReplayFast.packedGroup 6 0x220a556ce57193906460c8815c95570f4c4ed875c955306c400789a304ba0582552c009030a2a920eac1d502e52a9e0818c3e954b057414f815e95471354280491989aa246254fc26301812a7626484cf07c92a6e199830a952b072453aca7511852a462098734951f068414c819c951b0e1c1a84a8584b615d253fc1b714fb09e40cf40f38372233c02d8059053603cc006811c94f3068453ac16f033a0ae412b8a6694e30684533819c94df072c53582bd033a05cc0b7823314cd29ae0e581a094cf07c414c821c94c70fcc1854a5f87a6296e346871c94a7052c0a48009030a00c2527c14b028a29360e48072896312c41ec4a4b877e160c0f78576948f072c0b94a41888228f626782fa946318ec2ed4a2d88f60d62515c25b103215d42e58a209447174440c4a1b884a168c1f0463984ca18e250cc6c1034d07860f085928bb3134416285d909f5285e1b88356889b110c22680c48d57001c0028882822f045c335c00d015d04ae335849880ff1aac398807f0255284e2278574942316941f14a0f839625a2506c19d0576067a505c5970b15281e25284ab07c523a62cb8562803f007c4744799803e1e62238c01f08e10d4e00f83528a13007c74542fb803e142210ec01f05f5086e10e82e70435280e00280db13a527d6209832c93cb15dc0f789e3835e06722d9c9950b6527861f389229393272445f486b81c621aa4efc6b50ecd27762db83d313b725643b3472f8e5e0f4a3e2c7c506152766043805493af0fb44914143856e050a383c3e90e0d27561078946911708842088728911321c445980e112d9207640e888b01ca22224e9c0870065273e140819e939b198c4ae85310eca170a4e4c98301c221f2179c00505e5271e7248154936b16ac4da81549387117c1e949c187d20c2a4ddce3b040526e6088805c936f143c00149b3841202de0068111016d26c623e8358915717f445549af88261c324d1c1b1001e05724d0c2211321267e2dc86369337005418f49998012061401b474780121d1a4cbc00511d5265632f86bc931f084c0aa498b86023a724c3c281119d2616049896292fb0094015479b8f36164a4bdc5450a1525e60ba81a302a525d617f8e9c92e7104438d497187d21c324b4c1b90339259e1b186a092af14742894955809619224a7c3e7129b1bb4185494988ba0f52465c45d1195251e722820292830a040d0493d8a8e1a822b5c56b0a1524ee39c86630a611e6e274879a8d270ccc349493986ea0d5a498c2ff1c2524a61998ea0924b021c0028034923316142b849178236047c15080b4922b005c18f4913858e04e2488c5a508fe0f8a487c3810699243609a807a920f012c74047d384421f4a47ec3e708a20f8a47dc22102e123e600e8da491ef00746ce48f5803a2d92479c01d17c923b600d8d5491d70c0400148e9853e07a417d48e7949e293417d48e58bce14c2471c22d02d1236e1f485b691b308b410148d78852030a468c3e91899233600e8de2918f035405a48b787060d32440c01d19ad21fe00e8b9a830f061c0b7487785fa2492436c3e708a20f4a42dc2410181167e19e859e906b006c5d6481984b6149a409c26b11c1201e00e8d268ffb0f9c18647f980362ea23f2c01d1b7d1f8e0ca85268fc3002c18e447188d211c428447df8b4a0f923ecc18d046605c23e9c20904051f461a887cf8e2e0f4a3e5c18f02dd1e6607c8147022a14223c6c3ed07a11cd622f87348cf719ec37a478b84a60d6a2cfc00b0b3d1e0e1c0832c8f031aac16d422f80322eba113c22f044e0d6a28bc2fd0a2e144a3bfc0d50eef001c01b4773841a080a3b6c01d19a91dae66c801b17451d96110876382ea05c23aec5e70b691d6e0a4814501851c36386850a8ea306140b8474d825e01ca3a4ccd500362e7a3a3c18502b91d1622f8e2a8e87083c101470b8a3e1c2a39fc60f0a251cf62da873b8cbe1b2239bc18502dd1cd61a887170dd11cce0ba816e8e5f2564359472d83aa05ba395c20b0e491ca61f6820f12a11c9e10687259c96080a391ce3106991c6e1f483d08e1b25641e8470b802e0582383ce6707a11c0e2d782048dfb044407e46fb88be0d42375c20902ad1ba622f83d48283164c2748654827f04fc72940cf8282033a0f2c64f03c910e621c88348dcf04fc4a446e5800e24ea371c64f100d0a3e328828e8dbf04fc3f146598cb239e231cc65914d517b632885ec8bd719442f5410f827e043a31bc64d0c6d050e3268638810b050c0424081828602022cac6530b2903360a080cc81a30504068462b8c9e18aa314c64f0c51164e32985928d8f1bac36346dd8e661bf2355c7330d551b4e36e86d28d1b1b74346467b8dba19ea34fc7270d3d1a2e393868a8cf31c9c33c46cf8eba1c32361c75d0d851aee3bb87228d5b1e34392469d8f1a1c2a32bc7990cad1a263a887648d0b1d4434e46758ea21a22333c76d0ce9198e3c087448cbf1dfc3b1465b8efe1d0a2a5c7490a95195e3a3854a8a171cfc28544eb8e6a13aa32ac72f09d5192e39684ea8c931cac27546478e5213aa16dc6e705b5191637282da827b0bf4714412b827a04aa041c143010504b609e812c809b01344cf46438992241a320c65711f118c60a5893c8bf3052c47e45f785fa1f922fac2fd0ee517ce0a187e0814b194c05245e185fa2ae22ebc2fd1d09)))) (q (q (ReplayFast.packedGroup 6 0x1fe17885030ab605140a380fb12fa29243e688010b42149c17182eb05ea16944738a5d0bf627a40a5813b09fa0524521840506c624144b589a70ffe21bc458881713520a2425d8453087e01fa3e6ca5d0a0613f417e8301148610141b189050f9920062ad8621028a051c07d897d1492297428182f1029626f453085271442144c528851b0ab2179c52183631206200401e8872937b156c3118145028e03ec4be8a4914ba18ec52b85130a8e146c5218363120a1afa4bec97d06b1235e28184f5028a052446b497d85fe05140a380fb0ab629741ae83711486241418686f10e3225f44d2c621125e188a4bec2f1028a0bac17a82e3029216944738e3d07a124be2ab873e923b188430f85a11231241617882eb05ea0b8c1f383e91422239a455c5150b2e2884767860f0abd1ae60a2814701f622aa2adc145028e03ec2ad86b91471156e2ad8803837e06822adc8c314d605140a380fb13fe295c4018145028e03ec2ad8a610ad62992401c37f070e256c52446b9828a051c07d814b003227fc5868145028e03ec532855b14c23a0c52b81a1037e15ae2a2897c8ab705140a380fb0342156c0e881cb13fe006451c455b828a051c07d86b9033e06cc2b58a4905fe0d64742855b028a051c07d8a43146a140c17882eb09fa0bd4171851314ba168c4738405147e085c1f4820d126515ae0a2814701f6295c27a82e30a021ae4401837f14ca15140d081bf06a21c04717874b0afa15ac2bd4803828a051c07d88cf13de29940a5895b1492200c1c38ec69007052c0a38803137e25bc43a85ff007a00fc4de89050aba269235cc145028e03ec35c89ff028a051c07d88c311551ae60a2814701f6299476284f505c6140452b81a105e20bac17a805f03b228fc52e8a53146a085c106891d1492067c1ac8e8503460d742ad8a4302ae144c35985a30d6a1ae4473491d80be13d42838345070e0e8c497860512393b462d1842507c93b3e2cb85889d9b0e644ad48ab915628e2765c1e70b253b1617882eb05ea0b8c17f83011d8905060f383b902811e2e21f878a8b8b18d42e24ec986ea0d62763c07513fd1b6e0e5816e815702ac1a7407f855a01fc36d82749183117471548ab803a2912349c17b0d25180e45586030bfe2302455c8ab11453b16473845d14913aa634b86711d513b0e27a850707393b0627586710105050e26281429d7f049457f487b90f60ee40f3835b05b6041c34a849890f7079c43d4ebd83ce10fc12982951d7a21ee094812705b61a0c34a887a9d7b0a5425083b903ce10fc129835b09d6049433885f30206033a158c1451146051c15b82b1015a173c49f4eab8d2a1a0c21e8eaa9d77140c0a2824f0c72221a3cec50305e21e7475cc6370b72149a2e6c50305e217342934ea7828a051c15482af112e173c0564e11849e078c16d8e110d063a9a75bc5031031173e28185cf10313ad627a82e31d6715c42808eb18b421882755c3b71d531264753c103010938460f18e108d7714d401c44178c961aec20b4ea3828a051c07380e50c0620ca74fc14b028a1fc40f388a490fb05140a388a701c621a2435c145028e21aa407c14b028a1fc41dc83ad114a15fc44e480b828a051c0a4880b01c6203a43dc5f302061262137c14b0276051c0a4886510fa21ec3f6880d10f209bc138864f04a6079c1dc82f90ec2164a45ec87b01c222f274bc0e1094222fa408c145028e052440880e110193a56041866d0c891b5636a82309d27091c3c0c78102593a3e0a281470c0a17fc4e448a9828a051c2fe886b90d622a268fc4130f191e1e2a3827308c6267431a8786987712a408e4c31986230ec1f58d1e98630fa41f68c309d1707240b74e8784c215d2742c37106b13a0e0e881a09cff16843114e7d86b20eec4ad4e7986de26c273ac6630d5d39ce1df85769cdf03941024a7785fe29da0e1c1cd03860872732c20b1cbf055c1888204948309ac0cf4a078776169450385a50fbe29041f14e5d87d60f4a72dc3fb083a0f7a72ac6750d61394e50b84c906b114ee29d83429c9718ec2c34e4584d6081271ec411018538de0a28149047e0302718c5451c9d0c6e28184fd06360c7c00a84089c5338a456549458a06052c28381490062251401c4e2988fa2912712ce4b0409385e10582049c2312643488ea89c170b2c16689629c13068c0ab4bad829605240ba8038961b0dfc03a4b0b812a024c3e24ad187822b42584c25d04aa05c2583c46107a92c16097812101ee12a44414b03806200dc1e48630960300dc018844307920bea487c547121d2bfe129843f01a23a8c0414afb85fa13dc27c834295f30c0457bc44308512bd617f8e7e95e70bf427884ef06852bc615e8139084613341f24aef88c20f4a576c3e915d30f44572ce6506150a8e151864095c70e641ab4ae1847205ca56ec68d0de9061e0c280090a32061c0af874702e20b0412a801e9333002456a80310bf226620d8c1b115b32b641c3838b1b3d2b666d783831b492b5612c817083632f745ea838117ad003e0d8800e84b7096c10e400f833a067c506800e95a307b4037808e959f132c30b84fa958f0b2415f81a0957b0b0415c81a095731354162c2c509f52ad61b18308955311746a949a389a6244a007c00f0362268c5548ab502c11f4622e87d0956f11741e94ab5852e07ac10e4aaf8966) (q (ReplayFast.packedGroup 6 0x1eac27a82e31d9615a4082410b877200f40d386c50d060212083c1450f5613d4171854d0b0204162808a690ae1016e0a5814500fe025407087f3028e194c32785bb117e15442a988b300b600fc4f340fb8296051403f809501c21fcc27a814705c6077c0ed81e7103a223c2dd855301f6160475940fb8296051403f809501c21fcc0f385bb028e077c40e8555116600fc2a984530c3e180c46789fa80cf051403f809501c20a24408813b028e0bac27e806709ba10cc21f843d11720c4c45685cd1d7602b417c879d0bf60f647474067828a01fc04a80e11022051c033824704a6092c44b83131126173c05680d308a63a5c74786e30f261e243cb80fb097e22e42e88eb681f7052c0a2807f012a03843f9813b0e620ee431b85bb0b72156a069c50305d613f44628e7f07b1019e0a5814500fe025407087f30512204409d864505f23a0416d86c30d9e13a43ca89090d2a3aac07d8e1101a6019c1ad81070931019e03f809501c2051444388ad02961fcc144850705ea136c08285930b7614e42bb810b08a618a4301857f0b02019c45a410b8296051403f809501c21fcc1448811028e154c2a8881d116600f40d486a916160db2082c05f028a01fc04a80e109ea141c2b4838d074a22d2069c13b012a0a2474080fb05f21e5432284e90cda052c0a2807f01c21fcc27a814705c6034c04084db007a00fc40e88890aba155422985bb0c523b2c2fd86030ad2140207dc14b028a01fc04a80e10fe60a240a383b3077222242dd8555103a00f450c40d38c8a0d6c336810b010102560a4881501f60c4c21f865101a604140a587fb028a228c03f813b012a25fc0f383b91d7e21ea04ac14511461f1c03f84f5028e141c17a82e3012a0adc15980ad121616042bb810f8a0215c4084c5a1144102560a4881501f60c4c21f865101a60254082814b0ff604ec0a3850705ea043c290857702120be410c879511fe00f44fc805b0aa2114c250862a8213052440a80fb062610fc3288095020a052c3fd8145114601fc09d814703be076c47f890b021215542c0845312da02b4250862b076613144aa410f8ca207942f689830efa154c17c81df11fd03ee0698095020a052c3fd814900fe140c178813b056227ac2ba8521049a25fc32c86ba81a7052440a82530626091c07d87c70a0628aa04ac149102a1f1c2818095048e094c07d8a2b0625025617584fd021e260c1ec8149102a1f1c28180d3012202544bb840f0812146c2b940d382961fec14a88ff03be04140a4881500fe04ec06984e509c210fc35483130cd20ac416d40d382961fec14a88ff007a077c0a488150252138c069412982961fec0a48815052a23fc09586a8821f052c3fd829511fe00f40ef8149102a12840878313087e094c09480911c161b9a094c10f062616a44bb85ab1242052440a82530252052c3fd829511fe00f40ef810500fe140c17882eb09fa087c207814d061e06a44b28eab0d89043e0a587fb052a23fc0ef810f12fe193c0828149102a01fc28182f1027615d415886590a6a234c4b2824f1d560b6a094c14b0ff60a5447f81df021e25fc28182f112da04a418985750cb214d45d688d28253052c3fd83b3052a23fc01e81df020a052440a8145114601fc28182f105d613f42d585a9087e094c49089770252024410f840f029a0c0c70c41298942193c3738129027d0a56082814b0ff6052440a850305e20bac08484530942086416b81e303ce234c4bf86590aaa0c4c4b685ab087e00fc4908159043e02444b142198212114c250814b0ff6051445184f50a0e043c4bf855512da0ecc01f82190cda1b3c040836b00be018c0328345121625bc2c183a28433052c3fd810908a6043c4bf855512da00fc0828149102a0bc417586a30dc23a6404882191241043e250864f020a052c3fd8149102a0514451807f0a060bc409d81471d7a0ee4189857505621484052875f0ec213a434182f90ade091c46980fb0c72173c4b280ad087a131432a4109820a052c3fd8149102a154c2ae897f12da00fc24f81090d46043c04882950126248214ac2f105d60862084c14b0ff60ee40f384f50a0e19b436784e90be60dac2c9805f070e0d142b483a312dd041603f82d105a60a44084828d020a0a5447f89211306154c4bf814b0ff60ee40a488150a0602140698683087e1d7c18985950a423a1a126c1e70772093235cc14702961fb4432807f03be079c41f85530b7705140a3887901c222ea2b7c24f010a042417c455b8a060bc42b7814b029214dc35d431380fe0c4c4c0445380fe05140a389c88637140c17882eb09fa024404a80930432102448f431981c2214a189c145028e22f207dc07f028a051c49f889501c6215a03fc145028e03ec03f88cf13dd01fe0a2814701f6156c52e82f105d6141c27e82f505c6052401d86b912fa01fc1be82fd0a3626942d285a1147e239c530831b06260c6419080150182287411087288633140c0a2814709fa05241f3831908120f4438e80c1015e1b4c3e943138a0e13f41be83130b76114c0a381490e2a0f441f680b11439114e1978817067a294218dc145029238f203fc145028e03ec4be8a490d72156c52e82f105d60bd417181490f9a200428685a50b42239c530807f0636114c71e832f07a21c5440b83a714a1205e2f389cc88a70f9c1f685e11439) (ReplayFast.packedGroup 6 0x258c1bd80a3113d012e0a2804b110a052c3f8805300b601fc27a82e300ca0ecc1dc880f113622942b885010aa23ac2032c80b028a052c3f881e3028e208c24a87a904a610fc328813b05d613f475487950ec213ac22d84b70dc6227443583d90c1e01944528a2100c5019629280a4809705143d4814b0fe201fc0a3850705ea012c74f81df03b62074446855511360ecc06680810b0215da025c05b028a051c411849502961fc4029807f1016094c21f86510276012c05684b900ca226403c80c7019a0ecc1dc83ad1136229444e85550aa2292c40e886b111a0a4431482b5120d033603f805b028a051c05680c70972208c24a8053101610fc328813b05d613f439887930dc621ac1ec86230b4a0c6c06740c785d613f42fd83d9115101e60a2814b0fe204ec2908539018d01961db80648097016c0a28147104612543d4814b0fe2014c03f880b04a610fc328813b009601e42908081018f0544452408189ea0b8c2cb810e80f305140a3882302961fc409d850705ea01e44528577101e019203cc13b0772019675484ea809705143d4807f00b6202c02984f505c6137c25b84b5113a22840258063114a01942b885011d86174c03c862080cb05140a3882302961fc4129843f0ad23b2c754876080c7141c17a857f0aed012e0a284b51142137c3d484f505c614840258595114a165c2b885d31441012e2908145096e227422d8147104612543d4880b04a610fc27a82eb09fa0b8c3ab8759009639ec37185eb10d616e41ec892f123222ac2b8405380fe016c02980e50292051407188a70f52140c17885270aea28842e585c9018d014e02d807f0a060bc40a58147010215d403180d310161fa4029806507720edc433853510b901960a581470fd220dc0f180e10105014e0a581470fd220dc0f1824f028a208c17885030aea148409d82eb00be0194092886101f6219c32980a5049a1d7c3b0869500a603340c18091029a084410f884681f713d42838597074903860a581470fd220dc0f182f10a0615d429081490d061d7c2ca86bb10cd034e178850300b615d4290807f029605140a3814901ce206c06986bb105d034e0a28149028e01fc02d80e71012052c3f381e3049e0ee4052875f0ec21a0c029808300320602031c07f00b6020417885030aea1484031863901a6052c0a281470fd2208c43381e7077202943af868300c2020a069c2f10a06016c2ba852100fe052c0a281470292039c3f38809105e20940f383b9014a10f43af86830dba020c00d8336810305140a3887d01ce20c2031c50305e2051c031865910d1018e02d807f0a060bc40a2814701ce1964418405b80fe140c178814b028e016c43287ed00c6078c0f388390b76020432c83128103016c031814705ae0524406843f01a2016c03186b908a6051c0a587ed03be20fc03f886503ce16ec2aa8871093a0ecc16982d9028a20b409d868f0d22012c32586290986020443a4095824e39840684079925e0d62031c1470296016c3f68145105a018403182eb09fa01e42fd83d880f3140c1788079020e051c0a5805b0fda02540a48aff101901e60a3814b00b61fb404a80830d060524406807915fe0c4a03cc063028e016c4328145105a0ab43d3813b00f2038416d8287050a20fc429855901a6171c28940e1828e016c43287a700fe0514329864d13da16ec056860f0a9a144a03cc149028e016c40682470496216442985cf01a5018e04a814700b6219403f8145105a0ab40a587ed01c2136c03c80fb015a018c041867d02161e5c4cf410b828e016c43284530516193c0a2882d055a0524406850305e204ec34182db04a6041e293831280c705140a3805b105a052c3f684f50a0e017c0328875074a016c0a38145105a052c3f6806510ea018c422807f01f602b40708079012a21942b4858302861e6c2dd40fb828e051402d882d02961fb407d8875020e018c42285851d69041e02d814708a603840a284db10ca0a2c327882d055a0524406813b1d2621642e7831304a61e0207dc14700b6114c070814509b62194145864f012a20b41568149101a052c3f6813b00ca3a4c42c85cf0626094c74a407988a605140a3805b105a052c3f6886500fe13d417185fb0bfe189c04080ad10ea14040328a1503a201e2070c14700b62194229828b0c9e02540a2882d055a0524406814b0fda01fc09d80e10bfe02b4040887500ca130c749878b10b2173c18940818bf613d41718145028e01fc229805b10ca17fc05684fb0a0215a43d3850305e2020413785750b8e2882070c14700b62194145864f028a20b41568149101a01fc28182f1027618a43c487950f2e0be4123825310b20c4c2e780ad098a3ae204ac14700b621940a2882d055a0524406814b0fda01fc281813b09ce138c1d983b9075a22242dd88750aaa15442298841010218a43ca82f9049e091c129883910b20c4c29b8a84810301fc27a8145028e0b8c2fd85ff00cf02b42bf850080b701fc0a280951022038407d805b00ce0b341388ea7062610fc04084531d2e1b8c082c78f0d220342040c07f012a204407080fb00b6019c7538313087e05140a382af015a0aac447814b0fe60a2427a813b0a0e041c2dd83b9021620742ae8559116600fc24f81050ebe1a0c387873101020dac1c2805f068a22d42c283a2820b052c0a287f30772))) (q (ReplayFast.packedGroup 6 0xde4046805881c7038c073882101ca224a073c0e70631038e423892101c62242206c29b0239102e47781bf0e6605521ddc615053a0f621dbc95b1cfa28f21d9cc030a8e30521d6c233153e05c21b6c36d04390e8e27684ef081d0e3627c84ff081d0e1631d861a86db08d41adc18b02e10c7628685870a9a186a189c3e106260f9218dc149028e02ba16bc2d7171a082c5ef43138946103a165c1a30596067a187c15505f326ec35841bd859214020ddc1bd0376087216dc4c9141e03cc1e083a485b31bd4159c8ef0da60aca16bc20d04262dfa169c18f0db50b467248e1d0cbe055418585290b690b3e39d85b6859b18ec2ee42cb84d6390a15ac6b30da20ace0aa817511f6080a158c7130e3a3924157c6d31cc90ab625184ab06b10aae06e8036852b08343e2428f845a3962144c20d11b10a1600680b484e310741f0421f843e2eba137c47b145a281c4ad425b820e075412d810484a7103427b840a849f1f3c1a7424d841a0552123c3e71435087e00e8ba8843300745e64211866625320f2c45d0a92248a0f1c26b1005077e20882210bca177a0edc50f1c2507560da8a7c8353276c2da418784e611844af41839246060635f815988a20d741ac4151835a07140ce4143830a2662042c3bb010905061b88e528277071c0b7412994f205ca093c00513a5014e21f8052824b00344dc410f952a0752085c14514dd041e2d08952820b168451840fb8396163a070c4a10dc5034e25086de80b70afc02d40cf94a6061a066c44b0c71031e1338a12815b111451140a5857e2b3a051c51f12290136257804c812b165c29f408589f213fc1de84090639020624b836a80ff1234276848a80f308fc0b940678876148c2f54065894e0f62031c29d0c260f6202dc61709961402029c2530bd5012e27a8145028e0b8c03f805b009603940738065015a018c02984db09be12dc414806710660a2c314879109d23acc0a3814b028a1f9c2b4857f1d9620ba033c145028e01fc03280ad00b6012c07380e50f46019c30785130ab2067a033c2eb09fa0f62031c2eb09fa17ec1ec8ea280a705140a3807f00ca02b4029805b009603940a480e7101210fc0a587e70ca213d409d82e300ce0b2c155881f00f2018c41986290f261cc41dc83ad105e20a42c0891d0a01018e029865100fe016c02580e501ce05140a48147101210fc03382cb00ca02b403c80630d8e0b3c0a587e70f4613d409d82e3010a209c04a80811039025602081a6810b15740cf4079828a051c3d182eb09fa124c2488833104e24bc1ec4067828a051c03f8065015a014c02d804b01ca05240738809087e052c3f387a30ca213d417180670ec201e440e828703be018c2718493092220cc4138551105e164c2b4892f0a01018e3ca81450276051c275862900c620ca03cc147029605143f3813b00f213ac1d983b9104e15544174079828a051c042406780a601fc02d804b01ca05140a4814701ce2024129814b0fce194409d8079103a019c042c493092220cc2ae882680cf01fc0a3814500b6012c073813b00a61944072814b0fce0524404825300f2207403280ad087e1e8c27a82e300ce20cc040c5530ab220bc0a085690e7e140203cc28703be0be2033c05300fe016c02580e5028a05240a380e71012094c21f814b0fce194409d828b0c520be43c981e703be1cc4417881d07661554413406580a601fc02d804b01ca05140a4814701ce2024129843f02961f9c328813b0c0a12e415780651066124c14586290f261e5439882f907660ee40ef8827105e155440e406580960abc02d805300fe03940a28149028e039c404825302961f9c32885030276141c0328491091e209c41585510aba20bc40e8287049a14842918825061e0d0a032c07f00b6012c07280e700c612e402981450292051c4048253087e194409d84eb0d2e05140a4814701a22022031c147029605143f383b30772209c2a8882e809701fc02d80650096038c0a3849110be123c431814b0fd2018c4338053101601840a581470fd20ee40f38253087e140c27e80830cfe1a0c348875f093202940488523081e0c3c42e40658296051c02d807f0096038c3f4806310ce0ee40f384bb00a6202c129843f0ca204ec03c40638296051c02d807f0096038c3f484bb00a6202c129843f0ca213d40a2813b05c60254033883700c613ac39886710d2e1e4c042883b03be020442f855100ca21ac42085fb0bfa0d6c05682b30a0216044214085812a051c4058253087e0bc4175855310d60a3c4238159043e024424c40818296051c3f481df00820212032c095028e15542a888410c5221aa031c05b00fe012c071814700ce20dc0a587e900a6202c1298651028a0ecc1d683b710be218442e85550a7220ec03181df015a0adc063806480cf01fc02d80e3012a052c0a387e90976014c4058253087e194427a814502760b8c04083b3075a217c430855110d6028c2fd85fd00cd028e071814702961fa409d880b0976025404083b310be15444358555108204143144095828e124c248886b0aa2217a040c1e300f3025476040658296051c3f4813b09c60ecc42f85550aa2210443582f90f2a18a2025c05300fe016c4058253087e140c0a58145028e13f43f88823092a012c05680cd018e0ecc1dc889b114a15542a8881d0c3e0a4401e89fb0872) (q (ReplayFast.packedGroup 6 0x2b0c43d8ad287170e0c1c58ae690f70e041c38a088003000428948798686100a332ce8d07e6199243ac01b15410e162d083848807052c0a480328803100420182fa90e71bd437886b50da61a2428582050c0216da438c65f11b521ae1b18e229033112c40c486988920f82433c343001617d2432c44306851e5616180c48d5b18c466887951ba918c627c8de908c6334a27cc45f08ba3372232c6490d5a11920aec9b702b9047e28f815c80930a9402483cb09f2047a1e5c0490c6107ee1e581fa90c709f40d0486185861cea42fc2a5043a07c40f9803090bb0024475485987da297c72b460d87da263c7468e57013e16dc0ee8293034e34fc070402b805618d430641d383a62b8242bc3e70169214e00380d51605211e05780b5095e047a422ce6f07a5210e5ce8c0108c6304a40fc1cf103d2106420884308be11846e648439b9e118c6e34841999e331c22e8cc4907320e464d8c9108ba323a41ccaeb08c6118469846c38d86361c65284631ae51b0e361846108ba328a361c6c3195d1d3e15688388c1b18343c2874e8adf15bc07b483f907635646af83ed188120ee41d88d1188d20ee1f983eb1b0507ee0fd808e8a7b145429e46418ac6157c1538640907311041db483782fa0552419c363069d20c606d80c4905f165c2c3482d82ea0c3a415c20d040608844a5482981ee133407e482383d2208a39fc50d0e7d1b7e1a286de904f0bfc53440e5800a03920a1c2ef0285025628a8094904b05240a380b1143d208e07f82c703b1208608880f685e725e4179481f838a087240ec00916f5206e00380091865205e1f5820b1017202c72b44df949e137a354c3e90d51077e1f4820d0b6a0f440ef8202902b080c39286d103461cde35a87368d53083435481598e3a1bd40ac481185fe000a37cc413060b151c1c0850b0e1a1be43c183050d4114f62cb853c901f0d04501480d803a340a405c6750d161ac4404c6d11cc9043e527810e9007151c2fc480186661fee2098ae8831b293c0e488c31d16067413f818d14cd06ae31281aa8e8f1c7437a83e902b106ae0d1856682772a9452981850e8e06ac09d47f39a52151c69247f18366273a36cc19504d109d636c82748fdb17942a147e987d61e5a3f3c3eb03c9193e38e86f512851936326864f0c0d04ee09d821c8fa7258410347cd80362ef23e3c41307a11eae00d8bd08f5300645ff47a3983a151c604479d83a23a0c1cc8a8f121a0a0a39fc73f119e3b2425380628e7f06e439f479b86c638aa16dc2db1d911e5e35e870d1c3a23723cac4611bbd1e4e6b585451ae11e3e6a985451a991e2e69c85451a651b7e36f854919f51e0672e834906191df62a385491b6d1dee0db8277033d1d962cb85408ec30fcc2b947598a921d023abc3f30eb91cfe1ba85668e77095c12047379cee159a34bc5450d2d1cce46487428e630fac1ab895b06ba11447338e5c8e53184c2b3471784161ba635487408167140c27e840501651b9e253855e8dc7083435446e1974e15145d046df8a8e151467346dd86ba158a36ac20d0d4510663908418830f082c1f581868d8b0fa457285ea88db0dcc23683588d87117c6be46bb98a2152462245718ae2186a25fc4bf02a91ae61f581588d5323bc3698e5e85f30be427446a385661d0234bce4f0ede171221cca5308711a560e581288d2338bc30f4439954a1cdc0c2874702e2057c0f482c108711a3e584801e8d070afc2b8467f80322e0a33dc019173519c600c8bd48cdf14546eb466d841e34aa334c01917e519660d189ce8ca70bcc0d1866e8b0b0b242c28aa286b708cc1ad4437886e0cda325c21307e6127e1b1849e8c8b05d44e3463987e6395a31bc5470e81085658482148c570e1c6f145cf8416173a313c547070e38d2311c45f06a21c5c72e461f8a8e142a30bc48106b10db60e0836c81670524175814705e2085c059436d838e0db2307c08700ad18164ac877082b30c340ac83d28c0709fc0d045cf8e82251c47785ce8a4b14943a045ff8c4a16da2e5ce3b0b9517f636a878881a31af470e853e80a7014c3bd80d0864f0c9c18445f988be142c71a895906561ba22f9c1d112d117b628a8ce08bd70fa44e1449f893e395a2e9c01b1761174600e8d088b9f1d9427445cd803a328a2e4c51d0b91172e7228e828b93146c64545c780362eca2ddc01d1a1516561f982d08b2719ec02345838c76188a2bfc6870d9115ce081884e8233046414d856f854a067a2adc0310bf200da050ce8303a20e64050455384162cc22a8c3ed1cad14fe1f48a9a8a7305d436d453795fa381c6c5810f182d14d600d8b988a53072c03c452591de13a2276c48112b513ae1ae892889d3082c0aa4487803600745e042af91de0aba03dc07b099a121a273c3991d0607444ad86170b1d139600e8d0489c7082c15a44e1883e041204ec0cb0139137e0e48a751321137612e819689b707244b444c3847e05c225fce55013912ee107809c897313b427c839c893f2b74186449987e61afa24bc3e907d631ba24ac1b905e5124e3598e08880f1104203411d80aa0164259811c891b03544a589a30181122e08880b088b7277c2da4453842e0a8405842db86ea0b6c49c443996120872219c441081d0de6135815b82b6055a18cc45f049d0b6e2648a0f05b613e41d2429f853e039e14b819e81cb) (ReplayFast.packedGroup 6 0x1002381c553041e083459245e18b460f920d5c70303561cba200c5e113360ef4200472f8e5e3a32468c51d001d0cf613f821c864f0d8c19386a083270b9c0da889e802f064c19e80169193044402a48c58602168c289404d8602013400148bf9a0a34341998d068b6708342d948bd98b231741f48c52917730dc63e820d18b1154e5a3855316c1111622184450a7922e637781ff121d22d6346876890d30ccc531414586660512056c301020a144c08385150a1a02b44348a848cd7044433548b3932a1d72381c3ed0426277230ec6250e3238ec2d0863b070a1874228826b0e060f4a418c41d106122c60978e9a915b3a44090829b1105141e2a48506915710444a548a9895e1012390c3e91001133627f8e268937151c5464291899a244a091c1230822032209fc49b007a0a4409f44158c8e1c8420a438b83d60bbc170838a8a3f147c21c48a785fa1982445c5a307c60f84233841b05f509c61fd82708993135c53b408581fe03e414d8aae80233b2449c84c906ea0044443851b010a17d422385d705f50d362f3893a83230e1c2a383630699058612a824105ba085a0a4c1b30292067c0ce8161032207ac445472386c61c8a11ccae104720b1c0604423800e03541e440b181aa02d40588b09114d0f2601b803107920d0a150c0d5000e0f8c1f080b50162108c15084a9042e0974201445388a602d2453c2a1042d116e22d830c914b1144711404d922211fc4e78281009a03f244fc19f033a09f413b889e8ab3156430e48a385023a0a450cd27041a379244bc50d08fa225c1f240ab8a1a10940558a1a913f070410e489d932a16d244dc4251bb9226648b80b0912f143423e84fd07c5225631d8588912707541b6489185060aec0ce42c9859213ea1a9c2b906a5223e14e821c911b084c1f987b88a4f0c0417f84cb0905148e26b84cf018510de132821c80cf148c21b8066882f0f3c25a8416889f133c06443b9889e099c29340838772020a210c5a308420f92445c2970576087242bc20910ad0c5650b851b1d0a0c54443488589da25042408281123921f609a812f00e2068443dca8f05051d9628a876490f3112c1de82fa90eb04bc06044d389a610a242fc4d30181216e00e801917f91bce37981568f2b1e5409c483d9a06209600e8d16903f30c468e8d3b07e630da402c21316511fd6616820b19791d6e3ad820b042636d23adcc81041a316a3a7cc5f041a32123a2c01d18dd079e06e821c825704bc07b40d38256034a041c1e701051bee09780c28d2b14f457a8a0a8adf09dc2b7468f81aa030a2c1c189031608722a0c5a10b05025e18080968a670b9c12e88468a331104214450788ba38d20aec38302b90f1e1de83c71c9500ae015868e8a0700ac40f44018056100227ec02b0e9d0ede01583b689eb00ac42f447180561a52007c02b001d0db6015836c84df00ac137425b8056096a0ddc02b0375100e0158b00838700ac0e1438b805629c21a9c02b14cd04a60158128803f00ac00f434f805611c218ac02b06a50bee01582fa843b00ac10e424f87d2093a17ac3330616387c1a8411f8892031c2ba8237018902ae11f81710bbe14cc13284490ae9028e2a4845d0155005e00b811f0a32028c2aa854085d7151c3a242e3870226720b5c45d069d0596031856082bb15240b2414b8b42177a0a4c1b302b9051e106830e828b0fac57440fb8012204207ac00b102102ce1c3804b8a8e1bea015c145005602cc53d814b149a012a059c02b10f900fe41e803f0fe9029628d85668097281443a802b910a02cc0a4814501860304180802b00960f740d0816b14422512015c2f5016605240a280c3084a216c50480c10442221427a82eb0a0e0b8c135802b01be0a0c10385a50da21a2c717814708a211ec0528ac3073e03ec569838b01e9051e06f82f5016622145298a6d07c60f9c0a38007000a289c4fb82f18416395a0a3c0b30a06141c1788403062a0d0a015ca4500be2b6c1e684f50296051428382e3028e1144714847f15860e7c56f84fb01f61524569838b0c6a201401542f585ea141c281882509fa21e217ac4fd029605140a4888501820bd4445807285eb05140a480c1044213f44a28009000e05d417a44fd89fa02cc180875b07ba2882178c0b305e2052c0a282e30292030401880c3031e21ea27ec82501660bac171804b028e0a0c2d287df07c61094446850305e2052c0a284fd05c605240608241031e264c018488d81660b8c175804b028e0a0c2d283e3104a140c0a5850709fa05241a189930065216e178814b028a0b8c0a48a4d10b50c56025830105d60b8c14185a50a260c541f142f580360bd217cc20b05f10bd64fe8a0105ea0be20a3c145028e03e2443c3710bed221605982f1028a0b8c0a4875b018221ee2128240904b02cc18dc3010cc10bd64fe820b140102ce44380b311ae38dc43d40b3911a235c443814502922214060823f06360bd400a80b285eb0bc417582f505c63ab218dc887111a221446b81450292030411f801d104a0c6c50f488d910e235c71b801d1525222e0b589449113001c05848879596051c0a4888701660054058831b86360f9c104814502920304061822108222542443ca2715962b5c442c1450292030444580c28167140c27e8405028e05240588013016521f600e8aa090f70074544438b8716))))) (q (q (q (ReplayFast.packedGroup 6 0x1724190431f868a0f34208831f129630844eb88390652033218fc23f11ad033639c86f71c1a07fc0688c8b05fa006c00e8b931912002c2e480cd192a29a43968c9902ea0d32066c3810f06243c4fa841106ba326418f84c3047e03340a5462999361524287892906c6384c599462180362e4a25fc63b020a11242eb4407841612fa1ebc3d7080d06260458189006118266b7801b179d18161c08966826704cc03a4601803a123a1b5c36b1aad10c626a8430825b19f4353812c8bfb007465945f78f2a030a2f4cd530bc300746d544fd8b460f8c27e85e0858b135416245d78bb62a142f145af8ace16bc2b245d585d207621c7c5a3111611bc1f1435586aa0e3c48545b7877e285a2d7c515149516ae139820480cb146c4328e8500ca158a1c8c51b0c810a9e1c8891280cb0a9c03245939ce6285a206c35706b20e3c24e43c3896610321a1c3c3068513c631084f10c3515b60bd82f886ef06fc3e5433986ee0ce400585f68a972c4c00d8b4c8a6306cc385452f8b4a14ae17e8e708983286c21283e7114a1782162c5d50589127623788fe86df0dcc1b782fa886f164c18443ad875a08721f8c3f10a0610262f7819501290fc6767863d0c7e2bd434a821d04ca1d921d8c1751d150ea61b888d31d0a0c8c2eb840887130e24493892b0b5224b21c4c3a9071226aa1d4c5ad0b5e27121c4c5ab135901060f88436807b00f43f5804110dd00f601e80430ffd01ee5718ecd073212944e8807a86d7358c22e8d58868f143454e4335855a111c17d433187d61bca16ac3e7042106a61f481a90e350a2e31288da84630354444417d87d21fea040c17d01022d7400d84df162907864f1821c82fb02040be8b48834f21a44ef875682fb020400e8b5c81631c6c30288ae8103020428d80b111ea2d2a058c0810a362d9400d84df162d020604080b116ae00745b840b181022dc426f801b164102064a185150dd6143c28d820d010202c40ba817d0ee61b24168859507d2069c595817f8a1a24720bec221010214543758943016205ec0ba8171169902c60408943041a1454375850d061e055411086b10d1202c41f3875d0b6a07842f2817d0bbe2dca0bec42516e502c628a86eb12860204106830f02aa1ac471d8e4305521a2435986b50a1e14344ab80b1079a05fc0b1817d061a1d742da85b70bd20a2c4da8601093a17f4314417d87e605f2058c94301020834187850f0a1a255c0f083e9016205fa0f0c5150dd6250c04081e1066a08340aa86b11c76390c34486b312b21ad418685b50b6e0a2c4da8601093a18a43c886cf06d60d241e98b6a81630fcc1f48b2f000e02c20f0c20d02aa1acc35a89c10f8a0f9c531850f0a1a255c0be8b6a82ff2dac50d8b4d045a2dca0bec50d05422caa040c5150dd6143c2868957066605fc4e0886906160f9c040801d16a20a84593408192861454375833302fe0c2c1f883e70662272c43489c1041a143c2868231061e1c9c4a3817d010210441f081a79d3a2cba040c7730d9a235436586630dee0cb41a383a901021c44387869d0ebe069c295856d03c1069e36383b10ca216a40d382d50c92130425b83890c12152a0d3c6c7034d0ec614381a68463058c4a185150dd60ccc0bf830b07ce272c4e0820d04421d8c0aa86af0d62392437b86631c761af4298852f0bca17a42f383b10d821044196834701021c3c72186d7055208c2360c50d0bbe0f845bb417f9286083428a86eb0dea1ad447786d302aa055c41b8e430ee605ec0bf82870552069c36082b513e627c474049438a1e14344ab8943128a007459f49458036137c58849438a1e14344ab8b42927f143c053493b800e231a497c019003a2c62490c0cb0181247613884228dd72484375891c9243006c5b646eb803a2db22ccc6eb01690c76056863b1c96106c18e8599069d247e1f48796923b14545a984df16390cc61f783310615246628a8ca6911f0aec447458b836a067a20ac25f003d0c9625e8325085e105202dc58b00b523a628a88e8922f160c0b749159cfa0d641b982fa92270e5c17d490d803a3232037c06f00b1242e1ca82fa9213098c56a4463921236cc2318dac9213117c2308db085f308b417c482d844220b2483c45f0c4d051e116817b028d2116422809e920b0af40394501958e1402481c891033d23fe23382fa83db07a40f6811c918306840ea81c28fa308fc0644417885a105a1dac5491181019e1da80668e5f15243e8425b82a2096a172c3ed0e5d0ade2a482e4825b0adc09648c9801a232228fc00b0a3d052628e814890cb146c4c443bd877a219221cc00908710d4e12b83528777129c1dd44d18bbe13442ee48fb8382278a475c1ed141a0762473c2c70582030246bc01d1911201600e8bd48b0f133c268858e898b133c268858688770efc2c7412d898a04b2033c43b00cd15de03a839b0aed1c0e1f589ae8d0300746364053845a014a247c66d1b4e1a0468b4417891e105a341c39909d9154e3818553100a2d02323c4bd0c8d0c5e12b8263018909d613a83168cdb19b4105820d18dd19b63368c328c8f10bc19283ab08331064323447988f20bea2bbc39305f513c6268868283eb07d42bb4485803a330a1bec01d19a508ee252848509e20df211ac23b046a0872167c20d059e390a469c3710a36221c22383228803146c1b88a170282) (q (ReplayFast.packedGroup 6 0xe1c0aa83b117350b4e51080b119820b4c06686de85a71b5467f424783be025c1238cc6858b22dc5ce4247815a091c1698ce8848f33ac6698515016202b465b820d031a2e741c185690a8e091c011896714421edc59d8b0903aa085a149c01b1749093600d8ba0848f151c1c389670d422cec1ae823283bf02b40588c991922025c64d8c8d028e0b4c64a414787020ddc2b540cd858a291a056c0b1019a02b40ef8147195e32ac22e854913ae0ed4611835d002a27842fa414783be03340568147194a130c24441df816203340568caf0a92051c64f81df049a329464f8caf194202c42a482470421077e0668c9f016202b4657854903be093622e88f11955077e0668ca5028e168c18080cd1232144a056c1470b4214ac05680cd191209340a385a1193e32ac650853f0dea1bc436987190d12077c64e40ad819a051c6528485019a051c0588c9f0cba1684650801b172a0a4c2a38ca90c7602b418e81d108360d3c44a424d819a329c0a385a1049a14ac64f424d8b4202c41268cab07d2288465087970a8e0fc4654424d812e3292066c4bf0a2e051c058840b0c7a033433e863d02f61af472485fd049a0d3231ecc9319e233d465c820d0a9211744a38e4f13ae088438c8c2b11560f52205c40b090a051a2f2c3810a0d033664680cd192d12fe1be85170816051c25f84898b46286c21283fd07f20f9428f8488897f051c28b840b016224343b6801d02f6168c50d84250c7a12fc6138cd919ae263c2cfc8ef0c6d147e26585d68a2f17942058147016212142cf44c38b46145a242c5a10a55102e242840b0986147c31f464184d6233c59c451f816211742a4851e8c5308341f4895e8a3f23c41a644c3890a051c261837d0816051c05883010b46144c314863f0a92147a314cc8d0c52324a30dc35d06c623a40dc8b3a8c0f0c042d18a208bcb051c261c515118a0df2205c4850bca051c205890d0b42007465984c319b21acc35889591c761a240ef45e5828e102c48685a1144202c42f2854711020fc653f863b105e3b3c0e881c507e117b60ca80308bcb168428587411c9e25643698689003a170e65981df19b10bce17989248b6317942d8440b86fa051c205890d0b42170c21280ac869f15341df834f0c350c762d0831c8b8702c444085470a3d16f61b184c0864738e41914147914e051a029c43f00a5167e31f84f383ca0f9c2cf42b787020ada136c7650fc614f20d4c2091275051e2e181a9028e09b405884f3195e0a5465044f3828e13cc13645b381aa02d41f381e489e702c431f854908ba1d64727850b0da61c647178e5d10660a546138b39001a32cc49185ed11b10a562a482948623282c55c8ece852b104c465426d8352051c0588295195e32942a4830104da1904653426d852a051c1368c8885270c0470985cd166909b62908caf0162152451d8a371956327410686bd0eb23924369815703460894520820084570d8c45b4225841a152435e8e4902ae05540ee8e4f0f0a089411583a1052609b42d985bd0c0d0a56279837d028e243414a80b10cfa088418885fc852b051c05886a7052a1b7a353c2210602007466c8cb313aa1a7674e8c2686231db43a088ef02f6054c18888de89e7051c279837c8d2b0d8c35f44f3816213cc33ec5490c7d13ce48680b106020064279419b8402055c13581a3033513ce3a0867d10fe08b474e821b0d2a07340e8801d09e6335c66e848f0c6a246a34ac6d311de06740d081a304d6055c72187f48cfb32f47098e9d166e30941b184988c83328449483630c81198e1b189ca852b0c0451082950582191639d84528c83384c59a463f803a33722e6c3631c5623f435f45c3890a327a1a6c01d19b1051e0a381a999b6007465641478162051c6448c9f194206a46538333069a32940be8caa869b328464f8ca70666169464e8cab041a17240ba891d034e308a0d4cc89012e32942098c9d060a32a42098cab041a05f40d4832f0bca14f20a3c1470b8624342428515003a336465983e90699170e2058147921a007466a8cd9028e32ca28fc74111de0074261ccd519b238b4659440b812e0df21a6c22d041a0a2440a86c90c4a21c2119c1b90e52233a058c40b069a08fc119840b0a3e02c21a6c2330ea2102a162c1cb052908ce4538232852b3b3c1628a0a8467102c0588233047e170a119ccc50466338c1f48c8f016233442058ce10666130c0ba8295196902c61198cc5081633942e6822119c60fa4668841302fa1f1c058832f0e2a33840c7863f12ba0d322f6c3e70c811736662840b046617b46718cd102fa0ccc2e645ff8182268c06245ed82e2102a2e6c18f19c1114e3b2881901290c7e38986450efd02ae2d18301015508ce119885d19bd08ce66f82330b460c0418f8ca3015702ac28942338b9a339465a840b191e334466f83030bda33841998ce3041a17240ba8171044208cc2298c290e6621a2229c007084603541fd84528bdb323c65a8521081604341108ce30bda30a44c58cde8bdb08341f987430bda1b2440a865f0bfd19460db819a8c830824463463f8a4217b231ec3ff054117364538cc48b93239473a81548b870434205c5cd19a10d363f685c2864315142b5840b0e810c7e00e8cd0819b03342a38c950a52235a066ce4f0e320c7c3c68c21000e252438d83d11936322c1f380cd065e) (ReplayFast.packedGroup 6 0x55226dcb1906c625044e781a30762136c5c144b581aa19aa20ac0971ba905e610583eb075e1acc36884e902ae05e40bb84b4858f003437e8821016e114416383d3082a0f9c24543af8d6a2564186830b07a20ebc1e944b5840608141148274816f02dc43686fc88cb01346dd43af896a124421783af08c9136e00380d510a6239c0ca84f5003e02ba261c019003a2fda25fc01d0cd10096012857a89130064402443b8502250441189ce86f7007424442f986f608cc295404b8702012a09ec01d05f2262c09e42f9803204f4244809717aa2e0c5fb817b09d223bc17c863717fa04145fc411f8c7610ec44a4105884a286c08f8104891b140c301821c827b007409e43f18b420fc45104475835a0872195c5b10209048e1108122827b0d5400c832b00722fcc22f8475027a2f92244c0390cd111d65ea88cf04d618a45fd441b9382376a195c3550656006458c432b80320cac17e803917e6117c5ea8bfb041a21641a7ce9d17050cae195834e80831d94020853c87fb1a440c8437d87d60fa463a434d84162112195c039003224bc5f98bf506c6117c7358bfa849f395c1f5832a807309bc01c824f100d00e6098826f0072093c1be404f8006013c748424f9262007412782ff069a185c240800302423a4413d84b30d55093e127822e875b0dc430b434d869a3234127c0f505fe3a741d6824f0902185c09780848753123c24b8eae849f00741a683a901220bfc12743a9869a330c1d48cb2875b00741d643b187d6082c75743ad82620d3433d43a985e2309a098c4810c2e0a044e780ff0aba04c4442434d926200741a6438394fe08740e189e2869b03d401c82ff1d3a346461983eb02b21a345a18103091e027a178c3eb055e056201cc01d00710a2606d85f6807300e41a683770512146c04083fd05e20bfc06f8e9d0232123c1d8428985fe0d3401c882707060bc41bb828885e30bfc3548e9d091e0bc21c1cded1b4e37e40bd82f91d3a31ba1bbcec906ea24e44678969037218542d7403980720bfc5108ec906ea24e428a84750c22157c2cd859706ee0e9201cc2ff02120d3428a80390513106c1e68383079a0bfc1d48dc31b8208341448e9d0da23184345855087070ea46ce403987060d3401c8b710d522d721c1c34d07060eb2235c6b31011106e1e68b650753002c1d4440b8afe395a1d4c40107510ff61a682ff16ca36746de817b1d3a318424784e90d661a2c72b83ed1b810ec618183cd092e31bc129821b0ae50bc66d18c5515760fac477815880730d3417f8e9d0072068c247815711de125c0ac403985fe3a7453f819f033a09ac0e1819500721aa41d8868b18de0fac17843b18d661b447328e5118e100e617f8e9d079a315406c8731072e01c456880c315ee00e21d6c01917ca0c560058314870700645ea86a917f50dde764893908d6203c153405b80b616321aac01917e90d3e00c8be4869b0bfc1a7834d0a26209c6f28de71b42083411687730da21a2c39f8b6b0e4e068c74e819f18d2186472b8e8507e636ea1a6c51506990d3e04b834d84de378417f831d1b4205ec07a89751b7631a410584e90d661a2c72b832b87e63792191ce9d18d10c767098b6a860b00645fc42f587fa0d52169c1d103390b161f3832284eb0a1c13a424f803a1a72126c0cb080d077e22883e705e9051e0e3858281a3223c066c5970ac102b645380cd01a202b403b81de819b034406680ad028e01dc05882470a520932123c5470589063611f848c828f03340a38c8d0162337427c854919663364127862906c619020a3c0d1191a033405680b108e2168466b85470c3e18dc35e89590da6197c2e140d1815a03341238147016202b4068818d1a0202c4149c45d0a92142c71a8959065625220c6c413052a0c1400d8cfb021e2e9a068c0ad01620634068854719f2043c14940d181a233cc05882c505a633e2068c0d119f90b4e0c7872d05250b161c083050f2e0f3c71a418d858a006c0c684df173e0ccc0be8ba2831b151c0c6847117410b1620984df003625c45d14247991a02b40588cb308e2335c2a386a3041a3362115c3870a0d033605680cd0456334c00d8077173908ae06680ab0159066e45c89ca819b02b405880cd1922334c0cd854719d2043c00d8b9c833732dc351820d19d5033605680cd1986051e26f8534819b02c405680cd0336051c11585490dbe3374087801b174d08ae058822b048e1b5426f876a848f32cc494801b06c62e5c26d8b368457137c3a44147828e07244618ae110f5066e056819b19b6006c26f8ba48337033405680b109be066c0efcb990036330a0cdc19b0a8e077c26f87490ed608ac1998247041a006c2e485391741091e26f801b172d08ae6598cd7041a089636d882d148d077e26f814683370c042d2851309be173404081d50372233c47d8a0d15e20eb20a3c6211919033605680b1048e03346768cc719de1524669850b1c5e051c674861b021e0b12066c24703be02b4058819b1986333466783011442332c658820d019a33241c083208337091c0ef80ad033602c4680854919b632fc67e820d015a1d04477815502ea3a2c149419b860202c451082d30a9214840b180cd063a142c3ac8e2f11de1b4c0a38cbb14aa296467b820d044a08040cd826b0392233c5d0822b16790c766598cd719b208343ac832111de))) (q (ReplayFast.packedGroup 6 0x140c44041829a01020d5c3ed0355014e124805283ef084c1f9809e82d315242a38d9482b738bc4bd413d84161d3a04ec041100d026600e822f0083010401c809908f2026404e8041003a04f40268de0827b026404e8041027a0c040018007008202741118099003a00e4056813d06021694635820b02b608b4709841516d9056e1808e13114e37bc50d8b6d02b636f209ec01d1bc1026600e8169027a02644c5803918cd05e671d8e50827b00740b4898b027a02640bd822318e208b4336830e827b05a41808099008204f40b18a1b03ee3a941ff817883ef169421283e508a2286c1f3830103ee04144538c6d18c2151c43541f79c262caa0b4c01d027a026404e804102c631a472081f71b7502660bd82230072082c274856d0d5e1ac435b8e3b049e02642d2801d11360934110820103c605a2126c3e1018a0f9c126424f844615b40bd813d0072026400e824f009a02b2127c3011c26229c1278b731b86192c6fc424f943610941f3840701960e0c0624099844605ec27486b30d161abc35b820b013a04f401c824f015a04bc140894101ee06fc080816901320884490424f82f613a4359868b0416007406f8091114e36ec162824f16d50b160ea800505d5088e00e82c4815302a411142eb810e0472162c03905d602b402682c485d70b1417583011c262d72175c31d058a262c62a852f08a63672162c09d1b4105de22f82c512450276453801d02ee027409e82eb0082058c20d8465079a3a7400380d502f2049c0438afb00620e2c0cb825704ba1b94226840488cb05ec630820b055e13a431b86b10b9636fa20dc177008236f20bbc01d027a058c020817703ef07dc0bc43a985022c120bbc2eb013a04f40bb83a916560014043898703aa04760dc811c875304f40bb803906c6119463681d1033a068c1d442858cb202b20bbc3eb02ce11ac35a89590f01027601c8177003a02720fbc00d010e035401980310716145c12b825d089a0a120bcc00701aa05e41c5852082f3035400384230efe13dc22184470df6226204ec179007204f4175841b007602720bcc03916d20bac01c85fb158a2b040bc8c6701aa001c20d817b027a010401c816303ee1bd453f88ef1576054c10481a3139e211a20dc0410072375a0bcc20b07d6202c0bc428581aa108c093828502ea0cbc1a183e70ca502760bd8b69013a319c06a8127065e106c37a88ef157608346ed409d84160fac04e41f7800e035420d832f0efe00cc0fb8521832e14cc12b88b088f300746eb42eb803a229c1754383846e08f41c142eb827a00e46ce847916ba04f417585f31b490bae0208da302f600e46cf813d0c6e23bc0a981a3000a021c4e78059015a0d7417544af850202b223ccd9f06c611946d281d1128202b422f855088cb151c1758e2b015a11441dcc28102410cfe1f68dc8863b00e46cf4177803a36e2036c3b90129010609e804102ee25040e682810706001c0ca80dd055600c41a0833f00da03dc07f811308f10aae0038195055508a63bd8b0482ef08a402089cf034604f41408e83009a00e4453821b04a612bc0bb8521003a11946f2888d0cca0d8c18e452198f622ec2cf815682ef013409e88a704a6086c4e781a305023a0c06f85fb0a4200742928ab1156605dc6df452584160fac0b383b10f72151c1b18e1316dd148600e848f0a4a31b2257c04d114e037c2fd801d1b7237546338ac5158205e2114c01d0082273c0d1813d05023a0c01c8d9f1b4a151c1144275825e1bec2b780d9038508a62478e6c8153000c0548e9084473a4425788ac82ef151c10586bd1c9e251c7248e3b0452088c2748157040a05dc13a44f98a8e181204ec1550f8a1acc197868b013a049a020c8a70081056e1f3849e808300740ad8041012e36ea0adc039015a056c02084f9012e04f42908de303a23a0c0ce826b034639346f245218a8e22841bd44f99b420c047098e9d16ba3154229c64b1b4d1056105872b0406068c368819f0d161a7c1358e5711fa398a0adc039082a0106453801d0a4213e401c80ad027a056c1e68e8304fe0744547819d07e2282c02083830736065406c8af708a603120adc15b1b8208346df85258a8e0dea0adc15b1be60bac1b1852516e1056e22f820d0bd618a4389826b1c92056a290c01d007214846dc453587da15ca290c13d007214945b484f9007204f405685250a4215fc6ed80d5000e19bc53f8847042e098412a8533129614a42a14525800a14d4292457f902e319a2a8ce6b1b4d13e601c80ad027a13e42838e4111ee00742a8455f86c639aa2a8c45f1b4e39ac1b18b5d0a7b003429ac0d5010e00c41c581950a2d14a6208832f15d913e601c80ad09f214a429a801d0a73229c6ce453588be007428a83eb1cd20d740d58da68a5300e4283452583aa021c08e81ad0a2e03642f6451783aa0cf44604507803a367a27cc01d18a9136e2288e32827b229c09e437b8e8213e44a34167841614940b38946827b00641bd84db11e6007401c813d015a141c01c813d015a261c2448039027a02b40b18941139e06fc0d181e90a2e2fdc0bd81530d5e23bc35b863711c605a41108bfd17f2214c2d0863b032e09942ee4517939e068c5c183b106c62c6226dc37b003223cc01c813d015a136c00e8507809a2fd226dc489007204f4056801d130e136a27cc8ef02ce) (q (ReplayFast.packedGroup 6 0x384c5a183630322040c37f87050ce61a140228061015603ac22884f081f3011c0748021023a341c01c8d250a8e048c68c80f90602384c2de8b4281f3011c010811d1a0e00e46928c331a2e151c07c4123863603a208ec04701d2345c01085a51186072403b826b04f209fc0ce858302da088446f85471a4a11ec516895b0aba0e5c2b840e98042011c6198d27114e34640918547023a2ebc1c38623191a14841b180e8823b011c53f8181000a021c4c3811c830330cc53f83eb16860d8c18c83a91919048e6198d271a320fac68b8d2512622d0c0988c8d02b21a343368e5681d3261c5a14021808e060468b812306062ebc1838047175e0a440238c8d18660c047098b43020634bc13985451a5a18d428e8d251022046472788df1c1e1a14110845101d2256c030843102e200843f74303808e060468b8d2f024632342a283031a0e09cc1808e13168630cc4708d2d14363b441f384510cda1a62181c0471a2e34bc13985451342237a091c047030234bc0918baf00e20c0c69243078032341a181c301132e19845a18d1902b7056c0c841238302011c69785451a2e30cc18088a71c2634645a184df1a0e0c0c69283630982341c5a185451a2e34b42328635045a104409185c508a21dc4717883286070fe407ccd2d045a2754695407181f201c20c0c0471a5e011c6938c330302349445387e71a3106060238d271866229c68c812d8a8a060207fc5c301fd048e090846504d610443e9408386023a92029c4490bb5011e1818047060e014c1ce804d068a02b42a383810602006c00e843702463a741b18c2f121e040c38086ff0e0a1d2c33986851c2a01140d1819d033e06fc13587530afa03a40968082886f151c00d84df0c6d0f060818363086d0e76029804704de174413784df0ba503e623e8ec880a703e40298307008e265c1c085470036259c58840f981f2014c30140f980a603e430d82db0ba503e602987cd0ba61514023830100063a747278e3b00e2006c40e8b930b56083c5dc40718ef629dc23e89b11cf22abc07c84c90749014e023830700a6137c2a383810602384c00e8967167d014e038804706023a74183804709be16ec1ce8d39186a34d4684820f07e6142c43989d5113a1a2c4348052873b013c7278e3b003a344c18e85ab19110c1e29283070a5e011a183c047060e229c00e80ab1a090c1e18388a71a4620d468a8345070234843c38c8b025e011c1808003003a34143528a4d000a001c25c83c1115a11cc1ce43f988fa13f219dce8502820dc42f684670b920fe419d87e0860f13942e980f51069011e0238303803a343c26f85f4808f011c2e380470b6e0c1c18185b7003618a430d807911262ec42a386208c532ec437c8bba86070c0c00d803917520c3e03c8a7f06d90c0e00d82ff06062eec30d8a7f11f612ec74e862917690c1e02383070b6e006c1878bb1177a11744788bb88c432ec458883631252009c5da45fd91f612ea183c047060d16ee2a285fc86533b240dc837512d223ac07943078b6e0c1c2a287cc860f0bfc00d87e91d3a2dea023c04709be16ea065ca7f0502250409789870386030406b8b04813706b40ce4047808e16dc26f801d048e3422023c04700e3137c40640478b6e137c17f8621007204c4644863f1d3a30bc1f581030c7a0f4472e8411065211441ac895b06ba0c1c37786f50cce1a34023809b0346032c038819c8c7b00e4617863d0e2518fe01c82ff024518f6343831d1cad188617f801d1a263a742a286208b6f229c292c83509cb229c26f84e489771f6429243b781b6107c37d406580ca16dc1d242dd85ba0ba40ec8a8e809f013c1db84ba8c6f169404b8bb5066638cc228863689e316943ef84f107c518de4a783e281530c0405483e28523109403c8ed105221f42278c4f1095a10ca25dc47d025e02144d8404f860211f402743b7860211f40548e911cb60f7c08983b6809f013c4d841239c262cfa077c12301dd014e02984ba8c53207c40046218fd230ba30fc85f0a31186e00e87f88c2b0dc4516401188020042308c27308c2398a307c4130b89180e00d8baa8bfb007468945f580362eda0f0c50303c116be49c896906ea06e42d7440d86de10322f6c0650b6e27920c0ce4f0e320fac0c08e5c87770eec2d745d587f60e3a2e5c01d1a491726153836f06ad170e13b888301f109361628c0e844f093411386968b6323ec2cd459f928e215c4a6459b8ef60d6c2924595838606822c6c363076915fe00481488ab71b545f641298ef60db40944531841214c22a8c73d0409040608082308a870f9c0d4453391c209cc7004525843a071c5704521870e24f2254c4a50952183a28ec3870f0d11e6117855a83a7072c0e98479122d062611c8189043911e613c865080e301c406144658df629cc12c8abd04810c3e187878a88a705a46bb85451af90c966b185451ab90b2650582c9105d0c7618e820b06490aee0ce819f05761754448441b841616aa203c20b04e638fa1ffc20b18890f5e2a285ce87231b546034383978a01045d84325841e344218ecc2f041a3132175c34505d50c3e2a385491a810bae2a487a2858b151c36a424f8a3a10e2126c3ab064909261b8839080cb0dc40324233842616520f6c2e903d908be131853284471434119413b927e04ea100c4a307ad02961b880a48313) (ReplayFast.packedGroup 6 0x2fcc22e80ad04e611c45fc8e0f031a2ff2073c6851c76079a059c47107ae2fe203ccbff05fe11c45fc85450e2e0d3a00fc02300f2007c1808e9d0166039c2a480e9041a04f411280ef18da0fcc4cb869516dd04f6074820d0602089407786611b7d03be0e380e9932e11c46f9854906021984074838707ae259c59540e988e231841eb8dbe81cf02cc0748c728167377c10a8c66803f03bc01180790166007c09e80e70381064e0c9836c838311c46f18c690c4e1ab408bc1930311039e00f8471039603540c481b501ce045a09ec02300f202cc00f80ef0a9204f4634847116d607044b38e411b7504f6238802300f202cc00f813d01dd072e1158c6c827b08ac5b78c6d1c8216346df40ef804601e4059801f18e603bc5ba8de908e237dc290890706ba02b409281b5031103be07784711bed03be2a3838712ce39046e2401f9bbe319c0038dd501de042c0e582250412007c06a868f016a161c28c40ef9bb2151472786851c761c6407785b1015902ce03c813d08e2082c10a820301650856238820b042a3762101c20b044a11742718e2f12b2126c72e88a71b7d04f603c80231bbe03a610582251bee151c38b40b3842a378a03cc93100f203a423880270f9606fc08682c10442229c17f80230166083439387730566068c71d8755033e04f474e807105060a7428a85610b22080c40a83f318e231b431a85450af1080e7188dbe827b169c51040b39be63a742a280b281d301e4011810d0442229c6e28b7505fe11c40748de91d3a37ec6398071027a1d0c1f9840b19b903a617f820280f301e407482ff1d3a11c45958b6f0473082c10a40e980f203a4238823905fe3a74636866d042908e604882391bc237ac0388545080e335211cc3150416024410a8de31b7e01c41488cd71bea081c6f942158a8a1ba203cc0e905fe008c6f484711d3a31cc6f8809100e20c546e2829100f237f2103c757116a18e203cc20b056601e46fd40e98046081c18a8471042a151417f86bd1c1a393c70e869b1c761c6474e88fb01de166c074421585fe36fc1788e9d18d9081e17f83151b8a080e1788e9d18e5079e38c80ef84e6118458380ef040d071e2a286d48323082425a410192622d72059c66d0d4501163b4828b1029008e01188a7020236841808bd51a2e36741ce8e1316ba09bc6cf8da70c96315402280b2820336745ea81011b3e369c1f48191196625044e781cb1b4a0e5c0dc8b5c8323117c735855f06ba2d740ea81db0372283c2fe80e5023727942b141019b3a04c46598da70e8e1a3440880071262123c62a863916b902ce0e98da48047008c4538d19038e34940598d270602384c08d8b4307fa2eba059c1d303222ebc0e38d251a5204041c38547000e117c059873501aa1c1420880c51c761c6411083d310ae080a0e3c8110322024440d419183a60c0a08dc1d31a5102ae0108c3880f31da43ab4023914e08e4055802304de24c45b58b2b05e22d92011c0ab00f231845f28db916ca082c0ea8e13042a074c0118dbf070e1eda03cc0790156046c0c841c18c562fd20c8c48f04362dc46f282531c26125c3dc411b8602384c58c8b2b041608945b48b6f070e2dbc2a38301010229a42e084f0815701e401d80ab023604c408c848f043631bc6e08de504a6336424b8572823702ac03c848f18de37046ed8de507d60d8c24f8285076102ae1ce826f009a169401d8079091e086c6378dc11bb62fec24f810306c60f9c1f184690236212c321884d044a0e1c6f940798436070403c8131126204640558b6b0d522d92055c20d05661c7437a80ab184e330c35c8cd28157094c10d820d0156318429a8dba8157086c10680ab0ec231a203cc1c104a601e45c18be517e622347098b190c960d8c05686590cc901e610681c1044a094c03c81911b722da4633888d1c25064601181911c262dac5958b6516de0fac1c3892683231edc3dc838718da36fc1f58de280f30704129820d032208946ea8db90046125c4938ac51582083415980790e3a1bd42dc871b13820c341b486468323083411282b30e1206440568941139e071c0d18727044205c43bd85828323079c05981911b750706180826f073a384c11f81c117062f943258bf2847f020432e41c184de08341ce81c106fa36e46338ddd07e618e434580970ece1d746eb41e798da192c6df41c1841a08941598709058a192c0c88c6c805707540068941139e04440e381c10056079c057423981aa0d6c11c8a7f11f608720c4c0d506b6062203ec9751b7101e66ee820d07d20acc38e87690e361d7446d85b50cde18942df8814803f01e411f80d506b6071c2ff889f003e01f2080c0ad1282273c0e3802b00fb001c06a835b09ea02ba022c0d5000e0d8c2a3838703221c8c37f832f0ce63874019830d00fa0f9c0808044831b063403c439d809a09bc056439786c638840c842c59b7e0b146e0437d809a0a4219fc0471a510c0e0108d2883ef040c0fb427f808e34920fac4510355062e1be833f18c5029605281f510c902ae2478497015506060108d4081470d8c0514123800e2424584818b0eee1b9422383c880af129402b411d8826051207cc087000a00c2074cc270d72330a055c2b302b100862b4802080c3229c68c4021808e03e45d7830701d2011c0108c3301f2048c68c826f1a4a2ebc0268c8d0602)))) (q (q (ReplayFast.packedGroup 6 0x165c22284c5085108d614d89d88457075c48242258b92119c48a408985f602242bb421f803a2dba10acbd917aa1c0c5e940d1838a03420b5c54902d504ce043839b026504861408121087502162378084840708844184201803a319a0f3c01d0cfd074e00e87a883970074634412b82561082029c20100a6103a0e3c411051d07061f9821083632d8c2a48b5e825713bc263851e82270f642b040d781ae21d2085c121025e04ac089810b0905064e00c88f2831f0d8c040411f8c76168408f858f099a0e7c26785d6831b140c2c74189803a0d520b9c01d1bed05c650584d51d9d05be00e8da682c3146c17c415b803e0e0a0a3c11702c10516023830282870014254413d801a122a096c143003d04a608b8d0a8247053400f411789be007a086c2130c1900ae015801f043d042e263868e816f168431d855914d1029605b80a4820309dc2c540ef88a2117c257854081cb393c38686890c3a104419540b7872a165c28a80950eca112c43c836f0dce2452052c95b0592132c4174085872a256a022ca0b1d9e0e5456384fa8057007c00d8306804715142a48dd8803f007c0118471008d009e19c80a4804700ac011804517c6007c01388a717a602145eb8549132e11c458a860517b902165f1847117ba15142858471131601c45cb808505b62c52042c68b16fe2f7c16b8638808b011401580270046229c00f8085132e11c40b8898b0b9e2e145878605171502165f88be70a92173c4c58b80808b11c401180450056009c4c58071010a1b8416d82d7056a1a2c05b854517162c7c31c8c1a816f2e445918639183d02163a085cf0da62de45c882d70b55011601188a7028e00ac453802317e2009c4c583d7170100ae453802300562f4c013801f060211c45ee826f17ae13e47098b148057074c013804d010a01144538023004e00ac2d2865d004e0c047098023010217341c84085804e008c0228097003e02b4453802b0b4a19740e081db041a020415982b50dea1a2c31c80b71806045c04240b78a8e198c60a408585422e12022c26f004d00ae5f5826f02b5009e011801f025a009c5ec802b17c611c45ee8545008a17945eb404592ea1fa45bf402b8046009c5ec8045025a007c2388bdd010a091c5eb402788e201140968023114e007c015802702e202dc6098c01181a0e044b38b1b000a26dc07287cb037e15ac0c98c1081cb3034605819b06ba03bc0dc80e4816f04a40b8810b031e04342e781010442393c35188df0e320824135819f016e214a085c1710e82393c47787190b9e0404091889f0346054c0ba816f03320b1c429410197222e145c582b7171d009e4ba802702023032013c97505e22e445c585451c9e1dbc0858b89021a009c110860f171d042e4ba82f112520d740948359171e1144517402b808a04b4011801f010a00ac6068c010a8e0e044b38e33163611442e78b870dfa09ec0c4402b825a007c0118045010a042c4e781a30e8223bc0ab815305ae05d401588528217273c0d18129038208341f487270de60884199810d182a300c37c8c18810b13b430b84811cfa0e9426b897512620212022c12d0046007c0228471172e2f645ee810b17c611842a288f117bd042e5cb8bd917ba042c5eb81b10a8e2a441878be082170bfc74e8b7f11f629fc0858be10826051425d8bda808b11c40968023003e011409e80ad02e205cc6068c01108638ca0b9ce4f0e3238ec2fc8c09083616ac5778543170905c617587a30a8a301209ec13d181a2e7460982730a8a063209ec2ff027901160968023003e05c40568045181a0934600404582e6043428a8221008a301c0e085f8808b08341f482b3008905ce0e385f9180605cc60341c7838205cc1d941c1980e151c60d418d9c8e303a0b9c20d05b214fa0b8c12d0046007c53f8171181e0bfc37186f51d3a17f45c38869181505c617f812d004604f635482f11d3a2e32096c471003e229c0118bd3025a04f45f5815b97ce151c2ad413d914e008c5f588a700462f4c4ba8b81026208e45f8412d973204b45f8813d028f11c45f5413d84e6151409e412d97d204b40e98bea825b200c0968be6827b391c5f6412d85fe29fc47d810b17de3a745c084e312b2347c5f6411b98ae152462f40258b22009208bc3e71535042e11a8171028e05ca052c10b014903a63be80e88217221c469837110ce127417a40a58c2a221c4698371014a219c25683d904920ba42c94101970e0f5c60940ef8372046a075c3390016221c4698371014a219c3168e8881d336bc2a28db08167082c1984079841a16aa035c1a304d63892011c01b003f007c5d780231a5e11c419f8303000e262c4088d2704563492034cd9d1b4e08cc6d1401f803e2f540348079004636ac4cb84711b3e36945ae83010cc2056c6ce406980f2262c03c806905b611f44d8807102160212034c01f0202007c5ea8cb318aa008c03c8dab020611c41488da51b5225ec34f80b308a203ac03580690ad502ce4ad837f091e0c8203cc01f1b422f540118dab00f225d400f8c55004636845ea8dab0166367c2388ad90e5e0fac29c40b3803e31540118da11b5611c46d288a7025a367203ccd9f08e208ac6d2401f80f20c0474e801f00462ffc0598b8280f3008c00f8bf517fe01e45f9854908ba02cc5c180e91c822f943cd8117163103a65fa80b31706) (q (ReplayFast.packedGroup 6 0x262c622820b1af20fcc11986f30d920b2a065c0cb001a012c17f810901d7100403280ea8197012c037826f029a04c44ba811904a60c7441f821b04ee213c5a88ca50206311a041c01b1799012e008804b08a61ba41068d788097003402580f50a8a0bfc0418d871d3a0a72041c06f050a0bfc2d183f905163a7413d8425082a080c189404b85fe1ba40a68e9d0639004607980111ad6012c4538d5c8097012c6c0800d14fe006c5e580830502032c11b8594810732a422f8d911cd617ac362855f06ba1c4c1978b551c920bca025c98b0106312a012c3e91ad9004600680f30022151c0a040118022151c0924011802216e4012814d0702151c1a287390a161bdc717810d015a012c1a886a11ab22a1c5458d7f06be0ccc10884170659043626d8120804b145400885470a1638bc1c08345029a1a8471a835d08a2009409080ad0096356427c8b50804b06e44b48563037e0092079c10d1ad605a40be80f31ab905f66ca8169001a05f46c0871718960aec0f285f90dd22d541f389b3195105f63038a1b05aa3622086c00d02d205f4086419184160fac4af886b04d6233c5a6417d82821d0436988ef0a1638bc1a2814d009602b473285e518a205f47208d6282fb13e4374819116b504360b4810d024b0bf44c68124821b04346b38d550602168c37485cd04162d347528c42821b0e040868d631b0e181c50d8ed103be363a086c011029a0d142858e2f05c602b46ac810d09f21ba40c88b508023136c768400d829a045c0068d450022351c6a68d51049208fc122817c8493053408b8d51187e0924143c8a71a8509262a387031a92091618084f91c262d2211fce411a8505f637c8d48801b00440a68117047e3594006898b02fa39046ab417d9af635cc2098d79041a05f438d832f063d0036008814d022e08fc6bd8d65188a00346b982b11a3e35e2006c14d022e004400684530a5e08fc008814d022e0034229804d01621694278846914fe30ec10d8c451aae35e41f983010416384c5a78103082a213c1108831081d08fe008814d022e003422985471ad608fc625814d022e00342a3801108a6262c1228e411ab909166c98d810826006c5e58d9107d21c1c40083631b1214f45aa423f9ad6364c1228d81047e14bc6ae4245855e1c7468f8d90847f020c6c083eb05621f1a041c301009a32a47098b550c963642006c14d022e00346b780831ac21c5c7208c4e8107053408b8d93002209146278d7b029a13e400d8b59179e08fc1f380831b0a17e412480ac848b053408b8d93002235ec1058a9715321d0427c894711de1b4c00d8b5909d2055c1028bcf000a021c0ee824503460a1c154805909d60e82006c8a70019043638b8c46801b053408b8011001a04346b58d771aba312c15d870316aa265c6c0410d849a142c717810d056e0b1c38b8c40858f13e416386e90416265c62342c78e2e2c9a15bc74111de3114105815703461d043698a41040904360a6801b145e114408686f9056e012c5e08d63077202b2086cc450e06355a006c14d022e0044086800d1ad635dc6c08d5d0576020c5aa42bb8a161ad4193400d829a045c0a0814d022e00344c58d58801b053408b850b0e721d2c71782bb037225a400681bf058e0e042bd8591121e26dc36e42c7810635ca15dc14d022e0aec27c898b16a10aee08b898b1ae508a600d8bc4821b053408b810d02831ba41068d6c821b26bc1f3800701aa02d410486e8802304340a68117002235440a08e41187e35140328d49135e0fb46a74141829a045c0868d45021a053408b8d4312ea30fc6a880110e0635243a0868d00de2d240a081f780362efa0a0c04f193a07dc6a740f39c8203ca032ca170282185419d8064824b1ba40a6831c821b053408b8975021a00443a088ef0da608a409282bb1886359c6b880710836328215dc2a100e20aec0d1815704160b12114c97500221d0447782c70da6053408b806f021a08a4137814d022e360a114c14d0452366418e85ab009e32aa114cd87188e106c70b8ca504d608a2163c20d06f2391a162c01b16f904364ba8011029a045c07a810c849b1c5c621410d8e2e0932079c717189500460a68117002235146a88d4d0f1e1514079826f1a9103ce0988c9d12ea229c61f8d4307d61f1c0ac87130d1a23bc32f810d1a9d00460a68117002201be2d783751d92129c079808706510046037826f0022053408b897500de04c408c8b51188e329408180f5029a045c623820b0436094c41f884e824b049413782a180362f1a092c26f1acd01be0a6811700221e4c03782a106760492150c14d022e00444ba82850f2609ec0378325054215146c082b5009e0a2a15ac20b08361b4434586391b210a860a68117002225d43c9806f1b0e013c192827b04160a140a6828b0232040c6cc821b0c720fcc33a884f0de20ab421988dd10a104966c085451b0d01be3d5854500362f2a008c14d022e0a8403783cd06ee004414e406f801a0ddc0dc896906ea24e4092806f05750ace62181ab1ad90a8607a814d022e25d41e6829d026209da14ec32505e209ea148cd5500362f02147c01b1ad90a2e657854519510a165ad854516a909ee625854518a109de0a6831d107e093423582af0d1605645a58e57193d093662686a9188109260888230847f1d0447786bf129a0d7419782f28473) (ReplayFast.packedGroup 6 0x2ce53f8007016606740e28503016f037423c40b394fe001c0d7848d045e214a03bc00700ed01ae04188a7000e01ac03bc2d314fe06bc0dc848d01ba000c11787770792111c57d889880d7043c0418609023e071453f848d01ba017e11b85fe807f0834035403d914e00bc01e8105021e020c056803f03460b4c1488081063a017c6b68d69188635bc03b83f30bce233c135855080bf006c5e48b7d179a069c5e7403f821e00fc4b488cf03a209ac015805f010307dc6a2405f863a389201fc10f0ad201dc01f805f1d0609ac04080b701be03840598d431c9a357a070cc3f1c9a313206fcd471c9a35e205bc10f0aa601ac5a440b38c960f041998536810322fc6828d09167e0f04617403f8056006c2438bc516262df43258bcc807b02cc08780830436094c41f803d12d207440158e1302e21ee201ec10f107e094c2d080ad023200fc289803d05a607440a5403d807a047a01fc21b0f721e9418e8aa70aa500f62d08513010202dc0cc803f070a08ec2b281fb007900fe04085570a9a392c568803d807a00fc48040b7816e067a059c10f010620fc0598e83119e01dc06f84868167043c10d8253107e032c3dc85690bf609ac05989690372076c28982230c32184c1e18933126a15844278a4b01c2249c3c4834b0cad032e247831d0195020e453894103a2043c0be804d02b603ac150810f139e068c4a081d102b605f401580eb01de062c04140ef821e01344e781a3128207440ad817d005603ac41f834901de032c00d831d1d5e2f020c5c2e5058903ae4a081d10056273c0d1804d021e35b40758c431ace03bc172417d821e25040e8804d139e068c015817d1ada35146b3820d02ae1c94359822112b239044a589731aa905f64e7804d1282043c0d181d10056006c5e68bbf17922f1c10681570d661ad4453853f1781056e0ad8d64821f043c00f4179841601aa0adc01b02b500be0178093812601040064093808e1fca036c21b022e001407c803100560f2c020883f0f721e7c3d2831d012630fa017c09707e208e408b806d01b600bc136406d818603141618644805f00bc0364171891e006c16b416981ea37420b0c3e91af104ce13783ad1ab1009e043812f05ee04cc2bb839302861e62005c00b06e20e9c0134159803a04820a5c54f112904862bf804101ae052c0a2898b01db15fc0208163029617ec076811d068a349c69588f108a2117c09080ac829703b42fd814a81db15fc020802b05fa390428d814514d23a0c4098d2c81af035c00e857f008200ac2a38549068a0564720816905a607447418161090a30cc0d1894104d62d0c69680ad1ca2040c36886790d3e38541a480ec82d315fc020833e82b315fc020833f029715fc020802b068a0b4c0e88e83023a068c0dc894104d62d0c05683630296349c18085a50006288440d81051c2a34b40bc86768297117c2af8d2a828305c427d8ece81af05a42a483450afe00740e9814b1a5e0b4c0e8826b0532068c0dc8e250412082c639800701aa262c0ac88470282035c188887482d3151c2a4817281af07441698e830e9a2a3c13e81f3043a08dc06b415982b205ec020801d02d2152463981d302960354720800705a609ac08e81a30372054c7128b750d6608241b186b50ffa02d20b4c17b02b21d041bd88ef0412054c0d1816905a606240f380070b6505a602082d303a505660bd8041041613a43588e491c761af4102854904d6052e74181d2828337c42a48dd680d73a0c03582d281e703cc6b34125978e048e00d8d66823b15fc68c80411b8904361f58159055e03ec68341099d3a2df2079c2a100f70744273807a81d720fc6b38d071aaa35a46b78d6d1886084c2f38aab1166116c228834906ba0d646b240df81be31346238c490e42313a06fc0df06660c2c37a86f10d1a1c6434480eb1b2e1f1c6c140eb81e61d5c0758b5881e70c74109883c81d71d5c31c8cac81bf329c6bf8d8b16a634346c68d1f0426296c31c40b3907e01dc065831d01660814368868b0d6a0c2c1998ca71892362c31c8b528197350c6a48c3f1aa204746a540b39abe35846208d5b0bce083c2a840779a8a32846aa8d691ade35b46218b4d041e081a006c00d009601dc091404b914e00460008d431a9a00446a385471a8a012c6a4891f1a9d012e00080111a8e35346a2800d0c0e352c0cd835d06c6006c5a48495177d004607a80011a8a00040378b491a860bfc00680111a923a7461f83eb1a9e247c3a382130f1e1a340988aac80232d246a1814d0c0e0fe46a58c9d0666262c50d8c3f043604641d1838d066a353c1098103109100060068011000235dc17f804b021203ac00880011aee012c6ae826f1b021aa46c8404b802200046bb804b1aba146c742837100ca10042288d81189606ac6c8404b800236540088d7700de2d54006897518960bc46c083f9056a32a2000c011001a012c2d080cb1aca14ac0068d570166181c6b98001188a062c157864e800329fc3038d730a2a16840008a83150217ec6bc820d07d203cc08680df139e0ebc249410d9af2053406a8847042e098412a82ab0a52052a079c8cf037209ac1678e430c4a1cdc36840b39aae05346ba833301e635cc0868c45031602cc18581a30dea1bc44e7868d0da61c641a680ac821b0ccc6bc820d07d22bb416884110d9220aa079cd750666))) (q (q (ReplayFast.packedGroup 6 0x7f402c859d0685007e035850f000a007c174808b03d207bc02bc05900aa12cc089401f80ae01ac015830101ca143c17f821d03b204040da858b015a01fc1358297003e04340688196803f0024035830105fe118c7238019003d015e2888005025a08dc2ef841f00d6177407282ef03b2160406c80c100be134412185b900ba046c02b80f10946019a02ec0d905fa001402e8033006206541a181b900b1017606c8243000a023417d811501fa066402e84ab00cf08c410d8269005a007424787b50f7e019c3de412d85fa099413385f10bde0f2208fc26504ce03e202bc11b022a015a08dc3010a220bfc2418527098e178a08cc005038606d411a819e821f0684547819d057211d2086c7bb0f5e053c3d941098212096412b80f882130ae40028509043a0a644ec4105801217e2081c2c1058601ca07fc01b00dd03be04c802a81d700246228d571af61c0c6b240e58a1e10e408b40b7851a2612052c0091d4101be0378009178e02945e288a717822efc05b8bd1003e0fa45e189af179e03941238bca816f2f0c0378bc7014a0a4c5e240a5816e0292074ce4901c3002435e40d78012142a05bcbc305fe00240378bc70fd20422059c009030502860048166803f2fec2bf801f043102660048e6c80df01bc01580fb014101be00480a100de2f441808bbf179a08343a086d30b562e5423e89b11d0a0d7404c8bc081430284052c8a7178102860048bcd178a0c044cb8b1306c6026624c8108812b00240e0406f80d6217400f8bc300de14bc243406f90ba007c035806f04de2f12037c00910ba007c0358bc306020aec709854a80d715fc04c405b9ae615fc0208d30805f08ac141402383320d5c4ad855500b50026017857f004600242a481d3008a00242a4802f1ae215fc01187aa801315fc011806f008a0024035406f801215fc01184be80d708a46b24045849e045a004c931001201ac022806f01f6008c092406f80de002402282ff01f6008c001800701662df2037c0fb004600ac0228091001203d4037801b016e121a037c045001203d46aa810d1a89002608b8185127e04ec004815f025a09540e4816c80d701ac23880fb0046011407a8291102203ec0158045005e01ac042840d000e02545be806f177d025607d802b008a00bc00d8d45188601be04a8831083a082c3bd889708fa26c411083df09620282035c04501f601ba022c0450afe008c244404581ea15fc011802b05fe011400e801903122f94178834e808b15fc0358023010a103402283f9012901162bf804500460bfc42d857f005615b474e81e6810706745258560808b00bc2bf806b008a008c2614045808a102406b81a1151e020a022c04501ae065405240d7839e14540f081b701a2067a050c3e71029025620e828880d7008c037806b003a0c12035c06f0a8a01aa037c023022e00bc04a854500de2f4204ac11700462f2c037c02f00361e4a035c023005e074a011c11700d600bc037845301d2035c00e80231bbd020e76782bf03c2065404a85ef028101be16981a303a22a3c741806b022e00bc037827d0e9a27440f9821d010e229c06c86fb10ea176411083531d9e0ef43bb8083014203ac2a480d701c21cac68940eb822e03ac622872b1a1103ae2e5872b040102862f485490a0e351a041c06b005e06c408b802f0106152406b8b5a81072cb43958b4480df3a0c01781d1151e0a0c09a82b900d63a6c03780830142035c0bc85ca8143020c037806b022e02842a481791a110286017808300de045c0bc8d12810701ac08b802f0106354c2a48d46810701ac01785e10a92141a037c06b022e00bc35d811b01ae0802035c02f00d602843ce406b822e00bc035897501de01ac041833f01fe045c006806f01ea1f94075804f110103ae01781730416106c368821f0d1618e4075408380d60cfc0358975022e040c340811700d603fc4ba8103119a0bc4157846b0e3a01bc082808308da22b4228847707aa172420883b708c9041634f802f01ea05a43088b668207003468740ff80d6045c01788f90f1d01ae17f802f0a8a043c74e85e1005e151408182ff021e0414035802f0a8a082c17f8e13009e04bc2b78b0504d6081436886c912b239240ab81a3033a09d4208801d08da03fc22883d51bd101ae01781170a8a0bfc0878105020601bc027802f08da1dec2a2811718fe2c14456826b08a211dc2e483b700d6071c232410f822e00bc08741038a8a045c0178103021f003468941038a8a040c01785e08207045c037802f05fe1514082801d01ea2dd46e28cdd1d3a046463982f10206082c6f48dfb04360fcc31c884f0d160ab420786d10ef220c2082ce9d030101ae2a282ff005e01ac70282f11d3a321a077c68104f503ae00e8df281c331e46288c3d18ca31cc64183630d25037e742837103e9020e07a8cc880d703d46e9402f805e01ac08b402f805e024c04140b796fa0bc45df40b38036310a049c57f0071020e017806b010500860108d0e810709bc1bb80f50262020c015800d00ee049405982770101020e17f807b001a343c74e802080d703ec017403d84f20cf2017c57f012600bc02085cb01ae2092017c02f00d600f203bca7f03c20b84246406b8106229c03b806a8167001c17780b680ef01dc2dc8a7f016625a428180dd0bfe095c06e80070eee0f2422381470dc9) (ReplayFast.packedGroup 6 0x2435f405b8012251a02cc009124501560048e4e807b0024706403b80120d4201bc0090c1500ce00488e0802f005c147806e802f002400b800f1ada00cc5ab88a70576357a019c8d11a2217cc006403188ba1f3c0b54017802e353c00489750e2e3132017c0090e2d005e07d8d10801f005c00780311ae5003e0078017914e355a007c00f002e00ba007c1611aca0024007401790ba35946bc80091ae6247c00b8d5680632174017cd09005e35cc6b2800d003601bc01881a305a500c600487e9188a035400380090e821e5c47783e70b3100be6a3898b006600b600486e88053083404c402180121bb200fc0090e810046004891e801f08446ba4005800a000c287800f002203640148451003e0394016806f0056008417e82ff000a00ec0178037007a00c4476403d86020bf409e844709461012018c00900620adc6a3403b803e0c04072802d024900ce1ff8d468063002400d8d450322310a014c01f06020394016806f00560084008803105fa0bfc002802901b20dac0178037065e048c01d803d06160824378866b0e3200cc0758ab715d235c42098d9a807b00ec18586f30dea068c369819f04d608145548d4680770f9c1e783eb027a310c628815d188900be00880d9005a00ac010801f000a097412b866b005e016a019c0050022007c016802b005f0c0407282fd107e086c12987b900b20c743ad848f1a86353c04a8c3e805b00c40194029806200cc0108011048600c401d802b005a1e8401480910cd604f4088826105461e9c3ed87dd087e034a014c01f01ca0c0417e8028805b097c13181b9021900a641f82530fa90086018801105ce0b7c14188ce8023007c072803502a20c04072801f002200d401882ff0d8601fc002803b004206d4547802f033e223c015829b052e1f7402a87a70f760434250802d00521f243d0843d049602da01ac00d004d008610e85030342043c02e82bf031a16241df82ed05fe113c1cf4011820200440a8850310c60872008c101003e039417e8011043a022c0d688c900410046072801f05fa09f40d08119002200aa018c01f01ca0bf401e802b006200440ea8151091900c601e802b003e00140188049001900c606c803d00560c0417e800500b6095c12a8037006200d437280af068222a2018c30105fa094c0028031011a007c18080e505fa20fc03687b90f5a053c3d8405b81b20b7c00f830101ca0bf400280c50182134c42f84f7088204e4201813d032a097441f80cb0f7101262888237025a0b32010c011004100f602480d90079012608c809b0a2d00f600f80e505fa03e409380670716145c11b844d00be0044013c0471a0d007e00f80270066010468b80471d06054401e810901b2047c03384e100bd00ce03981d1023200cc06c8066804f007c024805b004e00ce0438511000a01cc08c823701b204b401981bd0bb901ce0438e1b10fa01ca017c2e702322a3a013c05b0092007c043802705a63a0c0da802e804f0edc013405b8602010403a805b100d01d600480410092007c18082ff076e009c02380ed04fd016e02082ff00b6011c090827e80b7012400f805b1406112c270405b8092016c11e801f04b6021c21380bd017e03e4039808903d6050c084854080b70104024801f010e0bf4002805b082201d420f805f084e036406a80bb00e602240eb81ed02860874317838480bf03e402f812680eb002402085fb008e04744b88d2a80bf0bf4288863b078e14ec2ee405b9296041c0a24049803e021c18080e505fe012403380d901b6017c03a812f09a602d405c804100b6349469b8413045a1f0205cc00906020bfc05680b90a6637fa05cc0b905fe02b40618c771c06061c69b40c385fe0c0403f822d0f821f0c20986ac81730c0417e82ff1a3636e46e38dcb0082104c03f88410fad02d6097815900120bfc056830100fe02d441c87c3045a34b42fc8d3c816b002417f830100fe007435687c3045a059c6384075860201d406484cf0851019e04380e501f2049c0198af9018a0c5c02fc103048100ce09b80328093021c18080e501aa03e409380510886134c21480338a4601d200fc01f00d600cc00c830105fe2f5c5ea8bd917c60a545f04033803e216c0048067003e017c06a8005045a23844a3859f04d60824197866b015e00cc024819e80cf0bf40c9405f80be00645f0800906020bf410a8b7e80bf015c015405d951e068415e821c806b039400280d5006a014402e885f15e6095c019808b032d017618080e5000a2be428c8033016a022c26e405192962184347403581aa0bf4211877709de110c223813d0bed007e00f81b91419007e002801f006a014402e8059151e087202ec01f033a068c10480ee80b308dc06c812d0db1014600f80510339015e004816703cd014601a800500a2015c213841f0272016406c81b50439016607282fd0792030411b819680af144402b85f7018613bc26c85d680af0bfc035830100fe02b4015851101b20354063821d1466177c15282990172038c00c82d680a3068c01a806b0602039417e851105fe0014028821d032e0a9414c80f7105203f424184f70aea0f2405c80bb0bbd014617e8511000a08dc06c812d0bbe107c1e4817500120144015403581160ba4035850f000a00d40f881f900ad00d6002801f011600d401880db00b20bbc0dd405985fa)) (q (ReplayFast.packedGroup 6 0x145954011800215fc0558041001a31ca007c00f0e8a0002007c31b000215fc055804100aa38ec0068c7318da31840078c6718aa01e40058c26801f31545148001008231cc512803d03fe038470e8e49079a0834014815503ba001459583630112021c55a81a500ba022c22a845907560fbc1138c70801b00740004003800215fc055817b01c239240aa8001003a15fc24740018006093c0004003822e00060128017000600040948d49001a00fc09240018006009443b8d59000203140a4801310760172001c00f002e000c00888a70afe3412007c14d000600040078015020a02b200ac015003602ec037401b8036000a00ac021002e000c07f8001001e1174033800d007e0a1a001c0251ace00040078017000a2d3405e8d55004e0d7428d801510ee000c683802108ba390415940158002003c0128d67002e00145a680bd1aaa009c28d835d1942117c00a8c43056621642988d06802b00946b38ca10002003c00b8005169a02f46aa851b002a02ba013c001001e00946b38017000a2d3405e8d55004e0fb47208c42804f000400780251ace009c0188020804f00946b38001001e01b40284025914e009c4c58d45004a02e46834025804e23445a68017004e262c6218d5507e6000401240278602029c013403581d23a32013c027114e34141808e9d188200bc6a140279316009c00d806f05a60744000800f006a005c01b800514162c9c1bf8086806f007c47781a30002003c1f98e8d00ba0d8c01b4035800a035c35a801b00de009c16981a30002003c01a8333156a00dc593809904162d2201ac027003601bc16981a3060200040538034806f06e40d98b3e806b00140078b53189234341b18665002d009e42e80348017013c038400180ea01dc0058d4900ea01dc00580fb025203cc000400b806e002c01380770052005a013c0fb00ee00ac013802385a60e640118e82806f002c03b801701f620f44c58080801700e43ba81a300b601dc07d800b06e6067c031806b0069002e03b800b01f609bc01080170086068c02d835d00ba02941b9819f0072038432d877500a6018c45f8561006e1644106814f0b5a14b46a5405b812e0d62029c19f06e6030c0b2403783461dd42d180550f0a067c1358073033a035c35a893104de0b4c042840d038a13dc27f842b011e018c041856712b629dc1ae845107b60f74481830900ba02d401b82e7053e0a6c2d4850507121fdc42a8937097a0eac09f40398a1a014c01c827100ee002c28680530072016c28a8017008603ec03f83e107ce0174046835d117e025c0d18080812f0d5c0ce83bb033d020600f88ef01323a341068c3e80ff014c20e803880b713dc1f183e507f610ca029c46f068e256a01cc0390a2a01dc1378021002e007c477800b01f62454112840d06de1144233849d00560b741ab83bf07b20dfc2b281a302a63a340298c4f00b6312a029c17502fd00e628a850d00ee010c005826f004213f409580530a0200e421285d68073119c28684ff0baa00e2029c4fd08ce11442868515025609bc20684ff0baa0e3c1f3805300ba18cc1ae807f06ae09ac2c281a0808701dc00b800b01f634140218d4280eb01d403bc0fb022d01d607d807500ee0f34006807b010101de07d83cd05fe01d4006807b00de006c74e80b880eb0f34015807b004d010e106802c8043229c6b180751ae2008405b800e804301dc0028b5b01ea358c010897518a2005c1f9821301ae1a2c04f8043013101de07d8d128043008418682ff1d3a31441f9801680eb00145ad4009803a0022035c5150199017e08b846480b715ac0f18e0e80a3000c650404d8afe349a025c02b00f60512024c20d0129011e105805a808b15fc056403980a60e3a001c039008a000c098804c8007011445380391a86011c0608002808f00e402440038006025c02580470072000c0678d488097011c00180cf0072229c02540478072229c08b80470097013417f826f0c2e04cc1ae805d1d3a20fa023c0030a2a045c01c865d1a9100e62bf80410072000c28a865d100d00e6020857f008e001401c801d1a4a2d0c05e8d2a808f229c2fd801d0239000e02288a7008e09bc0258003009a350c6a5891107ce01d2025c04708fe169403580050151011e02288a70bf6011c001857f0072010408e805f1a4a038470e800516860d8c18683e91a55011e022801d008e012c07d804c809703ec02288a71a86012c6a54047803a011445380471a86352c098804b801e01440028b48808f0074022804b008e00ac68186830099017e2bf809c80a30d8c02f404d800a1fc4026804b8096005a026c00f009a229c0248d05002e004432e8128809b229c0248515002e012c6828d0d031e017a025c20d0cb20262024c0450007000c2bf8d06804b026c0074003800601346b34003914e3554001800f004a02ca001c8a71aaa0f34025898700ee273c4518b4d017e310c00380dd00062c0c024825d00a2095c30f86e4818b003c1b188d116a1030e1e289e48183004400b40bf87d6026a05ec3e9013502ee4a081d10019002600480ec8173002412640b780120aea05ac009093102be00481768137002434a409580120dea046c0091299022e00484c08113002441940878012259a03fc009157d01d6004821080e70024326406d80120c62033c00911e1017e004892880bb) (ReplayFast.packedGroup 5 0x688a7000a0084001800716ba000c00082ff01ae1ad44ac86b900450006001857f1a2e000c0008041007a07fc6cf80111b55001e00780211b42000e0078001000601345668ac916d601046f4803d01ae007c0ff86b511de001c6ea8363156a021c04480a100ba10d425b83ab08aa192432a871f04a20fd41068abb066d001e007804d05fe00bc19140038002002400c80030cd20bfc009400380320024001800b002d000e00c80150012035c4ac80030b72001c4088b69158a2b04016820912760f9c1e883d300ba0234248845706ce10bc20c4019802a00f40ff845d0112019c5b84015800200240208b7500322ffc00e8ddf06c60174050809507ce06a46394009801e00042bf80151a5e00240498d24802b003c2bf8b430b1a349417f8014800700042bf802502b2000c0158b431a5e0d8c051841102d6017c38280e71919000e000802502b200f40ff80190036000c5ff80111631006e6fe8b73002311740444003801e000401e81ff004a05640088033003609ac7418003004e2dd4044810b0c61009e06b8959004a00442bf894904e6104402f8044804b003c00880010afe3774692822d0082377c023803318ce0064135827317e6042c0584011801e15fc17f8011002b3a74025401185fe00bc0088015069d008601280211b39009603e800f1b76000408e803d03fe02445598ab10afe346422e800516ca0ed401d836506c2367406b895900b20f5421684bd00920fda010c0010afe34640508c60803b0bfc00ace9d0017003c03d800a801f000400e8015131631bc00780010092008200ac021005e003e00a8301000a2d744538d9d001e008e74e8c548043000400e80050afe01842bf80151686262c6198363016a34aa00dc22d008d0056000801d002a367c2bf8d2506023a7400bc02f18cd005600a898b0015005600080230ce200042bf802300560c04009ce9d00ad003e1b180b51b4d002e2bf81450002000c007800b0036000c00780150017002c00780010006005c049801302c600840d1819d00b6240c0e682e7048200941b9895b10620a9a012c46f10620892010c03502dd004e00780030002004c032801b803a146c6d380df1b4100560068d9d002a3682009c00f0006000400d8515118a035c35a8959003a004c6ce401b81c2003403440178002000c006802f0ce100561f580b280271ae46d0401180320002007c02f0007000400182010022003c00980f518a622f405940138afe02ac000857f0c0200b2008c00f03960002001c001003a003c634800318d600442798c610022117401e81ff0112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25706 : (runProg 6 (evenMask 217) (s25706,get4 s25706 0) p25706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h69 h73 h75 h85 h89 h99 h115 h117 h118 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s25706 := ⟨⟨⟨⟨⟨⟨(R u65 Z23 65),Z4873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1275 u9 9) u17 17),Z6114,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2177,Z7145,Z2177,Z2177⟩,⟨Z3114,Z7802,Z3114,Z3114⟩⟩,⟨⟨Z377,Z5189,Z377,Z377⟩,⟨(R u85 Z1512 85),Z6417,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2341,(R Z7280 u122 122),Z2341,Z2341⟩,Z3395⟩,⟨⟨Z671,Z5474,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6668,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2482 112),Z7488,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3663⟩,⟨⟨(R Z1014 u4 4),Z5744,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1989,Z7043,Z1989,Z1989⟩,⟨Z2822,Z7614,Z2822,Z2822⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z179 68),Z5060,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1360,Z6184,Z1360,Z1360⟩,⟨Z2227,Z7188,Z2227,Z2227⟩,(R Z3156 u117 117)⟩,⟨⟨Z496,Z5262,Z496,Z496⟩,⟨(R u96 Z1557 96),(R (R Z6498 u89 89) u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),(R Z7414 u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3452⟩,⟨⟨Z723,Z5603,Z723,Z723⟩,⟨Z1762,(R Z6898 u122 122),Z1762,Z1762⟩,⟨Z2628,Z7529,Z2628,Z2628⟩,Z3716⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5787,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2026 u99 99),Z7078,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R u113 Z2930 113),(R (R Z7698 u89 89) u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4104⟩⟩,⟨⟨⟨Z263,Z5100,Z263,Z263⟩,⟨(R Z1408 u89 89),(R Z6308 u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2269 112),Z7217,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3258⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5306,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1603 96),(R Z6569 u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),(R Z7443 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3528⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5661,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u68 Z1864 68),(R Z6948 u89 89),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2677 u115 115),Z7563,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3774⟩,⟨⟨(R u85 Z1175 85),Z5832,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2065 112),Z7097,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,(R (R Z7738 u99 99) u122 122),Z3018,Z3018⟩,Z4492⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5140,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1452 96),Z6342,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2314,(R Z7248 u99 99),Z2314,Z2314⟩,Z3322⟩,⟨⟨Z621,Z5388,Z621,Z621⟩,⟨(R u96 Z1645 96),(R Z6600 u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),Z7462,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3615⟩,⟨⟨(R Z934 u81 81),Z5706,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1928,(R (R Z6989 u89 89) u122 122),Z1928,Z1928⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7595,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3832⟩,⟨⟨(R u32 Z1216 32),Z5870,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2133 u73 73),(R Z7126 u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z3050 u115 115),(R Z7776 u99 99),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4904,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1307,(R Z6134 u99 99),Z1307,Z1307⟩,⟨(R Z2185 u122 122),Z7151,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z3128 u57 57)⟩,⟨⟨(R u68 Z386 68),Z5211,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1522 32),Z6422,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2345,Z7398,Z2345,Z2345⟩,Z3417⟩,⟨⟨Z679,Z5531,Z679,Z679⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6700,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z7493,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3670⟩,⟨⟨(R u68 Z1021 68),Z5748,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1994,Z7047,Z1994,Z1994⟩,⟨(R (R Z2835 u115 115) u117 117),Z7619,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z184 68),Z5065,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1371,(R Z6199 u99 99),Z1371,Z1371⟩,⟨(R Z2236 u99 99),Z7194,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R Z3182 u54 54)⟩,⟨⟨Z503,Z5266,Z503,Z503⟩,⟨(R u32 Z1573 32),(R Z6512 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),Z7419,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3462⟩,⟨⟨Z740,Z5628,Z740,Z740⟩,⟨(R u3 Z1774 3),(R Z6906 u89 89),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2648,(R Z7535 u99 99),Z2648,Z2648⟩,Z3758⟩,⟨⟨(R Z1121 u54 54),Z5799,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2032 48),Z7082,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,(R (R Z7703 u89 89) u99 99),Z2958,Z2958⟩,Z4212⟩⟩,⟨⟨⟨Z287,Z5117,Z287,Z287⟩,⟨(R u32 Z1420 32),Z6318,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2280 112),Z7221,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3262⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5345,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1607 96),(R Z6573 u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),Z7449,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3553⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5686,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1879,(R Z6960 u89 89),Z1879,Z1879⟩,⟨(R u49 Z2698 49),(R Z7581 u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3808⟩,⟨⟨(R u85 Z1186 85),Z5840,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2074 112),Z7101,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3028,(R Z7745 u122 122),Z3028,Z3028⟩,Z4572⟩⟩,⟨⟨⟨(R u3 Z317 3),Z5145,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1463,(R Z6360 u89 89),Z1463,Z1463⟩,⟨Z2327,(R Z7258 u99 99),Z2327,Z2327⟩,Z3331⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5394,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1649 96),Z6616,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2469 48),Z7470,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3619⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5714,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1942,(R Z7001 u99 99),Z1942,Z1942⟩,⟨Z2787,(R Z7599 u99 99),Z2787,Z2787⟩,Z3849⟩,⟨⟨(R u96 Z1229 96),Z5895,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2144,Z7130,Z2144,Z2144⟩,⟨Z3067,(R Z7781 u99 99),Z3067,Z3067⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4932,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1324,Z6148,Z1324,Z1324⟩,⟨Z2189,Z7156,Z2189,Z2189⟩,Z3137⟩,⟨⟨Z459,Z5236,Z459,Z459⟩,⟨(R u32 Z1533 32),Z6436,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),Z7404,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3434⟩,⟨⟨Z702,Z5562,Z702,Z702⟩,⟨Z1750,Z6887,Z1750,Z1750⟩,⟨(R u113 Z2518 113),(R Z7498 u122 122),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3679⟩,⟨⟨(R u68 Z1029 68),Z5765,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2007,Z7052,Z2007,Z2007⟩,⟨Z2840,(R Z7627 u122 122),Z2840,Z2840⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z5070,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨(R Z1385 u11 11),(R Z6224 u122 122),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2248 48),Z7205,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3207 u122 122)⟩,⟨⟨(R Z507 u73 73),Z5278,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1578 32),(R Z6533 u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),(R Z7434 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3493⟩,⟨⟨(R u75 Z762 75),Z5632,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1820,(R Z6914 u122 122),Z1820,Z1820⟩,⟨(R (R Z2652 u50 50) u51 51),Z7539,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3762⟩,⟨⟨(R u85 Z1127 85),Z5824,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2044 48),Z7087,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7711 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4344⟩⟩,⟨⟨⟨Z292,Z5121,Z292,Z292⟩,⟨(R u32 Z1431 32),Z6326,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,Z7226,Z2295,Z2295⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5365,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1632 32),(R Z6580 u99 99),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2433 112),(R Z7453 u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3560⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5697,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6964,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 Z2774 118),(R Z7586 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3823⟩,⟨⟨(R u85 Z1190 85),Z5855,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7106,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3035,Z7765,Z3035,Z3035⟩,Z4644⟩⟩,⟨⟨⟨Z346,Z5160,Z346,Z346⟩,⟨Z1482,Z6376,Z1482,Z1482⟩,⟨Z2333,(R Z7263 u99 99),Z2333,Z2333⟩,Z3339⟩,⟨⟨Z648,Z5401,Z648,Z648⟩,⟨(R u96 Z1653 96),Z6632,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R Z7476 u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3637⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5729,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u118 Z1956 118),(R (R Z7006 u99 99) u122 122),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2796,(R Z7604 u99 99),Z2796,Z2796⟩,Z3856⟩,⟨⟨(R u96 Z1238 96),Z6049,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2153,Z7136,Z2153,Z2153⟩,⟨Z3088,(R Z7786 u99 99),Z3088,Z3088⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5053,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R Z1356 u89 89) u122 122),Z6164,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R Z2214 u11 11),Z7161,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3150⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5258,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),Z6443,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),Z7409,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3441⟩,⟨⟨Z718,Z5588,Z718,Z718⟩,⟨Z1756,(R Z6892 u99 99),Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z7522 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3703⟩,⟨⟨(R u85 Z1070 85),Z5775,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2019,Z7072,Z2019,Z2019⟩,⟨(R u118 Z2869 118),(R Z7631 u122 122),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5083,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u75 Z1403 75),Z6298,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2255 48),Z7211,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3235⟩,⟨⟨(R u75 Z544 75),Z5298,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1599 96),Z6548,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),(R Z7438 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3503⟩,⟨⟨Z774,Z5641,Z774,Z774⟩,⟨(R u68 Z1857 68),(R Z6937 u99 99),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2673,Z7545,Z2673,Z2673⟩,Z3767⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z5828,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u48 Z2050 48),(R Z7092 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,(R Z7733 u99 99),Z2999,Z2999⟩,Z4444⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5133,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1445 96),Z6335,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2309,(R Z7241 u89 89),Z2309,Z2309⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z5374,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u32 Z1640 32),(R (R Z6592 u99 99) u122 122),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2437 112),(R (R Z7458 u99 99) u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3589⟩,⟨⟨Z920,Z5702,Z920,Z920⟩,⟨(R (R Z1922 u69 69) u117 117),Z6969,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u118 Z2778 118),Z7590,(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3828⟩,⟨⟨Z1199,Z5861,Z1199,Z1199⟩,⟨Z2112,(R Z7121 u89 89),Z2112,Z2112⟩,⟨Z3044,(R Z7772 u99 99),Z3044,Z3044⟩,Z4696⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5183,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u85 Z1501 85),Z6396,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2337,Z7271,Z2337,Z2337⟩,Z3378⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5414,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),Z6652,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),Z7484,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3649⟩,⟨⟨Z991,Z5738,Z991,Z991⟩,⟨(R u118 Z1966 118),Z7038,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2809 u51 51),(R Z7609 u122 122),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3862⟩,⟨⟨(R u96 Z1245 96),(R Z6090 u122 122),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2164,(R Z7141 u99 99),Z2164,Z2164⟩,⟨(R Z3104 u122 122),(R (R Z7794 u99 99) u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z4878,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6120,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2180,Z7146,Z2180,Z2180⟩,⟨Z3115,Z7817,Z3115,Z3115⟩⟩,⟨⟨(R Z378 u4 4),Z5192,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R Z1515 u89 89),Z6419,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2342,Z7282,Z2342,Z2342⟩,Z3397⟩,⟨⟨Z676,Z5478,Z676,Z676⟩,⟨Z1712,Z6672,Z1712,Z1712⟩,⟨(R u112 Z2483 112),(R Z7490 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3665⟩,⟨⟨(R Z1015 u4 4),Z5745,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1990,(R Z7044 u99 99),Z1990,Z1990⟩,⟨Z2823,(R Z7615 u122 122),Z2823,Z2823⟩,Z3869⟩⟩,⟨⟨⟨(R u68 Z181 68),Z5062,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1362,(R Z6192 u89 89),Z1362,Z1362⟩,⟨(R u75 Z2228 75),Z7189,(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R Z3157 u117 117)⟩,⟨⟨Z497,Z5263,Z497,Z497⟩,⟨(R u96 Z1558 96),(R (R Z6500 u89 89) u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),Z7415,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3455⟩,⟨⟨Z724,Z5605,Z724,Z724⟩,⟨Z1763,Z6900,Z1763,Z1763⟩,⟨Z2645,Z7530,Z2645,Z2645⟩,Z3719⟩,⟨⟨Z1095,Z5788,Z1095,Z1095⟩,⟨Z2027,(R Z7079 u122 122),Z2027,Z2027⟩,⟨(R u113 Z2933 113),(R (R Z7699 u89 89) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4124⟩⟩,⟨⟨⟨Z267,Z5104,Z267,Z267⟩,⟨Z1413,Z6310,Z1413,Z1413⟩,⟨(R u112 Z2273 112),(R Z7218 u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3259⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5309,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1604 96),(R Z6570 u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),(R Z7444 u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3531⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5671,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1865 u99 99),(R Z6950 u99 99),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R Z2678 u115 115),(R Z7578 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3793⟩,⟨⟨(R u85 Z1177 85),Z5833,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2067 112),(R Z7098 u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7739 u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4496⟩⟩,⟨⟨⟨Z308,Z5141,Z308,Z308⟩,⟨(R u96 Z1456 96),Z6344,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2315,Z7249,Z2315,Z2315⟩,Z3324⟩,⟨⟨Z622,Z5391,Z622,Z622⟩,⟨(R u96 Z1646 96),Z6604,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),(R Z7465 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3616⟩,⟨⟨Z936,Z5707,Z936,Z936⟩,⟨Z1931,(R Z6991 u89 89),Z1931,Z1931⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7596,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3842⟩,⟨⟨(R u32 Z1218 32),Z5871,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2134 u73 73),(R Z7127 u89 89),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z3051 u115 115),(R Z7778 u99 99),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4910,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1315,(R Z6136 u99 99),Z1315,Z1315⟩,⟨(R Z2186 u122 122),Z7152,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R Z3130 u57 57)⟩,⟨⟨(R u68 Z391 68),Z5217,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1523 32),Z6423,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2346,Z7401,Z2346,Z2346⟩,Z3418⟩,⟨⟨Z680,Z5537,Z680,Z680⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6704 u122 122),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7494,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3672⟩,⟨⟨(R u68 Z1023 68),Z5751,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1996,Z7049,Z1996,Z1996⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7620 u122 122),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z185 68),Z5066,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1373,(R Z6200 u99 99),Z1373,Z1373⟩,⟨Z2242,Z7196,Z2242,Z2242⟩,(R Z3184 u54 54)⟩,⟨⟨Z504,Z5267,Z504,Z504⟩,⟨(R u32 Z1574 32),(R Z6520 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R Z7420 u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3465⟩,⟨⟨Z748,Z5629,Z748,Z748⟩,⟨(R u3 Z1783 3),(R Z6908 u99 99),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7536 u99 99) u122 122),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3759⟩,⟨⟨(R u85 Z1122 85),Z5820,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2035 48),(R Z7084 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,(R (R Z7704 u89 89) u99 99),Z2959,Z2959⟩,Z4236⟩⟩,⟨⟨⟨Z289,Z5118,Z289,Z289⟩,⟨(R u32 Z1425 32),Z6320,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2285 112),Z7223,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3264⟩,⟨⟨Z565,Z5360,Z565,Z565⟩,⟨(R u32 Z1627 32),(R Z6574 u99 99),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2430 112),(R Z7450 u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3555⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5692,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1885,Z6961,Z1885,Z1885⟩,⟨(R (R Z2705 u21 21) u54 54),(R Z7582 u89 89),(R (R Z2705 u21 21) u54 54),(R (R Z2705 u21 21) u54 54)⟩,Z3820⟩,⟨⟨(R u85 Z1187 85),Z5849,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2076 112),Z7103,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3029,Z7746,Z3029,Z3029⟩,Z4588⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5146,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1466,Z6364,Z1466,Z1466⟩,⟨Z2329,(R Z7259 u99 99),Z2329,Z2329⟩,Z3333⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5395,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1650 96),(R Z6620 u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R Z7471 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3620⟩,⟨⟨Z967,Z5718,Z967,Z967⟩,⟨(R Z1948 u54 54),(R Z7002 u99 99),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2789,(R Z7601 u99 99),Z2789,Z2789⟩,Z3852⟩,⟨⟨(R u96 Z1232 96),(R Z5943 u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2145,Z7133,Z2145,Z2145⟩,⟨Z3077,(R Z7783 u99 99),Z3077,Z3077⟩,Z4761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5001,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1327,Z6156,Z1327,Z1327⟩,⟨Z2203,Z7157,Z2203,Z2203⟩,Z3138⟩,⟨⟨Z471,Z5242,Z471,Z471⟩,⟨(R u32 Z1534 32),(R Z6438 u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),Z7405,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3436⟩,⟨⟨Z704,Z5563,Z704,Z704⟩,⟨Z1751,Z6888,Z1751,Z1751⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z7500,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3697⟩,⟨⟨(R u68 Z1031 68),Z5766,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2013,Z7068,Z2013,Z2013⟩,⟨(R Z2864 u54 54),Z7628,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z5071,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u75 Z1394 75),Z6228,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2249 48),(R Z7206 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3211⟩,⟨⟨(R Z508 u73 73),Z5280,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1580 32),(R Z6535 u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),(R (R Z7435 u89 89) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3495⟩,⟨⟨Z765,Z5633,Z765,Z765⟩,⟨Z1821,Z6932,Z1821,Z1821⟩,⟨Z2669,Z7542,Z2669,Z2669⟩,Z3763⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5825,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u48 Z2045 48),Z7088,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7717 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4352⟩⟩,⟨⟨⟨Z293,Z5122,Z293,Z293⟩,⟨(R u32 Z1432 32),Z6328,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2300,(R Z7238 u89 89),Z2300,Z2300⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z591 u4 4),Z5368,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1633 32),(R Z6586 u99 99),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2434 112),(R Z7454 u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3561⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5699,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1899,Z6965,Z1899,Z1899⟩,⟨(R u118 Z2775 118),(R Z7587 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3824⟩,⟨⟨Z1192,Z5856,Z1192,Z1192⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7118 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3037,Z7768,Z3037,Z3037⟩,Z4648⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5162,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1485,Z6380,Z1485,Z1485⟩,⟨Z2334,(R Z7264 u99 99),Z2334,Z2334⟩,Z3372⟩,⟨⟨Z654,Z5407,Z654,Z654⟩,⟨(R u96 Z1654 96),Z6640,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),Z7477,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3639⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5730,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u118 Z1958 118),(R Z7007 u99 99),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2797,Z7605,Z2797,Z2797⟩,Z3859⟩,⟨⟨(R u96 Z1241 96),Z6051,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2156,(R Z7137 u99 99),Z2156,Z2156⟩,⟨(R Z3100 u122 122),(R (R Z7791 u99 99) u122 122),(R Z3100 u122 122),(R Z3100 u122 122)⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5057,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R Z1357 u89 89) u122 122),Z6168,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨Z2218,(R Z7167 u122 122),Z2218,Z2218⟩,(R Z3152 u117 117)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5259,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),Z6444,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),Z7410,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3445⟩,⟨⟨Z719,Z5597,Z719,Z719⟩,⟨Z1759,Z6894,Z1759,Z1759⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7523,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3704⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5778,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2023,(R Z7073 u99 99),Z2023,Z2023⟩,⟨(R u118 Z2878 118),Z7632,(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3884⟩⟩,⟨⟨⟨Z247,Z5091,Z247,Z247⟩,⟨Z1404,Z6299,Z1404,Z1404⟩,⟨(R u48 Z2259 48),(R Z7212 u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3248⟩,⟨⟨(R u75 Z545 75),Z5303,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1600 96),Z6556,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),(R Z7440 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3510⟩,⟨⟨Z777,Z5649,Z777,Z777⟩,⟨Z1858,Z6939,Z1858,Z1858⟩,⟨Z2674,(R Z7549 u122 122),Z2674,Z2674⟩,Z3769⟩,⟨⟨(R u118 Z1137 118),Z5829,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2058 112),Z7093,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,(R Z7734 u99 99),Z3005,Z3005⟩,Z4452⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5137,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1446 96),Z6336,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2311,(R Z7242 u89 89),Z2311,Z2311⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5380,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u32 Z1642 32),(R Z6594 u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),(R Z7459 u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3595⟩,⟨⟨Z925,Z5703,Z925,Z925⟩,⟨(R (R Z1923 u69 69) u117 117),Z6970,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u118 Z2779 118),Z7591,(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3829⟩,⟨⟨(R u32 Z1209 32),Z5864,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2115,(R Z7122 u89 89),Z2115,Z2115⟩,⟨(R Z3046 u115 115),(R (R Z7773 u99 99) u122 122),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4700⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5184,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1502,(R Z6406 u89 89),Z1502,Z1502⟩,⟨Z2338,Z7274,Z2338,Z2338⟩,Z3380⟩,⟨⟨(R Z667 u73 73),Z5416,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1658 96),Z6660,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),Z7485,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3656⟩,⟨⟨Z993,Z5741,Z993,Z993⟩,⟨(R u118 Z1969 118),Z7039,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2810 u51 51),Z7610,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3863⟩,⟨⟨(R u96 Z1247 96),Z6098,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2166,(R (R Z7142 u99 99) u122 122),Z2166,Z2166⟩,⟨Z3105,(R (R Z7795 u99 99) u122 122),Z3105,Z3105⟩,Z4854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4882,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6126 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2183 u122 122),Z7148,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3121,Z7832,Z3121,Z3121⟩⟩,⟨⟨(R Z379 u4 4),Z5197,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1520 32),Z6420,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2343,(R Z7291 u122 122),Z2343,Z2343⟩,Z3399⟩,⟨⟨Z677,Z5483,Z677,Z677⟩,⟨Z1723,(R Z6692 u122 122),Z1723,Z1723⟩,⟨(R u112 Z2484 112),Z7491,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3666⟩,⟨⟨(R u68 Z1018 68),Z5746,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1992,Z7045,Z1992,Z1992⟩,⟨Z2833,Z7616,Z2833,Z2833⟩,Z3870⟩⟩,⟨⟨⟨(R u68 Z182 68),Z5063,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1364,(R Z6197 u99 99),Z1364,Z1364⟩,⟨(R u75 Z2231 75),(R Z7191 u89 89),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3158⟩,⟨⟨Z498,Z5264,Z498,Z498⟩,⟨(R u96 Z1559 96),(R Z6504 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),Z7416,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3456⟩,⟨⟨Z738,Z5606,Z738,Z738⟩,⟨Z1770,Z6903,Z1770,Z1770⟩,⟨Z2646,(R Z7531 u99 99),Z2646,Z2646⟩,Z3735⟩,⟨⟨Z1112,Z5791,Z1112,Z1112⟩,⟨(R Z2028 u99 99),Z7080,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u113 Z2936 113),(R (R Z7701 u89 89) u99 99),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4164⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5110,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1418 32),(R Z6314 u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2274 112),Z7219,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3260⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5340,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1605 96),(R Z6571 u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),Z7445,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3533⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5681,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1871,Z6951,Z1871,Z1871⟩,⟨(R u49 Z2692 49),(R (R Z7579 u89 89) u99 99),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3794⟩,⟨⟨(R u85 Z1178 85),Z5835,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2070 112),Z7099,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7740 u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4512⟩⟩,⟨⟨⟨Z309,Z5143,Z309,Z309⟩,⟨(R u96 Z1457 96),Z6346,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2319,Z7256,Z2319,Z2319⟩,Z3326⟩,⟨⟨Z628,Z5392,Z628,Z628⟩,⟨(R u96 Z1647 96),Z6608,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),Z7466,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3617⟩,⟨⟨(R u3 Z942 3),Z5712,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1933,(R Z6992 u99 99),Z1933,Z1933⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7597 u99 99),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3847⟩,⟨⟨(R u32 Z1219 32),Z5872,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2135 u73 73),(R Z7128 u99 99),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3052,(R (R Z7779 u99 99) u122 122),Z3052,Z3052⟩,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4916,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1316,Z6140,Z1316,Z1316⟩,⟨(R Z2187 u122 122),Z7154,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R Z3131 u57 57)⟩,⟨⟨(R u68 Z392 68),Z5224,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1531 32),Z6424,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2347,(R Z7402 u99 99),Z2347,Z2347⟩,Z3420⟩,⟨⟨Z694,Z5543,Z694,Z694⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6712,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2508 113),Z7495,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3675⟩,⟨⟨Z1024,Z5752,Z1024,Z1024⟩,⟨Z1997,(R Z7050 u122 122),Z1997,Z1997⟩,⟨(R Z2838 u115 115),Z7621,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5068,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1375,Z6208,Z1375,Z1375⟩,⟨(R u48 Z2243 48),(R Z7199 u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u118 Z3192 118)⟩,⟨⟨Z505,Z5272,Z505,Z505⟩,⟨(R u32 Z1575 32),(R (R Z6524 u89 89) u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),Z7421,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3488⟩,⟨⟨(R Z749 u11 11),Z5630,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6909,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7537 u99 99),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3760⟩,⟨⟨(R u85 Z1124 85),Z5821,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2039 48),Z7085,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,(R Z7705 u89 89),Z2962,Z2962⟩,Z4288⟩⟩,⟨⟨⟨Z290,Z5119,Z290,Z290⟩,⟨(R u32 Z1426 32),Z6322,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),(R Z7224 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z5362,(R (R Z586 u4 4) u11 11),(R (R Z586 u4 4) u11 11)⟩,⟨(R u32 Z1628 32),(R Z6575 u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),Z7451,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3557⟩,⟨⟨Z883,Z5694,Z883,Z883⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6962 u99 99),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 Z2771 118),(R Z7584 u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3821⟩,⟨⟨(R u85 Z1188 85),Z5852,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2083,(R Z7104 u122 122),Z2083,Z2083⟩,⟨Z3031,Z7747,Z3031,Z3031⟩,Z4596⟩⟩,⟨⟨⟨Z334,Z5147,Z334,Z334⟩,⟨Z1473,(R Z6366 u99 99),Z1473,Z1473⟩,⟨Z2330,(R Z7261 u99 99),Z2330,Z2330⟩,Z3335⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5396,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1651 96),Z6624,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),Z7472,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3632⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5720,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1950 u54 54),(R Z7003 u99 99),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2790,(R (R Z7602 u99 99) u122 122),Z2790,Z2790⟩,Z3854⟩,⟨⟨(R u96 Z1235 96),Z5951,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2146,(R Z7134 u122 122),Z2146,Z2146⟩,⟨Z3078,(R (R Z7784 u99 99) u122 122),Z3078,Z3078⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5007,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1354 u89 89),(R Z6158 u122 122),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2211 u11 11),Z7159,(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3141⟩,⟨⟨Z472,Z5247,Z472,Z472⟩,⟨(R u32 Z1535 32),(R Z6440 u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),Z7407,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3437⟩,⟨⟨Z706,Z5565,Z706,Z706⟩,⟨Z1752,(R Z6890 u89 89),Z1752,Z1752⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7512 u89 89),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3699⟩,⟨⟨(R u68 Z1035 68),Z5767,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2017,Z7069,Z2017,Z2017⟩,⟨(R Z2866 u54 54),Z7629,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z5072,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨Z1395,Z6294,Z1395,Z1395⟩,⟨(R u48 Z2253 48),Z7207,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3222⟩,⟨⟨(R Z509 u73 73),Z5287,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1581 32),(R Z6536 u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2402 48),(R Z7436 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3496⟩,⟨⟨(R u75 Z767 75),Z5636,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1830,Z6933,Z1830,Z1830⟩,⟨Z2671,(R Z7543 u122 122),Z2671,Z2671⟩,Z3764⟩,⟨⟨(R u85 Z1129 85),Z5826,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2047 48),Z7089,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7720 u89 89) u122 122),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4432⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5124,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1440 96),Z6333,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2303,(R (R Z7239 u89 89) u99 99),Z2303,Z2303⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z5369,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u32 Z1634 32),(R Z6588 u99 99),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2435 112),(R Z7455 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3572⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5700,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1919 u69 69),Z6967,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u118 Z2776 118),(R Z7588 u99 99),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3825⟩,⟨⟨Z1193,Z5857,Z1193,Z1193⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7119 u89 89) u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3038,(R Z7769 u99 99),Z3038,Z3038⟩,Z4656⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5167,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1490 u21 21),Z6388,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2335,(R Z7269 u122 122),Z2335,Z2335⟩,Z3375⟩,⟨⟨Z660,Z5411,Z660,Z660⟩,⟨(R u96 Z1655 96),(R Z6644 u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),Z7478,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3641⟩,⟨⟨Z989,Z5731,Z989,Z989⟩,⟨(R u118 Z1960 118),(R Z7008 u99 99),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2801,Z7606,Z2801,Z2801⟩,Z3860⟩,⟨⟨(R u96 Z1242 96),(R Z6060 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2159,(R Z7138 u99 99),Z2159,Z2159⟩,⟨(R Z3101 u122 122),(R Z7792 u99 99),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z4806⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5058,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R Z1358 u89 89) u122 122),Z6174,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R u75 Z2219 75),Z7169,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R Z3153 u117 117)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5260,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1549 96),Z6448,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),(R Z7412 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3446⟩,⟨⟨Z720,Z5600,Z720,Z720⟩,⟨Z1760,Z6895,Z1760,Z1760⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7524,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3706⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5784,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2024 u99 99),Z7075,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u118 Z2879 118),(R (R Z7688 u89 89) u99 99),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3886⟩⟩,⟨⟨⟨Z261,Z5095,Z261,Z261⟩,⟨(R u75 Z1405 75),Z6300,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2260 48),Z7214,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3254⟩,⟨⟨(R u75 Z548 75),Z5304,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1601 96),(R Z6560 u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2406 48),(R (R Z7441 u89 89) u122 122),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3512⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5652,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u68 Z1860 68),Z6942,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2675 u115 115),Z7550,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3771⟩,⟨⟨(R u118 Z1141 118),Z5830,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2061 112),Z7094,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3006,(R Z7735 u99 99),Z3006,Z3006⟩,Z4456⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5138,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1450 96),(R Z6338 u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2312,(R (R Z7245 u89 89) u122 122),Z2312,Z2312⟩,Z3318⟩,⟨⟨(R u68 Z605 68),Z5381,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1643 96),(R Z6596 u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R Z7460 u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3613⟩,⟨⟨(R Z932 u81 81),Z5704,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1924,(R (R Z6983 u89 89) u99 99),Z1924,Z1924⟩,⟨(R u118 Z2780 118),Z7593,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3830⟩,⟨⟨(R u32 Z1212 32),Z5867,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2121,(R Z7124 u89 89),Z2121,Z2121⟩,⟨(R Z3047 u115 115),(R Z7774 u99 99),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4704⟩⟩,⟨⟨⟨Z353,Z5185,Z353,Z353⟩,⟨(R u85 Z1506 85),(R Z6408 u89 89),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2339,(R Z7275 u122 122),Z2339,Z2339⟩,Z3392⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5417,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6662 u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2480 112),(R Z7486 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3658⟩,⟨⟨Z1002,Z5742,Z1002,Z1002⟩,⟨Z1972,Z7040,Z1972,Z1972⟩,⟨(R Z2813 u51 51),Z7611,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3864⟩,⟨⟨Z1250,Z6102,Z1250,Z1250⟩,⟨Z2167,(R Z7143 u99 99),Z2167,Z2167⟩,⟨Z3108,(R Z7796 u99 99),Z3108,Z3108⟩,Z4865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4900,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6128 u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2184,(R Z7149 u122 122),Z2184,Z2184⟩,⟨(R Z3127 u57 57),(R Z7837 u122 122),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u68 Z380 68),Z5203,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1521 32),Z6421,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2344,Z7292,Z2344,Z2344⟩,Z3412⟩,⟨⟨Z678,Z5525,Z678,Z678⟩,⟨(R (R Z1734 u2 2) u33 33),Z6696,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2485 112),(R Z7492 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3668⟩,⟨⟨Z1019,Z5747,Z1019,Z1019⟩,⟨Z1993,Z7046,Z1993,Z1993⟩,⟨(R (R Z2834 u115 115) u117 117),Z7617,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3871⟩⟩,⟨⟨⟨(R u68 Z183 68),Z5064,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1369,(R Z6198 u99 99),Z1369,Z1369⟩,⟨(R u75 Z2234 75),(R Z7193 u99 99),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3164⟩,⟨⟨Z501,Z5265,Z501,Z501⟩,⟨(R u96 Z1560 96),(R Z6508 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2377 112),Z7417,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3460⟩,⟨⟨Z739,Z5625,Z739,Z739⟩,⟨(R u3 Z1772 3),Z6904,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2647,(R Z7532 u99 99),Z2647,Z2647⟩,Z3756⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5797,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z2029 u99 99),Z7081,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R (R Z2942 u89 89) u122 122),(R (R (R Z7702 u89 89) u99 99) u122 122),(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩,Z4172⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5116,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1419 32),(R Z6316 u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2279 112),Z7220,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3261⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5343,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1606 96),(R Z6572 u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),Z7446,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3534⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5684,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1874,(R Z6956 u122 122),Z1874,Z1874⟩,⟨(R u49 Z2693 49),(R Z7580 u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3801⟩,⟨⟨(R u85 Z1185 85),Z5836,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2073 112),Z7100,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3026,Z7741,Z3026,Z3026⟩,Z4536⟩⟩,⟨⟨⟨Z310,Z5144,Z310,Z310⟩,⟨(R u96 Z1458 96),Z6348,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2326,(R Z7257 u99 99),Z2326,Z2326⟩,Z3328⟩,⟨⟨Z634,Z5393,Z634,Z634⟩,⟨(R u96 Z1648 96),Z6614,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2468 48),Z7467,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3618⟩,⟨⟨(R u3 Z944 3),Z5713,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1937,Z6997,Z1937,Z1937⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7598 u99 99),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3848⟩,⟨⟨(R u32 Z1221 32),Z5879,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2136,Z7129,Z2136,Z2136⟩,⟨Z3054,(R Z7780 u99 99),Z3054,Z3054⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4926,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1317,Z6144,Z1317,Z1317⟩,⟨(R Z2188 u122 122),(R Z7155 u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3132⟩,⟨⟨Z403,Z5230,Z403,Z403⟩,⟨(R u32 Z1532 32),Z6428,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),Z7403,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3433⟩,⟨⟨Z697,Z5560,Z697,Z697⟩,⟨Z1749,Z6884,Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z7497,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3677⟩,⟨⟨(R u68 Z1025 68),Z5764,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z2006,Z7051,Z2006,Z2006⟩,⟨(R (R Z2839 u115 115) u117 117),Z7622,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5069,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1378,Z6212,Z1378,Z1378⟩,⟨(R u48 Z2247 48),Z7202,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3194⟩,⟨⟨(R Z506 u73 73),Z5274,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1576 32),(R Z6528 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),Z7422,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3489⟩,⟨⟨(R u75 Z761 75),Z5631,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1818,Z6910,Z1818,Z1818⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7538 u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3761⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5823,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u48 Z2041 48),(R Z7086 u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2965,(R Z7708 u89 89),Z2965,Z2965⟩,Z4296⟩⟩,⟨⟨⟨Z291,Z5120,Z291,Z291⟩,⟨(R u32 Z1430 32),Z6324,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),Z7225,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z588 u11 11),Z5363,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1629 32),(R Z6576 u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),Z7452,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3559⟩,⟨⟨Z894,Z5696,Z894,Z894⟩,⟨(R (R Z1896 u5 5) u33 33),Z6963,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 Z2773 118),(R (R Z7585 u89 89) u122 122),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3822⟩,⟨⟨(R u85 Z1189 85),Z5854,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2084,Z7105,Z2084,Z2084⟩,⟨Z3032,Z7753,Z3032,Z3032⟩,Z4632⟩⟩,⟨⟨⟨Z336,Z5158,Z336,Z336⟩,⟨Z1476,(R Z6368 u99 99),Z1476,Z1476⟩,⟨Z2332,(R (R Z7262 u99 99) u122 122),Z2332,Z2332⟩,Z3337⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5400,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1652 96),Z6628,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),Z7473,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3635⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5727,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u118 Z1953 118),(R Z7005 u99 99),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2795,(R Z7603 u99 99),Z2795,Z2795⟩,Z3855⟩,⟨⟨(R u96 Z1236 96),Z6042,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2150,Z7135,Z2150,Z2150⟩,⟨Z3087,(R Z7785 u99 99),Z3087,Z3087⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5022,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1355 u89 89) u122 122),(R Z6160 u122 122),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R Z2212 u11 11),(R Z7160 u122 122),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3147⟩,⟨⟨Z478,Z5253,Z478,Z478⟩,⟨(R u96 Z1546 96),Z6441,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2359 48),(R Z7408 u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3439⟩,⟨⟨Z714,Z5573,Z714,Z714⟩,⟨Z1754,Z6891,Z1754,Z1754⟩,⟨(R u113 Z2551 113),(R (R Z7513 u89 89) u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3701⟩,⟨⟨Z1037,Z5771,Z1037,Z1037⟩,⟨Z2018,(R Z7071 u89 89),Z2018,Z2018⟩,⟨(R u118 Z2867 118),(R Z7630 u122 122),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z5077,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u75 Z1396 75),Z6297,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2254 48),Z7208,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3234⟩,⟨⟨(R Z510 u73 73),Z5291,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1582 32),Z6544,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),(R Z7437 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3500⟩,⟨⟨(R u75 Z768 75),Z5640,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R Z1843 u4 4),(R Z6935 u89 89),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2672,Z7544,Z2672,Z2672⟩,Z3765⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5827,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u48 Z2048 48),Z7091,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7729 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4440⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5127,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1444 96),Z6334,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2307,(R Z7240 u89 89),Z2307,Z2307⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u75 Z594 75),Z5370,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1636 32),(R (R Z6590 u99 99) u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),(R Z7457 u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3578⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5701,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6968 u122 122),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u118 Z2777 118),Z7589,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3827⟩,⟨⟨Z1194,Z5859,Z1194,Z1194⟩,⟨Z2110,(R Z7120 u89 89),Z2110,Z2110⟩,⟨Z3041,(R Z7770 u99 99),Z3041,Z3041⟩,Z4676⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5180,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u85 Z1500 85),(R Z6392 u122 122),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2336,Z7270,Z2336,Z2336⟩,Z3376⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5413,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1656 96),Z6648,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R Z7483 u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3644⟩,⟨⟨Z990,Z5733,Z990,Z990⟩,⟨(R u118 Z1962 118),Z7020,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2802,Z7608,Z2802,Z2802⟩,Z3861⟩,⟨⟨(R u96 Z1244 96),(R Z6066 u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2162,(R Z7139 u99 99),Z2162,Z2162⟩,⟨Z3103,(R Z7793 u99 99),Z3103,Z3103⟩,Z4835⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z5059,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R Z1359 u122 122),Z6182,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u75 Z2225 75),(R Z7171 u122 122),(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R Z3155 u117 117)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5261,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1556 96),(R Z6496 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),Z7413,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3447⟩,⟨⟨Z721,Z5601,Z721,Z721⟩,⟨Z1761,Z6897,Z1761,Z1761⟩,⟨(R u113 Z2558 113),(R Z7528 u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3708⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5785,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2025 u99 99),Z7076,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2891,(R (R Z7697 u89 89) u99 99),Z2891,Z2891⟩,Z4096⟩⟩,⟨⟨⟨Z262,Z5097,Z262,Z262⟩,⟨(R u75 Z1406 75),(R Z6306 u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2261 48),(R Z7216 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3255⟩,⟨⟨(R u75 Z557 75),Z5305,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1602 96),Z6564,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),(R Z7442 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3515⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5658,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u68 Z1863 68),Z6946,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2676 u115 115),Z7551,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3773⟩,⟨⟨Z1148,Z5831,Z1148,Z1148⟩,⟨(R u112 Z2064 112),(R Z7096 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,(R Z7737 u99 99),Z3009,Z3009⟩,Z4460⟩⟩,⟨⟨⟨Z300,Z5139,Z300,Z300⟩,⟨(R u96 Z1451 96),(R Z6340 u122 122),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2313,(R Z7247 u89 89),Z2313,Z2313⟩,Z3320⟩,⟨⟨Z618,Z5387,Z618,Z618⟩,⟨(R u96 Z1644 96),(R Z6598 u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),Z7461,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3614⟩,⟨⟨(R Z933 u81 81),Z5705,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1925,(R Z6984 u89 89),Z1925,Z1925⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7594 u122 122),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3831⟩,⟨⟨(R u32 Z1215 32),Z5869,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2131 u73 73),(R (R Z7125 u89 89) u122 122),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z3049 u115 115),(R Z7775 u99 99),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4708⟩⟩,⟨⟨⟨Z357,Z5186,Z357,Z357⟩,⟨(R u85 Z1507 85),(R Z6416 u99 99),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2340,Z7277,Z2340,Z2340⟩,Z3394⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5459,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6664 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2481 112),(R Z7487 u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3661⟩,⟨⟨Z1004,Z5743,Z1004,Z1004⟩,⟨Z1977,(R Z7042 u89 89),Z1977,Z1977⟩,⟨Z2821,Z7612,Z2821,Z2821⟩,Z3866⟩,⟨⟨Z1255,Z6110,Z1255,Z1255⟩,⟨Z2171,(R Z7144 u99 99),Z2171,Z2171⟩,⟨Z3109,Z7801,Z3109,Z3109⟩,Z4869⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25706 ok25706)
