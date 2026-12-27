import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s36924 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3359067) (lf 9224119719063502241818) (lf 2113542)) (node (lf 10920724719606218129416) (lf 9298077833243826683932) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1753294) (lf 88519813447688) (lf 1753294) (lf 1753294)) (node (lf 1639371844329504812) (lf 6125012661583527231496) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 86321394720901) (lf 7822104113566684741648) (lf 765703203366191142) (lf 86321394720901)) (node (lf 61026049777679) (lf 8043735266125826129950) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 1125988427059118094) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672183) (lf 6272568601973985820684) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47830836387863) (lf 7600977371862391160848) (lf 9002956971651933814852) (lf 47830836387863)) (node (lf 12819292327) (lf 7822338317239982850094) (lf 12819292327) (lf 12819292327)) (node (lf 14564384981) (lf 141298250924068) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099733975230) (lf 675618016679084046) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 846764701413228684) (lf 9372026936926361485336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16980091061) (lf 9372081006510169096264) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 17247879242) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 6272631657866327261206) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3285391) (lf 84669778198554) (lf 1122313)) (node (lf 32438747504683) (lf 6862945487022662680606) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502109321) (lf 725164211797442572) (lf 119310502109321) (lf 119310502109321)) (node (lf 13577380161132323012656) (lf 747672309900558344) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 25840603766799) (lf 8855139796094808195088) (lf 1107976775717699622) (lf 25840603766799)) (node (lf 3288719401) (lf 9371765736944066543656) (lf 3288719401) (lf 3288719401)) (node (lf 5973385299) (lf 141297311383574) (lf 5973385299) (lf 5973385299)) (node (lf 9445854497302812229816) (lf 738667311950757900) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117658348617879) (lf 6346382606463792283672) (lf 1108000964973576266) (lf 117658348617879)) (node (lf 8120639529) (lf 9372062977818008420398) (lf 8120639529) (lf 8120639529)) (node (lf 52232909905947) (lf 91270270517286) (lf 52232909905947) (lf 52232909905947)) (node (lf 3252619) (lf 9224110705267177717774) (lf 3252619) (lf 3252619))) (node (node (lf 122606218076311) (lf 9150296715071022415900) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819292335) (lf 9372026965513663807564) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 1157559258746617938) (lf 1827037) (lf 1827037)) (node (lf 3162411) (lf 7231889371298733047830) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92919001325701) (lf 3408249) (lf 9076545771971115532324) (lf 92919001325701)) (node (lf 1053937981860438154) (lf 6862999530218191224862) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344237589254090412032012) (lf 88520082178060) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727597867061) (lf 7748515291257270468616) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113810124955787) (lf 6420241635954756255760) (lf 882798990419591210) (lf 113810124955787)) (node (lf 11879653521) (lf 9371765739143089799212) (lf 11879653521) (lf 11879653521)) (node (lf 134705007206597) (lf 1157518573057687578) (lf 134705007206597) (lf 134705007206597)) (node (lf 138005018534075) (lf 765688909715030028) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 972878685320454280) (lf 8043555118842196099096) (lf 1126015363751723090) (lf 972878685320454280)) (node (lf 12685107371) (lf 9372080995515052818484) (lf 12685107371) (lf 12685107371)) (node (lf 1126021967399051474) (lf 141298653282346) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3178765) (lf 882783597256802318) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 6862972507520915324956) (lf 1351717) (lf 1351717)) (node (lf 1548465) (lf 9372026971011221946454) (lf 1548465) (lf 1548465)) (node (lf 1990885) (lf 1157562559563251828) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 1098960780235718678) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11476787339) (lf 3506557) (lf 1125990074983989284) (lf 11476787339)) (node (lf 97318390292645) (lf 9297996769550045495326) (lf 97318390292645) (lf 97318390292645)) (node (lf 122059751022734) (lf 765700456868823054) (lf 122059751022734) (lf 122059751022734)) (node (lf 9298276040563618513076) (lf 1098953083654602760) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 79724190736521) (lf 7822230214356251344912) (lf 93465871220778) (lf 79724190736521)) (node (lf 12416622757) (lf 9371900847131911159852) (lf 12416622757) (lf 12416622757)) (node (lf 16577650899) (lf 1157560354500165658) (lf 16577650899) (lf 16577650899)) (node (lf 139105067245789) (lf 945832894810177548) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120409073901723) (lf 7896107267041817853976) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124085) (lf 8043699252721969889338) (lf 4094124085) (lf 4094124085)) (node (lf 14832853205) (lf 141300398112836) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 9224317870850037137422) (lf 3162391) (lf 3162391))) (node (node (lf 1026919682631049348) (lf 7379535384781250838556) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 178126521466949) (lf 141303753916449) (lf 178126521466949) (lf 178126521466949)) (node (lf 16174882985) (lf 639585918843469832) (lf 16174882985) (lf 16174882985)) (node (lf 3195211) (lf 6272631660065350516762) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 11074084997) (lf 3375457) (lf 9076563780872066908186) (lf 11074084997)) (node (lf 11342766245) (lf 9150539909450900865052) (lf 11342766245) (lf 11342766245)) (node (lf 1477229061658451976) (lf 74774172934152) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 7584210991) (lf 693629116787933192) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293049477) (lf 6198808649475800924176) (lf 9224137740059081523238) (lf 95118293049477)) (node (lf 97318524477583) (lf 9298140884738121613342) (lf 97318524477583) (lf 97318524477583)) (node (lf 1522266157846528083) (lf 738678859641421846) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144050661371822262) (lf 675616917167456268) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 30238650327047) (lf 9371864802941729341456) (lf 1098986069003436100) (lf 30238650327047)) (node (lf 16577388711) (lf 9371864819434403758126) (lf 16577388711) (lf 16577388711)) (node (lf 14564368585) (lf 1157560355171254308) (lf 14564368585) (lf 14564368585)) (node (lf 1056895) (lf 6125012664882062114830) (lf 1056895) (lf 1056895))) (node (node (lf 1302559) (lf 6346391615862070296604) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 8043735291414593568844) (lf 4228341807) (lf 4228341807)) (node (lf 14967070879) (lf 141303753916490) (lf 14967070879) (lf 14967070879)) (node (lf 3473695) (lf 738672809643114518) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134925950983) (lf 3408241) (lf 1098962979259269146) (lf 40134925950983)) (node (lf 163831125229611) (lf 6862963501421172195358) (lf 163831125229611) (lf 163831125229611)) (node (lf 181424653697099) (lf 747686058225090572) (lf 181424653697099) (lf 181424653697099)) (node (lf 16577896691) (lf 9002758780282980319240) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863536647) (lf 6346391609265000529936) (lf 9002956955159259398182) (lf 43433863536647)) (node (lf 3288702993) (lf 8855355982071061905448) (lf 3288702993) (lf 3288702993)) (node (lf 7852433491) (lf 1157559254720086038) (lf 7852433491) (lf 7852433491)) (node (lf 68727731871803) (lf 6272640659568023879692) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1253401) (lf 7526974227183351070744) (lf 134148204118090) (lf 1253401)) (node (lf 12416639129) (lf 7822320306140008218676) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 91268123050022) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326211) (lf 7748380186566983991310) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627843104918) (lf 6862945485923151052828) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 8855392031758801862734) (lf 17114325167) (lf 17114325167)) (node (lf 1826977) (lf 1157562557281550418) (lf 1826977) (lf 1826977)) (node (lf 3326251) (lf 765694407407386646) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 765702103988781092) (lf 110511187435657)) (node (lf 26941055131685) (lf 7379517371482252951582) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968211596) (lf 1107974028415385612) (lf 114362968211596) (lf 114362968211596)) (node (lf 1675405039931916340) (lf 9224254817156718952456) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 927828394321764490) (lf 7600833256674315042832) (lf 9002893906963499352106) (lf 927828394321764490)) (node (lf 16308953269) (lf 7527172396562072010796) (lf 16308953269) (lf 16308953269)) (node (lf 1098997070630109380) (lf 141297579540506) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9372081034555501002938) (lf 9224137725765430362124) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 50031738724379) (lf 7600842268271616311320) (lf 134148204118124) (lf 50031738724379)) (node (lf 138001394393243) (lf 8855355989767643299894) (lf 138001394393243) (lf 138001394393243)) (node (lf 1126020867820241050) (lf 93469293772842) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3211535) (lf 9002893891570336563214) (lf 3211535) (lf 3211535))) (node (node (lf 160532187643941) (lf 8043564128240474112028) (lf 160532187643941) (lf 160532187643941)) (node (lf 1515681) (lf 9372026973210245202010) (lf 1515681) (lf 1515681)) (node (lf 1876165) (lf 7231754255613330292744) (lf 1876165) (lf 1876165)) (node (lf 3547567) (lf 9002956946363166375958) (lf 3547567) (lf 3547567)))) (node (node (node (lf 24740957921293) (lf 3506559) (lf 9224317882944665042980) (lf 24740957921293)) (node (lf 103915460059277) (lf 8043681222930297585694) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465169) (lf 88520216100878) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040562678857908) (lf 1107960283043577864) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7674638256168252833928) (lf 7527109330774125920272) (lf 1107978974741250090) (lf 7674638256168252833928)) (node (lf 16443154597) (lf 9150666019036560490540) (lf 16443154597) (lf 16443154597)) (node (lf 16577650839) (lf 765702099425329185) (lf 16577650839) (lf 16577650839)) (node (lf 1153060609606779068) (lf 76973196804108) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 981886983952629915) (lf 8855355973274968883224) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074925) (lf 8043708259921224646714) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 141300398391364) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 1098956382189502478) (lf 3408153) (lf 3408153))) (node (node (lf 2751782919) (lf 8043618171436002656284) (lf 2751782919) (lf 2751782919)) (node (lf 125908377247941) (lf 1157502079175065608) (lf 125908377247941) (lf 125908377247941)) (node (lf 131956697792680) (lf 9002650693891923230728) (lf 131956697792680) (lf 131956697792680)) (node (lf 3342667) (lf 738675008532152346) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 13221798021) (lf 3490145) (lf 9002893898167406329882) (lf 13221798021)) (node (lf 97318121808009) (lf 8855419025868775440412) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646789) (lf 1107974028146950152) (lf 1646789) (lf 1646789)) (node (lf 8523735119) (lf 6125057697579801018376) (lf 8523735119) (lf 8523735119))) (node (node (lf 6346382602072256233604) (lf 6715317483540607893520) (lf 882796793812254758) (lf 6346382602072256233604)) (node (lf 105015105872015) (lf 9372026940224896368670) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953392339) (lf 1157518572789252118) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 6272586616372495335436) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044749778950) (lf 8043735258429244735504) (lf 1107993268392411204) (lf 10256777031044749778950)) (node (lf 135801968320663) (lf 9298086850338686091310) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564270233) (lf 765703206922960934) (lf 14564270233) (lf 14564270233)) (node (lf 2105599) (lf 9076491716680959082510) (lf 2105599) (lf 2105599))) (node (node (lf 34636696870927) (lf 6862900449926877265948) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309023) (lf 8855401037858544992332) (lf 4228309023) (lf 4228309023)) (node (lf 17114587343) (lf 115459526328402) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 7231871356900223533078) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926082057) (lf 3506545) (lf 9224480007033692536858) (lf 40134926082057)) (node (lf 102815948431499) (lf 9297933719155262193694) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388921925) (lf 882794047046451212) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846348531) (lf 765686708410073096) (lf 16846348531) (lf 16846348531))) (node (node (lf 81605370723245044590043142) (lf 7600770206279531741200) (lf 1098969576329019430) (lf 81605370723245044590043142)) (node (lf 7583703057) (lf 7527055302971760164908) (lf 7583703057) (lf 7583703057)) (node (lf 6241820741) (lf 1157562553255018518) (lf 6241820741) (lf 6241820741)) (node (lf 140204713140467) (lf 747674511205515276) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 31337759301641) (lf 6862900447727854010392) (lf 1126034055449444426) (lf 31337759301641)) (node (lf 12416524441) (lf 8855392017465150701620) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357895706) (lf 1157560355305472038) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3482023) (lf 9076545759876487626766) (lf 3482023) (lf 3482023))) (node (node (lf 270367) (lf 6862963500321660567580) (lf 270367) (lf 270367)) (node (lf 499761) (lf 9372081009808703979598) (lf 499761) (lf 499761)) (node (lf 1810593) (lf 137449758998636) (lf 1810593) (lf 1810593)) (node (lf 3506477) (lf 882787997585014806) (lf 3506477) (lf 3506477)))) (node (node (node (lf 900803498022609028) (lf 3244411) (lf 882795694300626980) (lf 900803498022609028)) (node (lf 59926403964965) (lf 7379535385880762466334) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 725162012908371982) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 1107960283043282952) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1187857) (lf 9371720687753653223440) (lf 93465736724522) (lf 1187857)) (node (lf 133053390700724) (lf 8855355984270085161004) (lf 133053390700724) (lf 133053390700724)) (node (lf 48934106587159) (lf 141297579819034) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072701) (lf 882782500161093644) (lf 2072701) (lf 2072701))) (node (node (lf 1270064576834273307) (lf 9150395792063801491480) (lf 1108019656671527022) (lf 1270064576834273307)) (node (lf 138001528610987) (lf 9371900852629469298742) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241869901) (lf 141298653577258) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 78072573935630) (lf 3457297) (lf 3457297))) (node (node (lf 125905692598437) (lf 7527082315773431414812) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105505) (lf 9372081028500401651824) (lf 2105505) (lf 2105505)) (node (lf 15369543845) (lf 9002641686692668473352) (lf 15369543845) (lf 15369543845)) (node (lf 3260741) (lf 1107967979624955926) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1206988891270283277) (lf 6198790635077291409424) (lf 1125990074984267812) (lf 1206988891270283277)) (node (lf 846773498580123812) (lf 8043699237328807100446) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7583965257) (lf 88520216379406) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511223) (lf 7231763265011608305676) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5704687645) (lf 9297996761853464100880) (lf 9224480015829785559082) (lf 5704687645)) (node (lf 65424633159703) (lf 9372080991117006307372) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 1157532867380150308) (lf 8120901719) (lf 8120901719)) (node (lf 69827243663455) (lf 1125976880844750860) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1946378253) (lf 8043708241229526974488) (lf 1946378253) (lf 1946378253)) (node (lf 8389107757) (lf 8855419042361449857082) (lf 8389107757) (lf 8389107757)) (node (lf 6376087639) (lf 1107993271278157892) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 9224480000436622770190) (lf 3244315) (lf 3244315))) (node (node (lf 100067236446375) (lf 9371783744745506291740) (lf 100067236446375) (lf 100067236446375)) (node (lf 954875284611965060) (lf 675614719553486856) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16846250155) (lf 6124994647185017716744) (lf 16846250155) (lf 16846250155)) (node (lf 3359055) (lf 6272640667264605274138) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 2617319431) (lf 3195245) (lf 1107970178647932954) (lf 2617319431)) (node (lf 11342749833) (lf 9372026939125384740892) (lf 11342749833) (lf 11342749833)) (node (lf 14564270217) (lf 725157614727577612) (lf 14564270217) (lf 14564270217)) (node (lf 13503584177088541343790) (lf 9076536749378697986056) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 7527046286980775231620) (lf 7600761199080276983824) (lf 945847186716442662) (lf 7527046286980775231620)) (node (lf 855780697969082510) (lf 8043555127638289121320) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 133055538430163) (lf 141297311105046) (lf 133055538430163) (lf 133055538430163)) (node (lf 16712130805) (lf 6272631652368769122316) (lf 16712130805) (lf 16712130805))) (node (node (lf 118208171548823) (lf 9372026932528314974224) (lf 9224480030123436720196) (lf 118208171548823)) (node (lf 3825639465) (lf 9150666020136072118318) (lf 3825639465) (lf 3825639465)) (node (lf 67626206978123) (lf 91270270238758) (lf 67626206978123) (lf 67626206978123)) (node (lf 3162371) (lf 738668409180684302) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614550798358) (lf 7822131141761518780444) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325111) (lf 9298140910026889052236) (lf 12819325111) (lf 12819325111)) (node (lf 761945) (lf 115459526344786) (lf 761945) (lf 761945)) (node (lf 3162407) (lf 747680008897871894) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152083657170950) (lf 3342709) (lf 7748380198661611896868) (lf 9740205152083657170950)) (node (lf 129205167055019) (lf 8043564129339985739806) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 945844441829752844) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056435) (lf 9002776794681489833992) (lf 2056435) (lf 2056435))) (node (node (lf 96217938927759) (lf 6346436645261274316816) (lf 1125991174495911974) (lf 96217938927759)) (node (lf 16174686383) (lf 9371729710346070769708) (lf 16174686383) (lf 16174686383)) (node (lf 121510330785989) (lf 747686059164614682) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067032763) (lf 9224119711366920847372) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107210760) (lf 7379454317788934766616) (lf 1108000964973789266) (lf 84628054252200188107210760)) (node (lf 67624193450027) (lf 8043744285419708792884) (lf 67624193450027) (lf 67624193450027)) (node (lf 138003676356819) (lf 882798996258062378) (lf 138003676356819) (lf 138003676356819)) (node (lf 3178761) (lf 7748398200965493506062) (lf 3178761) (lf 3178761))) (node (node (lf 1319071) (lf 7822194192156302082076) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 9372026969911710318676) (lf 1564849) (lf 1564849)) (node (lf 2105553) (lf 141303753916526) (lf 2105553) (lf 2105553)) (node (lf 3359035) (lf 9224254824853300346902) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597722763) (lf 3375485) (lf 945846087204814884) (lf 9597722763)) (node (lf 33538124849165) (lf 7896044219945569435678) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028197556239) (lf 738678859104550926) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664461493) (lf 9002956938666584981512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 82208726765350394861289480) (lf 8043564121643404345360) (lf 945849387484594218) (lf 82208726765350394861289480)) (node (lf 1482805) (lf 8855364991469339918380) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 141297579835418) (lf 14564384979) (lf 14564384979)) (node (lf 114852675792889672658419804) (lf 76973196525580) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 102814874558603) (lf 9371765728147973521432) (lf 102814874558603) (lf 102814874558603)) (node (lf 16845856923) (lf 9372026953419035902006) (lf 16845856923) (lf 16845856923)) (node (lf 6241820701) (lf 1157560355573907498) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 945833994321805326) (lf 3227925) (lf 3227925))) (node (node (lf 125905692565637) (lf 6863008536317934354460) (lf 125905692565637) (lf 125905692565637)) (node (lf 1459212463857270853) (lf 88521021857818) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16711983305) (lf 6051171642093026263048) (lf 16711983305) (lf 16711983305)) (node (lf 3457353) (lf 1125982378402889750) (lf 3457353) (lf 3457353)))) (node (node (node (lf 95117487743115) (lf 6862873421732043227152) (lf 9224471005331995918372) (lf 95117487743115)) (node (lf 25841409253391) (lf 8043708244528061857822) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448521) (lf 78073983516686) (lf 14027448521) (lf 14027448521)) (node (lf 69826975031351) (lf 639588120282644492) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 151738242203676) (lf 7896107262643771342864) (lf 1107993268392116292) (lf 151738242203676)) (node (lf 12416639127) (lf 9371765740242601426990) (lf 12416639127) (lf 12416639127)) (node (lf 5973385241) (lf 1157540563961659428) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186097745982) (lf 6124994650483552600078) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 85837127663781805736280076) (lf 8043744270026546003992) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 9372026955618059157562) (lf 12685107357) (lf 12685107357)) (node (lf 6376054863) (lf 115459526115402) (lf 6376054863) (lf 6376054863)) (node (lf 3375389) (lf 693636813235109910) (lf 3375389) (lf 3375389))) (node (node (lf 1384489) (lf 7822338307344378200092) (lf 1384489) (lf 1384489)) (node (lf 14430101705) (lf 765686706262515720) (lf 14430101705) (lf 14430101705)) (node (lf 62129722466349) (lf 675614718144200712) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277139) (lf 747682207786909722) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 1138821) (lf 3391835) (lf 7748398207562563272730) (lf 1138821)) (node (lf 97318121824421) (lf 9371864809538799108124) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 945844441561317384) (lf 1646665) (lf 1646665)) (node (lf 1639378441399271468) (lf 6272586614173472079880) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 95117487743109) (lf 8043465042451602014224) (lf 765703203500408870) (lf 95117487743109)) (node (lf 91277957943850287122137102) (lf 8043744273325080887326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399313) (lf 1157562552718147598) (lf 14027399313) (lf 14027399313)) (node (lf 136905775308983) (lf 7231799293808627335180) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30238247673863) (lf 7822338300747308433424) (lf 9076743947946906239044) (lf 30238247673863)) (node (lf 12819292311) (lf 8043699246124900122670) (lf 12819292311) (lf 12819292311)) (node (lf 14564384969) (lf 1157559255659610148) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118423230) (lf 675618016813301774) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 990895282853224602) (lf 9298275989428408090648) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12684992669) (lf 8855365009061525962828) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 134151224066122) (lf 14967070935) (lf 14967070935)) (node (lf 3359007) (lf 7231862349700968775702) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271623) (lf 3309935) (lf 1098962979259252762) (lf 13745036271623)) (node (lf 1342104577880981547) (lf 7379454321087469649950) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 13490495625) (lf 1157509776025010188) (lf 13490495625) (lf 13490495625)) (node (lf 13577380161132188794928) (lf 7748380183268449107976) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 43432789811215) (lf 9297861653864642740240) (lf 1125991174495617062) (lf 43432789811215)) (node (lf 3288719377) (lf 7379535391378320605224) (lf 3288719377) (lf 3288719377)) (node (lf 51132995625029) (lf 88520753266710) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 738667312084975628) (lf 2056315) (lf 2056315))) (node (node (lf 117659959230615) (lf 6641530511643681980440) (lf 7382859850) (lf 117659959230615)) (node (lf 8120639513) (lf 9372080992216517935150) (lf 8120639513) (lf 8120639513)) (node (lf 52232909840411) (lf 141298385125414) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 6272640660667535507470) (lf 3260675) (lf 3260675))) (node (node (lf 105014032031887) (lf 9297870667660967264284) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292319) (lf 9298276018015710412876) (lf 12819292319) (lf 12819292319)) (node (lf 1827033) (lf 1108000967859552338) (lf 1827033) (lf 1827033)) (node (lf 3244331) (lf 765694404991467542) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110511187370117) (lf 3424633) (lf 9224119724561060380708) (lf 110511187370117)) (node (lf 1053944578930204810) (lf 7379508364282998194206) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 100344827939109294114897932) (lf 141296640311308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528305913909) (lf 882780301003620360) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113811198697611) (lf 6862963493724590800912) (lf 7748515309948968140842) (lf 113811198697611)) (node (lf 16174686377) (lf 7527109346167288709164) (lf 16174686377) (lf 16174686377)) (node (lf 9003002018649834406084) (lf 882794047985975322) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 138004481663163) (lf 765688909849247756) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1269787) (lf 9297933715856727310360) (lf 9076897078030818508882) (lf 1269787)) (node (lf 12685107355) (lf 8043618185729653817398) (lf 12685107355) (lf 12685107355)) (node (lf 999920078253867162) (lf 945849385739436065) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244301) (lf 7748515294555805351950) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 7379481341585722294300) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548449) (lf 9298276023513268551766) (lf 1548449) (lf 1548449)) (node (lf 1990891) (lf 1126035157578367094) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 1107967979624677398) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11476885643) (lf 3539325) (lf 945846088949710884) (lf 11476885643)) (node (lf 97318390292621) (lf 9371783745845017919518) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465229) (lf 1157518572252381198) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618382004) (lf 1107960283043561480) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 114908697043081) (lf 7379517363785671557136) (lf 1098971775352274986) (lf 114908697043081)) (node (lf 16443187381) (lf 8855419034664868462636) (lf 16443187381) (lf 16443187381)) (node (lf 14430134423) (lf 1125988427864424474) (lf 14430134423) (lf 14430134423)) (node (lf 139105067245757) (lf 945832894944395276) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 120409073868939) (lf 8043681219631762702360) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124077) (lf 8855355991966666555450) (lf 4094124077) (lf 4094124077)) (node (lf 14832853197) (lf 945863684692525124) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 78072708431886) (lf 3211543) (lf 3211543))) (node (node (lf 1368103) (lf 7527109337371195686940) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 141304022384673) (lf 117111747322053) (lf 117111747322053)) (node (lf 16711753897) (lf 7748272096877392019464) (lf 16711753897) (lf 16711753897)) (node (lf 3244363) (lf 7231862351899992031258) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 13221568645) (lf 3408225) (lf 882790194326568986) (lf 13221568645)) (node (lf 11879653543) (lf 9298113862040845713436) (lf 11879653543) (lf 11879653543)) (node (lf 12101460473106039078920) (lf 74775448633352) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826572574799) (lf 9002704737087451774984) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112710479093893) (lf 6346382602065745772560) (lf 882796791396335654) (lf 112710479093893)) (node (lf 105015105904807) (lf 9371927861033094037534) (lf 105015105904807) (lf 105015105904807)) (node (lf 185823237144659) (lf 747686058896179222) (lf 185823237144659) (lf 185823237144659)) (node (lf 1117028513516011702) (lf 675616917301673996) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 47830836371463) (lf 7822347307946563190800) (lf 1107993268392394820) (lf 47830836371463)) (node (lf 16577388695) (lf 8043708253324154880046) (lf 16577388695) (lf 16577388695)) (node (lf 16711885013) (lf 1125990077601628196) (lf 16711885013) (lf 16711885013)) (node (lf 1056893) (lf 7231817309306648477710) (lf 1056893) (lf 1056893))) (node (node (lf 17044242358287) (lf 6420178592157042720796) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 8855392030659290234956) (lf 4228341791) (lf 4228341791)) (node (lf 14967038159) (lf 137449758998602) (lf 14967038159) (lf 14967038159)) (node (lf 3490079) (lf 9076536757075279380502) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 1107970178648227866) (lf 22541666230281)) (node (lf 102816082665643) (lf 7527046288075924013086) (lf 102816082665643) (lf 102816082665643)) (node (lf 181425459003467) (lf 1157516373094875148) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846332147) (lf 9076545756577952743432) (lf 16846332147) (lf 16846332147))) (node (node (lf 43433863667727) (lf 6862900443329807499280) (lf 9076743931454231822374) (lf 43433863667727)) (node (lf 7583703085) (lf 9371864816135868874792) (lf 7583703085) (lf 7583703085)) (node (lf 64327403610181) (lf 1107974029086474262) (lf 64327403610181) (lf 64327403610181)) (node (lf 69827243499579) (lf 7231871351402665394188) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1677910025) (lf 8043483061248158040088) (lf 135247849963594) (lf 1677910025)) (node (lf 16711622839) (lf 7822338320538517733428) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 141298385141798) (lf 67626072694811) (lf 67626072694811)) (node (lf 3350935) (lf 747675610717143054) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104910) (lf 7379454319987958022172) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516153) (lf 9150666037728258162766) (lf 516153) (lf 516153)) (node (lf 1810649) (lf 17247879276) (lf 1810649) (lf 1810649)) (node (lf 3375405) (lf 9076563778673043652630) (lf 3375405) (lf 3375405)))) (node (node (node (lf 110512261177481) (lf 3539321) (lf 9076563786369625047076) (lf 110512261177481)) (node (lf 26941055131661) (lf 7527091324072197799966) (lf 26941055131661) (lf 26941055131661)) (node (lf 120960239378572) (lf 1157560353560641548) (lf 120960239378572) (lf 120960239378572)) (node (lf 1675407238955171892) (lf 945830694042025992) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 927837190414786698) (lf 7822194185559232315408) (lf 9076680883258471776298) (lf 927837190414786698)) (node (lf 16308986037) (lf 7600977387255553949740) (lf 16308986037) (lf 16308986037)) (node (lf 1098999269653364932) (lf 945844442769276954) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372081034554964132026) (lf 882782497745174540) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50031738740763) (lf 7379508360984463310872) (lf 135247849963628) (lf 50031738740763)) (node (lf 12819325099) (lf 9298077847537477845046) (lf 12819325099) (lf 12819325099)) (node (lf 1126021967331868826) (lf 141298653560874) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244303) (lf 9076680867865308987406) (lf 3244303) (lf 3244303))) (node (node (lf 160532187676709) (lf 9371729701549977747484) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105529) (lf 9372081016405773746266) (lf 2105529) (lf 2105529)) (node (lf 1876133) (lf 630578719588712456) (lf 1876133) (lf 1876133)) (node (lf 3178821) (lf 9076743922658138800150) (lf 3178821) (lf 3178821)))) (node (node (node (lf 42333143965709) (lf 3539327) (lf 90167336337444) (lf 42333143965709)) (node (lf 97318390243469) (lf 9298059819944828796958) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448841) (lf 945833992576573454) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 1125974681821495304) (lf 2023543) (lf 2023543))) (node (node (lf 3557007385) (lf 7600896307069098344464) (lf 1125993373519167530) (lf 3557007385)) (node (lf 134702591025317) (lf 9298239971626505338924) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 765702107411333156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609204125884) (lf 1098955282677858316) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 981886983818403978) (lf 9150503878454858579992) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4094074909) (lf 8043735281518988918842) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 107762944950340) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 1107963581578461198) (lf 3424537) (lf 3424537))) (node (node (lf 3154436103) (lf 8855274910680699322396) (lf 3154436103) (lf 3154436103)) (node (lf 117111747289221) (lf 725157614459142152) (lf 117111747289221) (lf 117111747289221)) (node (lf 136354744303784) (lf 9076437670186895654920) (lf 136354744303784) (lf 136354744303784)) (node (lf 3391821) (lf 738675008666370074) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 882795696314450053) (lf 3514795) (lf 9076680874462378754074) (lf 882795696314450053)) (node (lf 11879653541) (lf 9150566931048665137180) (lf 11879653541) (lf 11879653541)) (node (lf 13490495625) (lf 1157560353292206088) (lf 13490495625) (lf 13490495625)) (node (lf 8523735087) (lf 7231862342004387381256) (lf 8523735087) (lf 8523735087))) (node (node (lf 7526974222789667537028) (lf 6862891436130552741904) (lf 9002893904764476096550) (lf 7526974222789667537028)) (node (lf 7010555477762724118670) (lf 9298275992726942973982) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 133605361361107) (lf 882794047717539862) (lf 133605361361107) (lf 133605361361107)) (node (lf 113643749955258445950812216) (lf 693631315811188748) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10256777044238889312262) (lf 9298140877041540218896) (lf 1126007667170328644) (lf 10256777044238889312262)) (node (lf 9076653869361651826838) (lf 9371873826633658515502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711884953) (lf 1157518573862993958) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 9224065669270903930894) (lf 2105597) (lf 2105597))) (node (node (lf 52228882915343) (lf 7379409283991684235292) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 9150548943038434689100) (lf 4228243487) (lf 4228243487)) (node (lf 14966972575) (lf 115457378844754) (lf 14966972575) (lf 14966972575)) (node (lf 3260709) (lf 747680006481952790) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740061028098951421958) (lf 3539313) (lf 6272640672762163413028) (lf 9740061028098951421958)) (node (lf 129205167038635) (lf 9371720695450234617886) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162635) (lf 1157532865769537548) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577880275) (lf 7748398197666958622728) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961593105864873598982) (lf 8043492064049366286352) (lf 1107976775717978150) (lf 9961593105864873598982)) (node (lf 11879702701) (lf 7600842279266732589100) (lf 11879702701) (lf 11879702701)) (node (lf 7852433477) (lf 738678859909857306) (lf 7852433477) (lf 7852433477)) (node (lf 140204713140459) (lf 747674511339733004) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 48929945346057) (lf 7379409281792660979736) (lf 1126035154961088586) (lf 48929945346057)) (node (lf 16711622825) (lf 9150539922645040398388) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139091) (lf 1125991177113255974) (lf 138003542139091) (lf 138003542139091)) (node (lf 3514795) (lf 9224119712466432475150) (lf 3514795) (lf 3514795))) (node (node (lf 270365) (lf 7379472334386467536924) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 8855419056655101018196) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777873) (lf 141304022384748) (lf 1777873) (lf 1777873)) (node (lf 3359023) (lf 882787997719232534) (lf 3359023) (lf 3359023)))) (node (node (node (lf 900812294115631236) (lf 3277179) (lf 9002893903664964468772) (lf 900812294115631236)) (node (lf 33538124898317) (lf 7527109338470707314718) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028331806795) (lf 1157507577135939598) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104933028021) (lf 1125974681821200392) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9346855575561) (lf 7379481334988652527632) (lf 93465870942250) (lf 9346855575561)) (node (lf 16241836212) (lf 9150503889449974857772) (lf 16241836212) (lf 16241836212)) (node (lf 65426915254295) (lf 84669777584154) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727732084845) (lf 9224254819355742208012) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1270064576834289691) (lf 9297969744653746339864) (lf 1126034055449444462) (lf 1270064576834289691)) (node (lf 138001528610971) (lf 8043744286519220420662) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369947) (lf 1157559256062263338) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 78072708153358) (lf 3490065) (lf 3490065))) (node (node (lf 99517145063557) (lf 8043591149838238384156) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445588753034933305504) (lf 9372081032898448162936) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 974959) (lf 9076428662987640897544) (lf 974959) (lf 974959)) (node (lf 3293509) (lf 1125982378402873366) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1207006483456327693) (lf 6346364587667236257808) (lf 1098968476817408036) (lf 1207006483456327693)) (node (lf 846773498580123788) (lf 8855355976573503766558) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436416017) (lf 141296774512654) (lf 5436416017) (lf 5436416017)) (node (lf 66528440148023) (lf 639588117866725388) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 151736094523416) (lf 9371783738148436525072) (lf 945863679390859332) (lf 151736094523416)) (node (lf 11437260579666835849238) (lf 7379508373079091216430) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973401625) (lf 90170758610980) (lf 5973401625) (lf 5973401625)) (node (lf 69827243663423) (lf 9224470992137856385036) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 4093878299) (lf 8043735262827291246616) (lf 4093878299) (lf 4093878299)) (node (lf 8389107741) (lf 9150566947541339553850) (lf 8389107741) (lf 8389107741)) (node (lf 6376087631) (lf 1157560357318737988) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 6125012669280108625942) (lf 3277083) (lf 3277083))) (node (node (lf 11678318759) (lf 7527172387765978988572) (lf 11678318759) (lf 11678318759)) (node (lf 1026932878649892996) (lf 725164211529007112) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16779141290) (lf 6272568599774962565128) (lf 16779141290) (lf 16779141290)) (node (lf 3162451) (lf 7231871359099246788634) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1543626759) (lf 3244397) (lf 945840591391571994) (lf 1543626759)) (node (lf 11879653513) (lf 9298275991627431346204) (lf 11879653513) (lf 11879653513)) (node (lf 1646729) (lf 1157503178955145228) (lf 1646729) (lf 1646729)) (node (lf 1974385) (lf 9224110701968642834440) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980976582788) (lf 7822122127965194256400) (lf 91266713468966) (lf 7527046286980976582788)) (node (lf 855780697969049742) (lf 7600842277067709333544) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 133055538446547) (lf 945844442500841494) (lf 133055538446547) (lf 133055538446547)) (node (lf 16712130777) (lf 7231862344203410636812) (lf 16712130777) (lf 16712130777))) (node (node (lf 118209782161559) (lf 9298275985030361579536) (lf 115455969345610) (lf 118209782161559)) (node (lf 3825639449) (lf 9298239972726016966702) (lf 3825639449) (lf 3825639449)) (node (lf 51133398212635) (lf 141298384846886) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 738668411462385678) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614550798350) (lf 7895918118056491204636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325103) (lf 9371927886321861476428) (lf 12819325103) (lf 12819325103)) (node (lf 1056857) (lf 115457378861138) (lf 1056857) (lf 1056857)) (node (lf 3309863) (lf 9002758787979561713686) (lf 3309863) (lf 3309863)))) (node (node (node (lf 84122371432581) (lf 3211639) (lf 747687705345048612) (lf 84122371432581)) (node (lf 129205167022219) (lf 8855220868584682405918) (lf 129205167022219) (lf 129205167022219)) (node (lf 59929625469003) (lf 1157540562351046668) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990867) (lf 9076563770976462258184) (lf 1990867) (lf 1990867))) (node (node (lf 113810124972175) (lf 6420223621556246741008) (lf 9076897053841562697766) (lf 113810124972175)) (node (lf 11879686313) (lf 7527082324569524437036) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206611) (lf 747682209196195866) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204578791643) (lf 7231889365801174908940) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 828750302635278472) (lf 7379472332187444281368) (lf 1126015363751706706) (lf 828750302635278472)) (node (lf 67623924883483) (lf 9150566944242804670516) (lf 67623924883483) (lf 67623924883483)) (node (lf 122610245066907) (lf 1157532867782803498) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 765690009226657806) (lf 3211529) (lf 3211529))) (node (node (lf 1319069) (lf 8043555121041219354652) (lf 1319069) (lf 1319069)) (node (lf 1564833) (lf 9372081013107238862932) (lf 1564833) (lf 1564833)) (node (lf 1712289) (lf 137449758998638) (lf 1712289) (lf 1712289)) (node (lf 3350935) (lf 945838390623420438) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10403029131) (lf 3391869) (lf 90167201841188) (lf 10403029131)) (node (lf 59926403915789) (lf 8043618172535514284062) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879407095822) (lf 747686058359308302) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 139104664330421) (lf 9076743914961557405704) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849072140) (lf 8855220860888101011472) (lf 945849387618811946) (lf 82209907429036952849072140)) (node (lf 4094074917) (lf 9298086849239174463532) (lf 4094074917) (lf 4094074917)) (node (lf 16577667287) (lf 1098966830100152346) (lf 16577667287) (lf 16577667287)) (node (lf 114852675792889672658288700) (lf 1098955282677579788) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120407060603019) (lf 7379535382582227583000) (lf 120407060603019) (lf 120407060603019)) (node (lf 138001260044443) (lf 9372062982216054931510) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369933) (lf 1125993376136511530) (lf 8389369933) (lf 8389369933)) (node (lf 3277077) (lf 945833994456023054) (lf 3277077) (lf 3277077))) (node (node (lf 1026919682631073957) (lf 7379517370382741323804) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1459212463857270853) (lf 93469293944874) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15369576617) (lf 6124958618387998687240) (lf 15369576617) (lf 15369576617)) (node (lf 3490121) (lf 9076897045045469675542) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112709673787531) (lf 7379382255796850196496) (lf 9224480012531250675748) (lf 112709673787531)) (node (lf 61026049810471) (lf 8855364983772758523934) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948559) (lf 141296774529038) (lf 16174948559) (lf 16174948559)) (node (lf 7986667575) (lf 9076437672385918910476) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 8043681215233716191248) (lf 1126007667170033732) (lf 1237015)) (node (lf 16577405111) (lf 7600896323561772761134) (lf 16577405111) (lf 16577405111)) (node (lf 8120901705) (lf 90170758889508) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711701987074490430) (lf 6272568603073497448462) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 121506572230797) (lf 9371927857734559154200) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091067) (lf 9372080998813587701818) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 10805411914) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 693636813369327638) (lf 3391773) (lf 3391773))) (node (node (lf 31338833174565) (lf 7896125283639350624284) (lf 31338833174565) (lf 31338833174565)) (node (lf 14362984648) (lf 765700456466169864) (lf 14362984648) (lf 14362984648)) (node (lf 68726792233005) (lf 675614718278418440) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293523) (lf 747682207921127450) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 1130628) (lf 3473755) (lf 765696606430642202) (lf 1130628)) (node (lf 101716168335525) (lf 9371873816738053865500) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166948361) (lf 88519813726216) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523751535) (lf 7231817306008113594376) (lf 8523751535) (lf 8523751535))) (node (node (lf 95118293082253) (lf 9371630615761105649680) (lf 9002776811174164250662) (lf 95118293082253)) (node (lf 97318524510375) (lf 8855419026968287068190) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948497) (lf 725164212468531222) (lf 16174948497) (lf 16174948497)) (node (lf 140204310192311) (lf 675616914885754892) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830433718279) (lf 8043699229632225706000) (lf 9224317900536851087428) (lf 47830433718279)) (node (lf 16577454263) (lf 8855355985369596788782) (lf 16577454263) (lf 16577454263)) (node (lf 16711885015) (lf 1107975679092113444) (lf 16711885015) (lf 16711885015)) (node (lf 1153061708849987774) (lf 9076473702282449567758) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8117414157133615939724) (lf 9372080980121890029592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091053) (lf 9150512914241415659596) (lf 16980091053) (lf 16980091053)) (node (lf 14967070927) (lf 141303619682378) (lf 14967070927) (lf 14967070927)) (node (lf 3408159) (lf 738672807227195414) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541129293831) (lf 3342703) (lf 1107970178648211482) (lf 22541129293831)) (node (lf 163830319906859) (lf 8043537107742221467678) (lf 163830319906859) (lf 163830319906859)) (node (lf 50033081294923) (lf 738678858970333196) (lf 50033081294923) (lf 50033081294923)) (node (lf 16174948529) (lf 747672312182259720) (lf 16174948529) (lf 16174948529))) (node (node (lf 43433863553039) (lf 9371648630159615164432) (lf 945847188461338662) (lf 43433863553039)) (node (lf 7583703087) (lf 8043618178033072422952) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158341) (lf 141297311399958) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827377979483) (lf 9076536751577721241612) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 963870386419859607) (lf 6862891440528599253016) (lf 134148204101706) (lf 963870386419859607)) (node (lf 12416639157) (lf 9371765743541136310324) (lf 12416639157) (lf 12416639157)) (node (lf 67626341195803) (lf 91266847391777) (lf 67626341195803) (lf 67626341195803)) (node (lf 3293443) (lf 7231871352502177021966) (lf 3293443) (lf 3293443))) (node (node (lf 122606218076303) (lf 9371657643955939688476) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325175) (lf 9372062994310682837068) (lf 17114325175) (lf 17114325175)) (node (lf 1827025) (lf 1157560358258262098) (lf 1827025) (lf 1827025)) (node (lf 3260715) (lf 7748398205363540017174) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110512261111941) (lf 3449251) (lf 765702101572861988) (lf 110512261111941)) (node (lf 1053944579064422538) (lf 7822230222052832739358) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120960239378628) (lf 1098966829160628236) (lf 120960239378628) (lf 120960239378628)) (node (lf 68727329169461) (lf 882780301137838088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198828687) (lf 7379472327789397770256) (lf 882798992701292586) (lf 113811198828687)) (node (lf 16174686353) (lf 8043618180232095678508) (lf 16174686353) (lf 16174686353)) (node (lf 990910679573217476) (lf 1157532866709061658) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9372081034555501134042) (lf 9002776796880513089548) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 32437673631771) (lf 9371720692151699734552) (lf 9224471030620763357266) (lf 32437673631771)) (node (lf 16845873339) (lf 9371846809433940754486) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029675162) (lf 945849391041364010) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 882783599538503694) (lf 3293453) (lf 3293453))) (node (node (lf 1315079681447624741) (lf 7527055294175667142684) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105533) (lf 9372081014206750490710) (lf 2105533) (lf 2105533)) (node (lf 16242262244) (lf 1157562559697469558) (lf 16242262244) (lf 16242262244)) (node (lf 3506497) (lf 945838392368316438) (lf 3506497) (lf 3506497)))) (node (node (node (lf 765696608578928779) (lf 3359103) (lf 945846089083928612) (lf 765696608578928779)) (node (lf 103915460059301) (lf 7822320294045380313118) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465225) (lf 882794047180668942) (lf 5436465225) (lf 5436465225)) (node (lf 9150688575524852891828) (lf 1125974681821478920) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7674638256168252850316) (lf 9371765723749927010320) (lf 1107978974741233706) (lf 7674638256168252850316)) (node (lf 12685058213) (lf 9298140892434703007788) (lf 12685058213) (lf 12685058213)) (node (lf 16577716439) (lf 1157562553523453978) (lf 16577716439) (lf 16577716439)) (node (lf 1153060609606975676) (lf 9002956940865608237068) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 837756402579759242) (lf 7822338305145354944536) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094124061) (lf 9298077849736501100602) (lf 4094124061) (lf 4094124061)) (node (lf 16980353243) (lf 1157540566109143108) (lf 16980353243) (lf 16980353243)) (node (lf 3227927) (lf 1098956382189486094) (lf 3227927) (lf 3227927))) (node (node (lf 25841275035655) (lf 7822257242551085383708) (lf 25841275035655) (lf 25841275035655)) (node (lf 125907840344261) (lf 137449759055994) (lf 125907840344261) (lf 125907840344261)) (node (lf 136355549839560) (lf 639585921125171208) (lf 136355549839560) (lf 136355549839560)) (node (lf 3260747) (lf 738675006250450970) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 11074117765) (lf 3440993) (lf 7748515301152875118618) (lf 11074117765)) (node (lf 12416524455) (lf 9371900838335818137628) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 141296371875848) (lf 14027399365) (lf 14027399365)) (node (lf 69826572574767) (lf 9076491713382424199176) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552835717) (lf 6420169578360718196752) (lf 7748515307749944885286) (lf 112711552835717)) (node (lf 96218744414351) (lf 9150666011339979096094) (lf 96218744414351) (lf 96218744414351)) (node (lf 185823505580115) (lf 765694402843910166) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144050661371592886) (lf 9076473701182937939980) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 47832447049751) (lf 8043708236831480463376) (lf 1126007667170312260) (lf 47832447049751)) (node (lf 105015642742935) (lf 8855364992568851546158) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 1157562554194542628) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 693632415322816526) (lf 1056889) (lf 1056889))) (node (node (lf 34636696870935) (lf 6641539521041959993372) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 9150539935839179931724) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 141304022384714) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 9224110709665224228886) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 1125984577426145306) (lf 40133852274697)) (node (lf 96218878664843) (lf 8043555122140730982430) (lf 96218878664843) (lf 96218878664843)) (node (lf 181425459019851) (lf 765700456734605324) (lf 181425459019851) (lf 181425459019851)) (node (lf 16443662547) (lf 9224119709167897591816) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961593097067841052678) (lf 7379409277394614468624) (lf 9224317884044176670758) (lf 9961593097067841052678)) (node (lf 3288670225) (lf 9372026945722454507560) (lf 3288670225) (lf 3288670225)) (node (lf 5973385285) (lf 1157560354231730198) (lf 5973385285) (lf 5973385285)) (node (lf 1702428837122097210) (lf 747674508923813900) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 3825410071) (lf 9297861658262689251352) (lf 137447141654602) (lf 3825410071)) (node (lf 12416622761) (lf 8855355988668131672116) (lf 12416622761) (lf 12416622761)) (node (lf 67626072629275) (lf 1157559255793827878) (lf 67626072629275) (lf 67626072629275)) (node (lf 3416479) (lf 747675610851360782) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843072142) (lf 8043537106642709839900) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516145) (lf 9298239990318203011150) (lf 516145) (lf 516145)) (node (lf 1810641) (lf 141303619682412) (lf 1810641) (lf 1810641)) (node (lf 3391789) (lf 882787995303313430) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 882795691884707876) (lf 110512261243017)) (node (lf 33538124898341) (lf 8043600158137004769310) (lf 33538124898341) (lf 33538124898341)) (node (lf 120960037978252) (lf 1125988426924900364) (lf 120960037978252) (lf 120960037978252)) (node (lf 139104664576213) (lf 74774039052296) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927837191354318991) (lf 8043555114444149587984) (lf 9224254835848416624682) (lf 927837191354318991)) (node (lf 16308986039) (lf 7822338316140471222316) (lf 16308986039) (lf 16308986039)) (node (lf 1098999269854716100) (lf 1157540563290570778) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9298289549712696230074) (lf 7748515293456293724172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1270046982769180699) (lf 7527082313574408159256) (lf 1108019656671527020) (lf 1270046982769180699)) (node (lf 12819325083) (lf 9371864823832450269238) (lf 12819325083) (lf 12819325083)) (node (lf 1810525) (lf 93465870680097) (lf 1810525) (lf 1810525)) (node (lf 3408145) (lf 9224254820455253835790) (lf 3408145) (lf 3408145))) (node (node (lf 99517413531813) (lf 6862999529118679597084) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 9298276037806919712880) (lf 1450145) (lf 1450145)) (node (lf 16443547845) (lf 630578721870413832) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 82470754942998) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42334217707533) (lf 5756068777307456864272) (lf 1098968476817391652) (lf 42334217707533)) (node (lf 103915460010125) (lf 7600977379558972555294) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965261) (lf 945844441963970574) (lf 7583965261) (lf 7583965261)) (node (lf 8523817079) (lf 9076897037348888281096) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704491033) (lf 7822257235954015617040) (lf 9076897056040585953322) (lf 5704491033)) (node (lf 1098981675520925860) (lf 9372026947921477763116) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401685) (lf 1157518573728776228) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 1107962482066817036) (lf 2089087) (lf 2089087))) (node (node (lf 981886983952621706) (lf 9298077831044803428376) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8389107765) (lf 9150539925943575281722) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 141300398407748) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 1125977980356378638) (lf 3490073) (lf 3490073))) (node (node (lf 10846928735012546469894) (lf 9150422815860589019164) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 125907840311429) (lf 675614713111035912) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355549610152) (lf 9224011622776840503304) (lf 136355549610152) (lf 136355549610152)) (node (lf 3457357) (lf 9076536759274302636058) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1006706695) (lf 3539297) (lf 9224254827052323602458) (lf 1006706695)) (node (lf 101716168319113) (lf 9298140883638609985564) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712329) (lf 1125988426656464904) (lf 1712329) (lf 1712329)) (node (lf 7449731119) (lf 738665110645800968) (lf 7449731119) (lf 7449731119))) (node (node (lf 7527046280383705464964) (lf 7379400270195359711248) (lf 9076680881059448520742) (lf 7527046280383705464964)) (node (lf 855780697969082534) (lf 9372080983420424912926) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 133605361377491) (lf 1157532866440626198) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259286072) (lf 9002704739286475030540) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10256777044239291965446) (lf 9371927853336512643088) (lf 9076897070334237114436) (lf 10256777044239291965446)) (node (lf 3825655833) (lf 9150566940944269787182) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 882796797234806822) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 6125057700878335901710) (lf 2105593) (lf 2105593))) (node (node (lf 52231030431771) (lf 7526983236581629083676) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341871) (lf 9298122895628379537484) (lf 8523341871) (lf 8523341871)) (node (lf 778333) (lf 141301337915474) (lf 778333) (lf 778333)) (node (lf 3309861) (lf 7748380190965030502422) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143287027277830) (lf 3277173) (lf 7231871364596804927524) (lf 9740205143287027277830)) (node (lf 129204227498123) (lf 6862972508620426952734) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132458688581) (lf 88520081883148) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023667) (lf 765686710691774472) (lf 2023667) (lf 2023667))) (node (node (lf 96216999387275) (lf 9297870661063897497616) (lf 1125991174495895590) (lf 96216999387275)) (node (lf 11879702697) (lf 8855220876281263800364) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632900) (lf 1157515274522755098) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139105067163867) (lf 9002758782482003574796) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 3825410057) (lf 7526983234382605828120) (lf 115456103776338) (lf 3825410057)) (node (lf 16711622809) (lf 9298113875234985246772) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439131) (lf 1157562554328760358) (lf 121510733439131) (lf 121510733439131)) (node (lf 3547567) (lf 7231889366900686536718) (lf 3547567) (lf 3547567))) (node (node (lf 270361) (lf 7527046286976412385308) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 9298140914424935563348) (lf 1564861) (lf 1564861)) (node (lf 2105561) (lf 141303619682414) (lf 2105561) (lf 2105561)) (node (lf 3408175) (lf 9002893895968383074326) (lf 3408175) (lf 3408175)))) (node (node (node (lf 900812294652502148) (lf 3309947) (lf 9076680879959936892964) (lf 900812294652502148)) (node (lf 59927477723179) (lf 7600896314765679738910) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523139599) (lf 725164211931660302) (lf 44535523139599) (lf 44535523139599)) (node (lf 136905641074869) (lf 945830695786921992) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 26939175854093) (lf 7527055287578597376016) (lf 1098971775351996458) (lf 26939175854093)) (node (lf 16241868980) (lf 9298077842039919706156) (lf 16241868980) (lf 16241868980)) (node (lf 65426781003799) (lf 88521021702170) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329366109) (lf 945832893065281548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 102815008792731) (lf 7379517368183718068248) (lf 1126035154961088622) (lf 102815008792731)) (node (lf 12550758555) (lf 9371927874227233570870) (lf 12550758555) (lf 12550758555)) (node (lf 6241869853) (lf 1107978974740693025) (lf 6241869853) (lf 6241869853)) (node (lf 3522833) (lf 1098956382189207566) (lf 3522833) (lf 3522833))) (node (node (lf 99517413499013) (lf 9150395794262824747036) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 141296371245064) (lf 1613893) (lf 1613893)) (node (lf 909351) (lf 9224002615577585745928) (lf 909351) (lf 909351)) (node (lf 3342661) (lf 1098960780236013590) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1207006484530069517) (lf 6420151563962208682000) (lf 1107975676206366756) (lf 1207006484530069517)) (node (lf 846773498580074636) (lf 9298077834343338311710) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965201) (lf 78072707817486) (lf 7583965201) (lf 7583965201)) (node (lf 8523800663) (lf 7748272099076415275020) (lf 8523800663) (lf 8523800663))) (node (node (lf 151738242007064) (lf 7527172381168909221904) (lf 107759387885636) (lf 151738242007064)) (node (lf 11437512784544570728470) (lf 8043591159733843034158) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 5973385289) (lf 141298250629156) (lf 5973385289) (lf 5973385289)) (node (lf 69826975227999) (lf 9224479999337111142412) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6241361947) (lf 9150539907251877609496) (lf 6241361947) (lf 6241361947)) (node (lf 12685107381) (lf 9298140900131284402234) (lf 12685107381) (lf 12685107381)) (node (lf 8523604059) (lf 1126007669787672644) (lf 8523604059) (lf 8523604059)) (node (lf 3293467) (lf 6272586621870053474326) (lf 3293467) (lf 3293467))) (node (node (lf 12215189671) (lf 8043681221830785957916) (lf 12215189671) (lf 12215189671)) (node (lf 1026937276696404100) (lf 738678858701897736) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 68727060930637) (lf 7231799291609604079624) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195219) (lf 747682205505208346) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 2617368583) (lf 3309933) (lf 945840591525789722) (lf 2617368583)) (node (lf 6789194545579406164104) (lf 9372080982320913285148) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399365) (lf 725162012774154252) (lf 14027399365) (lf 14027399365)) (node (lf 62129856946257) (lf 6272640657369000624136) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 7895909104260166680592) (lf 91266847686694) (lf 1171471)) (node (lf 855780147877691534) (lf 7379508369780556333096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 1157540563022135318) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 738667309669056524) (lf 16712130745) (lf 16712130745))) (node (node (lf 118209782210711) (lf 9372080975723843518480) (lf 115456103563338) (lf 118209782210711)) (node (lf 8120639541) (lf 9372026949020989390894) (lf 8120639541) (lf 8120639541)) (node (lf 67626206978075) (lf 945847192018108454) (lf 67626206978075) (lf 67626206978075)) (node (lf 3195139) (lf 738668411596603406) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614550765582) (lf 8043492070646436053020) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 9150666036628746534988) (lf 12819325087) (lf 12819325087)) (node (lf 729121) (lf 141301337931858) (lf 729121) (lf 729121)) (node (lf 3424553) (lf 9076545764274534137878) (lf 3424553) (lf 3424553)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 747687705479266340) (lf 92918464454789)) (node (lf 837765199746654346) (lf 9297942726354516951070) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 59928551710733) (lf 88520082161676) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 9224137723566407106568) (lf 2007157) (lf 2007157))) (node (node (lf 113811198713999) (lf 7527028265980833103888) (lf 9224471006431507546150) (lf 113811198713999)) (node (lf 11879686289) (lf 8855247897879028072492) (lf 11879686289) (lf 11879686289)) (node (lf 134704470319301) (lf 1157516374034399258) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204578791611) (lf 765688907433328652) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 972878685320454294) (lf 7527046284777389129752) (lf 1098993765584846930) (lf 972878685320454294)) (node (lf 11585104751533025091626) (lf 9371927873127721943092) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 138003676356763) (lf 93469293494314) (lf 138003676356763) (lf 138003676356763)) (node (lf 3260681) (lf 765690009360875534) (lf 3260681) (lf 3260681))) (node (node (lf 1319065) (lf 8855211860285916020764) (lf 1319065) (lf 1319065)) (node (lf 2105535) (lf 9150666042126304673878) (lf 2105535) (lf 2105535)) (node (lf 9445732885817342951584) (lf 141304022384750) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375425) (lf 82470620446742) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476770955) (lf 3416479) (lf 90167336058916) (lf 11476770955)) (node (lf 59927477723149) (lf 8855274911780210950174) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027448463) (lf 1157516373229092878) (lf 14027448463) (lf 14027448463)) (node (lf 134705544077493) (lf 9224317867551502254088) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 82209907429036952849072136) (lf 6862999522521609830416) (lf 9002956957358282653738) (lf 82209907429036952849072136)) (node (lf 64325524299813) (lf 9371873825534146887724) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564384919) (lf 1157559254988521498) (lf 14564384919) (lf 14564384919)) (node (lf 114852675792889672121417788) (lf 1107962482066538508) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 102815008776331) (lf 8043618169236979400728) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150619963546) (lf 9372080996614564446262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241755165) (lf 1157562554597195818) (lf 6241755165) (lf 6241755165)) (node (lf 3293461) (lf 9002956941965119864846) (lf 3293461) (lf 3293461))) (node (node (lf 1026915284316102788) (lf 8043600157037493141532) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 178125984563269) (lf 10805583946) (lf 178125984563269) (lf 178125984563269)) (node (lf 16712081609) (lf 6272532570977943535624) (lf 16712081609) (lf 16712081609)) (node (lf 3539273) (lf 9224480004834669281302) (lf 3539273) (lf 3539273)))) (node (node (node (lf 112710479093899) (lf 7526956208386795044880) (lf 7231889380094826070054) (lf 112710479093899)) (node (lf 61026049810447) (lf 9298086841542593069086) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448465) (lf 1098966829294845966) (lf 14027448465) (lf 14027448465)) (node (lf 13798732086666477617206) (lf 5682272791614206427148) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 17044108140551) (lf 9150485859658302554128) (lf 945863681135755332) (lf 17044108140551)) (node (lf 101717107859607) (lf 8043618181331607306286) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973286937) (lf 141298250907684) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889951) (lf 7231799294908138962958) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 121508719730843) (lf 9150666008041444212760) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685058221) (lf 9371864833728054919240) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 17247862858) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 9076491721079005593622) (lf 3440925) (lf 3440925))) (node (node (lf 22542605918217) (lf 8043699236229295472668) (lf 22542605918217) (lf 22542605918217)) (node (lf 1687752) (lf 882794046778015752) (lf 1687752) (lf 1687752)) (node (lf 1639378441600868428) (lf 9076473698983914684424) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3342675) (lf 9002758790178584969242) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 9463472261) (lf 3318163) (lf 9002776804577094483994) (lf 9463472261)) (node (lf 92919941079177) (lf 8043735265026314502172) (lf 92919941079177) (lf 92919941079177)) (node (lf 1477229061658452036) (lf 141296371859464) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 7584211023) (lf 7748326140072920563720) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552868493) (lf 5829873768000938803216) (lf 9076563787469136674854) (lf 112711552868493)) (node (lf 97318524510351) (lf 9150566932148176764958) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 1157509776696098838) (lf 1728595) (lf 1728595)) (node (lf 1144050661371822294) (lf 7748308127873434304524) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 47832447000599) (lf 9298077826646756917264) (lf 107759522381892) (lf 47832447000599)) (node (lf 12282290327) (lf 9298077843139431333934) (lf 12282290327) (lf 12282290327)) (node (lf 14564384921) (lf 1107975676944629796) (lf 14564384921) (lf 14564384921)) (node (lf 2105473) (lf 9224047654872394416142) (lf 2105473) (lf 2105473))) (node (node (lf 990895282853224588) (lf 6198817663272125448220) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341815) (lf 9298086866831360507980) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 135250735710282) (lf 17114587355) (lf 17114587355)) (node (lf 3440927) (lf 738672809508896790) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852209159) (lf 3375473) (lf 1125984577426128922) (lf 40133852209159)) (node (lf 163831125213227) (lf 6420241643651337650206) (lf 163831125213227) (lf 163831125213227)) (node (lf 1486237360290627659) (lf 1157515273583230988) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140753663295664) (lf 747672312316477448) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 25840603750407) (lf 6198817656675055681552) (lf 945847188595556390) (lf 25840603750407)) (node (lf 3288703017) (lf 7822320299542938452008) (lf 3288703017) (lf 3288703017)) (node (lf 5704933445) (lf 1098966829831716886) (lf 5704933445) (lf 5704933445)) (node (lf 69827377979451) (lf 9224110704167666089996) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 117659959279767) (lf 7379400274593406222360) (lf 135247849947210) (lf 117659959279767)) (node (lf 12416639145) (lf 8043618184630142189620) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 91270270533670) (lf 67626072694859) (lf 67626072694859)) (node (lf 3318163) (lf 747675608435441678) (lf 3318163) (lf 3318163))) (node (node (lf 8191075032088930599054) (lf 6346436651858344083484) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 9372081008709192351820) (lf 12819226783) (lf 12819226783)) (node (lf 2105567) (lf 1126015366369067090) (lf 2105567) (lf 2105567)) (node (lf 3309867) (lf 765694407273168918) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 7748398213060121411620) (lf 92919001391241)) (node (lf 1417261) (lf 8043591150937750011934) (lf 1417261) (lf 1417261)) (node (lf 990906280989720716) (lf 1157559254048997388) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1675407239156768852) (lf 9076680864566774104072) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 783713206245908618) (lf 7527046280379342618640) (lf 882798992835510314) (lf 783713206245908618)) (node (lf 12550856885) (lf 9371783753541599313964) (lf 12550856885) (lf 12550856885)) (node (lf 1098999269854716114) (lf 88521021407258) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372081034555501134010) (lf 9076563773175485513740) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 50029859676187) (lf 7379481339386699038744) (lf 9224480037820018114642) (lf 50029859676187)) (node (lf 103916399583387) (lf 8043699250522946633782) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126021967399051418) (lf 1157540564364312618) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3326221) (lf 882783599672721422) (lf 3326221) (lf 3326221))) (node (node (lf 160531650773029) (lf 7600842270470639566876) (lf 160531650773029) (lf 160531650773029)) (node (lf 1515697) (lf 9298239996915272777818) (lf 1515697) (lf 1515697)) (node (lf 2007269) (lf 6124949611188743929864) (lf 2007269) (lf 2007269)) (node (lf 3522881) (lf 945838392502534166) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155085) (lf 3383707) (lf 9076743930354720194596) (lf 1155085)) (node (lf 95119232770189) (lf 7896107270340352737310) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965263) (lf 1157532865903755278) (lf 7583965263) (lf 7583965263)) (node (lf 9298262528114529304756) (lf 1098953083654619144) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7674638256168252850312) (lf 7379535378184181071888) (lf 1098971775352291370) (lf 7674638256168252850312)) (node (lf 16443220149) (lf 9371927868729675431980) (lf 16443220149) (lf 16443220149)) (node (lf 14967038103) (lf 747687708901818404) (lf 14967038103) (lf 14967038103)) (node (lf 9445872513900345000124) (lf 9076743917160580661260) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 981871590655615114) (lf 8043699234030272217112) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8389107771) (lf 9371864826031473524794) (lf 8389107771) (lf 8389107771)) (node (lf 14832853149) (lf 107762944933956) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 1107963581578444814) (lf 3277079) (lf 3277079))) (node (node (lf 3154452519) (lf 7896044218846057807900) (lf 3154452519) (lf 3154452519)) (node (lf 117111478853765) (lf 725156514947497992) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355549839528) (lf 639585921259388936) (lf 136355549839528) (lf 136355549839528)) (node (lf 3293515) (lf 7748371185964799000602) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 13221601413) (lf 3473761) (lf 882790196742488090) (lf 13221601413)) (node (lf 11342766217) (lf 8043744272225569259548) (lf 11342766217) (lf 11342766217)) (node (lf 14564270277) (lf 1157559253780561928) (lf 14564270277) (lf 14564270277)) (node (lf 62129856700463) (lf 9224065665972369047560) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112711552966797) (lf 6641530507245635469328) (lf 882796793678037030) (lf 112711552966797)) (node (lf 105015105904783) (lf 9298239963929923944478) (lf 105015105904783) (lf 105015105904783)) (node (lf 185823505596499) (lf 765700457405693974) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144050111280234678) (lf 6125012663782550487052) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10256632915856673923078) (lf 8855364976076177129488) (lf 1098986069003452484) (lf 10256632915856673923078)) (node (lf 135802505322663) (lf 9150512897748741242926) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 765703198936973345) (lf 16711885001) (lf 16711885001)) (node (lf 1056881) (lf 9002704740385986658318) (lf 1056881) (lf 1056881))) (node (node (lf 52228882915351) (lf 6715326497336932417564) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309039) (lf 9298113888429124780108) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 115455969345569) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 6272640665065582018582) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 9076897047244492931098) (lf 40134926016521)) (node (lf 129204361732267) (lf 8855211861385427648542) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 1157518572118163468) (lf 1679437) (lf 1679437)) (node (lf 2007283) (lf 7231889363602151653384) (lf 2007283) (lf 2007283))) (node (node (lf 9961593105863934074886) (lf 7526983229984559317008) (lf 91266847965222) (lf 9961593105863934074886)) (node (lf 7583703081) (lf 9372080988917983051816) (lf 7583703081) (lf 7583703081)) (node (lf 64327672045637) (lf 1125988427595989014) (lf 64327672045637) (lf 64327672045637)) (node (lf 1702429936633724986) (lf 7748380185467472363532) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 5972893719) (lf 6346391613663047041048) (lf 1108019656671526986) (lf 5972893719)) (node (lf 16711622837) (lf 9371864822732938641460) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 1107976778603741222) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3449251) (lf 9002758783581515202574) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 6420241642551826022428) (lf 1318945) (lf 1318945)) (node (lf 499769) (lf 9372062995410194464846) (lf 499769) (lf 499769)) (node (lf 2105565) (lf 141303753916524) (lf 2105565) (lf 2105565)) (node (lf 3457325) (lf 7748515298953851863062) (lf 3457325) (lf 3457325)))) (node (node (node (lf 756688309946753156) (lf 3219847) (lf 882795694166409252) (lf 756688309946753156)) (node (lf 24741897609229) (lf 9371765731446508404766) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989720716) (lf 1157562552583929868) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 139104933028069) (lf 74774173270024) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 927837191354310794) (lf 9297933711458680799248) (lf 945849385739698218) (lf 927837191354310794)) (node (lf 12483739828) (lf 8043699245025388494892) (lf 12483739828) (lf 12483739828)) (node (lf 1761367) (lf 88521021685786) (lf 1761367) (lf 1761367)) (node (lf 9372076526007534436538) (lf 882782500026875916) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1270064574955225115) (lf 7822230218754297856024) (lf 1126035154961088620) (lf 1270064574955225115)) (node (lf 16845889723) (lf 8043735279319965663286) (lf 16845889723) (lf 16845889723)) (node (lf 6241869909) (lf 93469293789226) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 945833992576909326) (lf 3440913) (lf 3440913))) (node (node (lf 95119098552453) (lf 7379508363183486566428) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105521) (lf 9372063014101892137072) (lf 2105521) (lf 2105521)) (node (lf 16443547813) (lf 630578722004631560) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 1098960780235997206) (lf 3227973) (lf 3227973)))) (node (node (node (lf 42334217805837) (lf 5829855753602429288464) (lf 1107975676206350372) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 7822338308443889827870) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448785) (lf 945833995731091470) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511255) (lf 9224479997138087886856) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5704687641) (lf 8043618164838932889616) (lf 9224471008630530801706) (lf 5704687641)) (node (lf 1499191) (lf 9298276000423524368428) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 882795697723179044) (lf 5973401673) (lf 5973401673)) (node (lf 69827243729007) (lf 1107962482066833420) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1286173) (lf 9371864807339775852568) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 9371900854828492554298) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1157559257807093828) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 9076897040647423164430) (lf 3195163) (lf 3195163))) (node (node (lf 100617059377319) (lf 9297996768450533867548) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276964864197) (lf 725162012505718792) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1117024664285675688) (lf 6051207670890045292552) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3490125) (lf 9224110711864247484442) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1543577607) (lf 3178861) (lf 84669777920026) (lf 1543577607)) (node (lf 12416524453) (lf 9371927859933582409756) (lf 12416524453) (lf 12416524453)) (node (lf 1777865) (lf 1157562552315494408) (lf 1777865) (lf 1777865)) (node (lf 69826438094895) (lf 738665113061720072) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7527046286980976582794) (lf 7526974222785304559632) (lf 9224254833649393369126) (lf 7527046286980976582794)) (node (lf 792729753094504590) (lf 7527046293573482151976) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 133055269994707) (lf 88520752971798) (lf 133055269994707) (lf 133055269994707)) (node (lf 13872528070710125068344) (lf 6125057699778824273932) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 100615985504407) (lf 9150666003643397701648) (lf 9224471022924181962820) (lf 100615985504407)) (node (lf 8120639543) (lf 9298140893534214635566) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278219) (lf 1157532867514368038) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105585) (lf 7231862345302922264590) (lf 2105585) (lf 2105585))) (node (node (lf 86441664234464075638292494) (lf 7600770212876601507868) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8523341855) (lf 8855419052257054507084) (lf 8523341855) (lf 8523341855)) (node (lf 778329) (lf 115456103563297) (lf 778329) (lf 778329)) (node (lf 3326245) (lf 747680008763654166) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152083120300038) (lf 3309941) (lf 747687703063347236) (lf 9740205152083120300038)) (node (lf 102816082649227) (lf 7600842271570151194654) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551710789) (lf 141296640016396) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315731) (lf 765686710825992200) (lf 16846315731) (lf 16846315731))) (node (node (lf 113809185431691) (lf 9371657637358869921808) (lf 1098969576329035814) (lf 113809185431691)) (node (lf 11879702673) (lf 9297942734051098345516) (lf 11879702673) (lf 11879702673)) (node (lf 119311307530437) (lf 747682203089248282) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067163835) (lf 9076545758776975998988) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 5972893705) (lf 8043492068447412797464) (lf 1098993765584830546) (lf 5972893705)) (node (lf 1531963) (lf 9371900851529957670964) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 882798990016725025) (lf 138003542139035) (lf 138003542139035)) (node (lf 3383707) (lf 765690006944956430) (lf 3383707) (lf 3383707))) (node (node (lf 270353) (lf 7600833263271384809500) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 9371927890719907987540) (lf 1564857) (lf 1564857)) (node (lf 1777825) (lf 135250735710318) (lf 1777825) (lf 1777825)) (node (lf 3359031) (lf 9076680872263355498518) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900812294652559497) (lf 3342715) (lf 9224254832549881741348) (lf 900812294652559497)) (node (lf 59926403964941) (lf 7822257243650597011486) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232104534031) (lf 1157509776159227918) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104664461525) (lf 945830695921139720) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175854089) (lf 7600842263873569800208) (lf 1107978974740955178) (lf 26939175854089)) (node (lf 16241868982) (lf 9371864818334892130348) (lf 16241868982) (lf 16241868982)) (node (lf 65427317907479) (lf 84671053283354) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727329366077) (lf 76973062307852) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 120407194837147) (lf 7527091320773662916632) (lf 9224480056511715786868) (lf 120407194837147)) (node (lf 16845856939) (lf 9150666024534118629430) (lf 16845856939) (lf 16845856939)) (node (lf 6241820749) (lf 1107978977626996778) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 1107963581578166286) (lf 3178773) (lf 3178773))) (node (node (lf 125906229502117) (lf 9297969746852769595420) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 88520216551438) (lf 46734412161093) (lf 46734412161093)) (node (lf 974887) (lf 5534662808028219293704) (lf 974887) (lf 974887)) (node (lf 3424585) (lf 1107967979624972310) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1207006484530167821) (lf 6641512492847125954576) (lf 1125990074984284196) (lf 1207006484530167821)) (node (lf 1433647) (lf 9371864810638310735902) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 88520216395790) (lf 14027448525) (lf 14027448525)) (node (lf 8523800631) (lf 639588120148426764) (lf 8523800631) (lf 8523800631))) (node (node (lf 151738242203672) (lf 7822320286348798918672) (lf 107759522103364) (lf 151738242203672)) (node (lf 12416639143) (lf 7600878309163263246382) (lf 12416639143) (lf 12416639143)) (node (lf 8120901717) (lf 945846092506480676) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634616894) (lf 6051207674188580175886) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6241361933) (lf 9298113859841822457880) (lf 6241361933) (lf 6241361933)) (node (lf 12685107373) (lf 9371927876426256826426) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 1157562556342026308) (lf 6376087583) (lf 6376087583)) (node (lf 3326235) (lf 7748326147769501958166) (lf 3326235) (lf 3326235))) (node (node (lf 12215238823) (lf 7600977378459460927516) (lf 12215238823) (lf 12215238823)) (node (lf 1026937276964839556) (lf 747686057956655112) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 68727060930605) (lf 675614715862499336) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227987) (lf 7748380193164053757978) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 2617434119) (lf 3342701) (lf 9076743924857162055706) (lf 2617434119)) (node (lf 1400875) (lf 6346436652957855711262) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 1157507577001721868) (lf 14564270277) (lf 14564270277)) (node (lf 62129856946225) (lf 7231871349203642138632) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 17043571204103) (lf 8043483056850111528976) (lf 1098969576328740902) (lf 17043571204103)) (node (lf 3288719405) (lf 7379517376979811090472) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369477) (lf 88520753250326) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712114361) (lf 7748371178268217606156) (lf 16712114361) (lf 16712114361))) (node (node (lf 100066162573463) (lf 5829873772398985314328) (lf 1098993765584617546) (lf 100066162573463)) (node (lf 3825541145) (lf 9298276001523035996206) (lf 3825541145) (lf 3825541145)) (node (lf 52232909905995) (lf 1157540564095877158) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227907) (lf 9076536752677232869390) (lf 3227907) (lf 3227907))) (node (node (lf 87421577519247) (lf 8855148809891132719132) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 9298239989218691383372) (lf 17114325179) (lf 17114325179)) (node (lf 106390194915959185433296928) (lf 1098993768604794962) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522857) (lf 9224119716864478986262) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110510650499205) (lf 3375481) (lf 9002758795676143108132) (lf 110510650499205)) (node (lf 1053944579064430763) (lf 9371729702649489375262) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 59928551661581) (lf 141296640294924) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867093) (lf 882780298721918984) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96217938911371) (lf 8043537100045640073232) (lf 9224480013630762303526) (lf 96217938911371)) (node (lf 16174686381) (lf 7527091331768779194412) (lf 16174686381) (lf 16174686381)) (node (lf 134704738771141) (lf 765700457674129434) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204578660539) (lf 7748398199865981878284) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7969822190145161576584) (lf 7822194189957278826520) (lf 1108000964973805650) (lf 7969822190145161576584)) (node (lf 11585104751533025091610) (lf 9372026952319524274228) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003407855771) (lf 93467146010666) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326217) (lf 9076563774274997141518) (lf 3326217) (lf 3326217))) (node (node (lf 1319057) (lf 9371720694350722990108) (lf 1319057) (lf 1319057)) (node (lf 1548473) (lf 9298239994716249522262) (lf 1548473) (lf 1548473)) (node (lf 1925349) (lf 1157560360539963508) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 82470754664470) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10403045515) (lf 3473789) (lf 1107975676206071844) (lf 10403045515)) (node (lf 90673421238059478307602444) (lf 9150422816960100646942) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972559) (lf 765690004797399054) (lf 14966972559) (lf 14966972559)) (node (lf 9298276040563618513108) (lf 74774173548552) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 82209907429036952849055752) (lf 7379508356586416799760) (lf 9076743933653255077930) (lf 82209907429036952849055752)) (node (lf 7852171301) (lf 8043735273822407524396) (lf 7852171301) (lf 7852171301)) (node (lf 14967038163) (lf 1107974029354909722) (lf 14967038163) (lf 14967038163)) (node (lf 114852675792886373586534460) (lf 1125976880844455948) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120407194820747) (lf 7822320290746845429784) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548349) (lf 8043681238323460374586) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 107762944655428) (lf 8389369885) (lf 8389369885)) (node (lf 3326229) (lf 9076743918260092289038) (lf 3326229) (lf 3326229))) (node (node (lf 1026919682362613892) (lf 9371765730346996776988) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 178126521434181) (lf 17247862817) (lf 178126521434181) (lf 178126521434181)) (node (lf 16712081577) (lf 7231763262812585050120) (lf 16712081577) (lf 16712081577)) (node (lf 3162443) (lf 6125057707475405668378) (lf 3162443) (lf 3162443)))) (node (node (node (lf 112711552835723) (lf 7600743184681767469072) (lf 7748398214159633039398) (lf 112711552835723)) (node (lf 34637770711055) (lf 9371873817837565493278) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948557) (lf 1157559254183215118) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672215) (lf 6124994649384040972300) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238650343447) (lf 9298059812248247402512) (lf 945863681269973060) (lf 30238650343447)) (node (lf 135802102669479) (lf 7600977388355065577518) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901657) (lf 90170758905892) (lf 8120901657) (lf 8120901657)) (node (lf 1153061709118619870) (lf 675618014397382670) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 121508719730829) (lf 9298239960631389061144) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685058205) (lf 9372026963314640552008) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 10805428298) (lf 6375989279) (lf 6375989279)) (node (lf 3473693) (lf 6125057705276382412822) (lf 3473693) (lf 3473693))) (node (node (lf 10920724719606218145800) (lf 8855355975473992138780) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1753288) (lf 1157532865501102088) (lf 1753288) (lf 1753288)) (node (lf 1639378441600868396) (lf 9224047651573859532808) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3391829) (lf 9076545766473557393434) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p36924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d6493585f5169a17dc5608707079e0f1434b88430e5e1d3c931924f181e23942e382b10cd2496c936d23d04e9498e388871516b62d4427b871316ba18fc383869710861cbc3a7871716b249ac2fa8b4d0bee2b042dc85af24c6496c211844ea4b7019c04388e5036e496a935c41b180d49a61908323154201344ac52678d2e499631e84cca4c70abc1588aa100962392930c5b507a20f2c0a0525f8e221c5c5ac871316ba0f8c5a685f50846301a92ec2b124b711d406f525993be023c0c352578e221c545ad871316ba16d42d7863d0c7e131c5a8525586e6157c34b86df24a72104928c85d10b5493e2dc83d1079e021c074524da4920f82925c7150e2e179a924c7d50f2e072a923c795248b201c3e95243813a0a62022c045000949062af837302f148f60e685e6a477352c61f824f19f948e62d783d1078a061a623d23919ba311c38885af078a0f440c2817113bd48e638885af07a20f2c1e2818713be48e4002923d05da48ec91fc355059d48f638885b507a20f2c8c5800916a205040768958a477354c6238711079e0f1491e8d02a473311c38885b907a20f3c1e2923b00c6017c072923903ea2394103806904de2b0291ec26f049e2b0291dcd2d0e220f3c1de806300be354c63f829304f22be291ccc7f0e2216e41e883cf181e039c06988e4a46f18e41ac82d6a2e3173c3179170a46b017c0b65233891e1fe600087f910421c8a918c19f02cd48be00080390e721c62426c7990e73213439c522d89c61002915c05f000948a610381f2a44f0b7c0e552258a4e12320aec39d02ba06aa911c2bb039a0872910c70d09e215c42cf521f877a169c0d5521d8376060a90dc5cb03b9485e2cf9217101948662cf86f710ca202290bc72f10861a5290ac1bb06f20e641e952138b96077a908c2b304e5483e02d8004986730c461983d2a41b1efc1d9520b85aa18ec31784c6a413082c18952078c6a0b52902c05b0121480e3188686a4031cd440a51ff8e5e210a408c59f0ef6217440547ff90ba1ffa3f7c7331022167a3d8c55b0bf6097c22187b110261fba432c86710c91dbe3b78763909e1d8a8fec1f7043941a6834852920c147ee24691f982a647de3fb8771907a1dc28fac05d000947ce6788cef07a547c62e483f4a3df0d3c31c830105a147b61dc83b50be209ca8f5c34f060247a631c82d6a3cf0aec1be81cd23cb309c61283d2a3c70aec1be81cd04dd342e6858d0d07a547860de813f0b6a0f4a8efc6310b8947761be82bb07a5476e2e88444827706f409d4d139a22344c1e94af595ea1d8a8ecd05f0ba641728ebc42f08514756214917fa2fe089a8e9c30107a504fe0de813ea3a310ac8e7c7e30fed47363ba91cb900e21528e4c5f10b89471e41e874aa38b17c48e247b990ce1ee28e2c35704891bee38486faa38721743bd47c38e1e18841d9882d105e1f0a8e0c70b0e1e17fa8dfc85d105146f63fb8851907a21428ddc59f1002219c40451b980ba099c04851b78b9e17128dac6350b891fc641388670fe11fee24687fb0c961c9c41b4817909a205a38dc71b102e17f23b3c8210ecd46ce3898ab7160d46c638b87130e222c8c58e85f5161146be003844ea35b0f3c1e28011001e09d28d5d185085946a68d082288e3f1c7c00051a7a3061dc28d2c059231d1cae39587a8a3431e9c392c0010e4e1c928cfc42d232745fc1144749909e1d228bcc62b0cbd4576005800495eb213c3fa47e3907a1f8a3d1c7130e222bd43d191930d891e8e57a87130e2214548bc91a1233e1704363833706ae17546ce8d511ada36ac8ae85c71b691c863d181c70e421e428aec4a5091a1fdc39087a30b9645723cbc72b0f2d467e57a919ea34718e42e251a195ea17248cfd1930b8946763c787a0a3371f2c3f9516b800245ac0e54757909a1d5a8ccc17102a1465e40387faa32b20843fc51938c6232628c8c4110bc945e631b9178a31f003c002518d82e203e28c5c5b50b5e00442665189800a08c40f0478f909a1e3a3a0c84d0e81461e215918580021f8c8c1c83d0e3d45c638a871305d2198255bc7170e2645c455b5181a2ee0f728bfc7a722fb201c3f3517b886e10aa57ac7130e2216bc2d385c315ea1b242a19179a2ea32628bbc7df0f9721343e551758e2a1c442708686a2e70f8c22251718e2e1c4c2fc85fb16352ade55b85f515692bd62f885c30e2a1c443618af50d1232628b7c1c922db00048b5c78f109a1c628b4c25b087a459e0b88076a2cb001c8ad515da2be089c1288d00a2b701640024b158bca179c211821c95eb0cdc2e185bf058e2c5457a85d519b12bd6388871503c60f2c1de80fb06261a1c26787130cc20f3c14a915d09c2456c1148d531a82351c2948af4a2b71e8c39087f70baa456c8b0848ea2bb459413d8d811b561c543888687099e1c5c270916122ba123c3fb87210bca1f8c208842b086e35b28b2c5d51aa12c562df85c30e261c5416386611629458e41e87a2a2c333646c085291b392c5658a8c989953170c64ec4e3093532662eb85d51b71321e2fc85fb178d2bd638a871315e92c560f183bd079e0a5438a87130e221a1c18584e11952321c64c9161193a14a457acb15162e190457a5161994a09ec648515f84f608a28aec7150e2245741848688a2bb367413d8d1ea2b7367418485d51a3d456623882af0c41) (ReplayFast.packedGroup 6 0xf441e583c5028225bc2f384ff0056171c48482ed010602045978ad7140619042fb9254810b2d3400680852436165404287150e2e075a2cac085169a00349094085969a019c0e087110e2a1c4c5d3871717421c1c0428b7d08e2065c56b81d10bc9097e38a87130b6a16bc33086630c5a13120cbc2ab0bee0dc412f8623237e1eb2042cb4d00ce07043888713174e1c5c5d080850042012c48481b7056211d406f874d0e5a1eb40cb8b2f039a2b5c2fb837104bd065e3888085009a311c4b74085969a00343888715174a1c4c5d385af07a20f140428641165e07345cd80998b720f441e7809b013201640734085969a003438885b90b6a0f441e783cb249e24240738059010a280c04c81cd165e03ac5ac40858b720f3c1e880e7013a2d3403381c10e221c4c5d3871717421c1c2da85af07960f140428ad7055617dc1b88bdf180e097c3d587af0e6e1cc43c1885f0282060c36f896f0256050c2ca8ca1032e067c53b524f969a00342d783d1078a034492781cd0136025492bc05b0305493e38885b507a20f2c5978b59188f1c445a6800d0b5e0f441e280eb14062e6e907818296b716e41e883cf009603a25a6c7110b961c5438b85af07a20f140c38a03169a179a5acc14112dd2d363888b4d165e1c4c5d38717174216e41e883cf039a074c10c8ad701d220bc4844b518b961c5c38a82090bcd2d368b887110e262e9c38a8ba50c82172c38b87150bce082469685d51b69075e0eb85e6968b0f7492381c6964b1c543888ba50e262e9c1e583c50c7a1904560c2ed165d20b6398882c95432d9c3548b9a949f00341764959879e0f144ac81d513bf001c13a49598b720f441e783c5000a23940e6805300f20394030827291cb0f3c1e2827500ba09c2417c16f048e17dc034809b187d1f6638b87150bce01342f24669905e1f62331c6690b82198a27bc6350d110ec60038004811f002400240878e2e1c5438987110e0e16d42d78b5d16b22d6c1d88b4508e213ec04784f7010e2b0415585f70c4620ac39787d711ca293c20548e59542019c38889df12b20ec45a285b907a20f3c010802d01d22392550c7110e2e2d641d88b4508e21c545ad871316ba021c56085f70e0e0aac31188290e5a1eb427b8dad0c822c941b883cb078a097c2f7c1c105d9021e38884f70e2a2d6c1d8871316ba0f2c1e280870c822c9417687170e2a075c0e685ee949f0f54266479f8e6a1e7a043c7110e2a2d6c4ef8959064613dc38b8b5907622d1427d84710e262d7438385b90b5e36b434b85f5108e2d3439887d9149e102c04383d5089d293e38889df12b20ec45a28021005a493c47249df8e221c5c5ac871316ba13dc5278dad0bea2d344ef808f0b6a16bc26691ad000a01fc6234a4f93be13dc04783b10e221c545ad871316ba16d42d783cf07960f143208b25099a495c17691ad0c76174400282d707e601fc118827293bf13dc04787110e2e2d6438a8b5b0e262d742da85af07a20f2c1e28ac10bee36b43208b25099a0bb40a085c900161fb610c81dc89ef1c5c38a83b124b1021e03387110e2e2d6438a8b5b07622d1427d84710e0e0c8c34b88430e5e021c0da874f13be021447282b101bd021e03387110e2e2d6438a8b5b07622d1427d871316ba1c1c92a8a4f0bea23940438b4c811f1c4438a8b5b07621c4c5ae8b510c7e023c8f8800f24b6311a047c7130e222d7438a8b5b16a218fc38b8b5907622d142dc85af07960f143f68b4d089e019c92d8dad0bee2b04043808f11ca277c27b8321063a497c550525b8e2e1c5492cc5c70bc91fb62fa83d71ad10ec6388871516b61c5c5ac871316ba49645a685f507622d4431f8dad088635a42e3865f0c5a129c6ca44438e2a1c4c2e6926a876349941ea87110e2e2d6492c8b4d08da1c4c5ae85f50ab61c545ad870707960f1492d806708861fac3f6872d0e6220a442f862307620aac15786df15822a8431e864124bf2c940e682eca4b71c4492c8b4d24b600842dc83d1079e03a492f88e4a4cb496c01085b50e221c5c5ac871316ba49645a685f50b5e0f441e58141098a25640958ca124c7138c09152598e2e1c542da85af24b2498c1f185e70b8e1332931c7110e2e2d6492c8aa124b600843898b5d0b6a0f441e592650bee2b0492788e50056498a046c08d00094996389871116ba1c545ad8b510c7e36b42e3926ea4b349649328dad0bb649a4937c7150e2649ae317865ea4d316e42d79172a4cb1c4438a8b5b0e262d742da85af0c7a18fc5a883e30999496692d80210e221c5c5ac871316ba16e42da85af0bee49a4560924f11ca49642278067011e277c27b8b5124d64994527526ba4b60084388871516b616d41e883cb09fe498a527c7130e222d741b9855f0e2e2d6423a82b1036e1c545ad870707a2293a27bc7130e222d741b9855f0e2e2d6423a82b1036e1c545ad870707a218fc27b8a4f8d2e2104421872d0e5e1dec3a7880d02f2036c2cf81430326027490f8a4ea4b31c4438b8b590e262d742fb8ac124b600842da85af07a20f2c1e283e316a205044ac80ed24b1497e388871716b21c4c5ae85f5187e01ac91c89dea4b71c4438b8b590e262d742dc85af24d617d45a6926924b6497c22252698e221c545ad85b507a20f2c191926924c705044ac525b8e221c545ad8b5109ee1c4c5ae863f0e2e)) (q (ReplayFast.packedGroup 6 0x16d41e883cb02821dac3d78919008e17b23d7c2f30e2e1c4415682a905462ab45768b1d0082478c11680048ed71c5c3888049009a24641568aac81af1efc3c287130e221c5c5e8837303660bcc38a8bcf0e0e16e41e883cf063a03ac4c0876b0b2e13c427d8bc116fe2e9408c811b1522021c1c883b3033a0274072891901ae1c5c38885b507960eb415680d5155a06740268a91023204fa06bc7110e2e1c545e7876b09f62dfc2788bc10b2e03ac4c0831d0f7e1e143898bd106e606cc1798707183e046408d8a91010e0e441d9819d055a035c556804d17d11dae38887170e2a2f3c18e871317a2190442087338e0e1a5a179c7170e221ccc4c0876b167e0bcc2d783d1078a001402d924e89ef1c54388830909ed1dae8df83cb078a2d4417687150e2e18f42e385e5082246fc5a882f30e221c5438b8bcf0e66260419184ff0e262f4438385b90b5e0f441e2800500b6060c50c92551556111404247378e2a1c4c25e862d0cbd1cbe422876a85e71c4438a8717179e1ccc4c0800d001e490431e832309fe1c1c3d7869710861cbc3e0883f0e6e1edc2e3825f165e2a448df81e324ca021c07f839105e5490638887170b6a16bc1e583c524b12cbe58487110e2e0014007800d0e6626042da85af07960f1492c8b2f0c5e18f438887150e2e2f3c3998981064613fc38987070b6a16bc2d383d1077a003c3d785c70d2e197c4208843098a1cb4397877b0f82499416b924124c606a2920c7110e2e1ccc4c081b500ce1c4c5e8814302aa490450c5265a37e1c4438a8717179e1ccc4c08323036a1c4c5e88707058e07bc5bc8b1d06ce0e241d982a3053e24640418aec965f18bc38a8713165d497e2e3825ea4af1f041d94b0987a2016458451bfa4be001438b871107a20f3c1de805d00b2016c92b8293243e2c7454880a1123201ec03c80850f5a352c8df8d22a4bf1c4438b873313021c542da85af079e0f2c1e2800d000e003c10e85e70b8e496626682ed177203bc59f52578e261c4438b8bd10b5e169c1e283bd00ba016402d8c5d0f460d742a38c8316f21aa45e4524f830603ac50c521b8b921792909c41b00a146fe38b8711079e0ef404e827905262c72623c76b108a1d3a5eac52d17911e0e2e585e48e672f7c5d280fb00ce1c5c38885af0b4e0f441e783cb078a0ef4002805d00b2016c5ea921f14322a4462391bf010e046c5e0857d0e66051c5e485470f460c1c1498c5d1a262c7413e8d2a8e671c4c388871717a20dcc2af81b30e0e0f141de81790ef21e0439b87330f0621840cc86db07161a8c1ae8b78a37f1c4c388871717a20dcc2af81b30e0e16bc2d38391237e05e43bc87810e6e1ccc3c1886103321b6c2bb86a30a8e2f228dfc3910e221c5438b8bcf062e1c4c5e883730abe1c1c2d785a7028e2f242a386a30f461b6c179885918e7219c3db4c478e221c5c1e8921f15221c4c5e88715179e16d42d785a70c7a18fc3208bb9167e131c31d84e3024e126c18382c70a8e2de43d1814519792f7e2da83d10796001c0a04bd58b5e0f441e29256974b0f441e585b5027920460d981470aee20440bc4ba18b7216bc2234b7d823604fa5b3c31d0d2d2d662cf80db0e62203a3a8cb4d10111cc63988750969b219c3c1415f82be001241dc84f10752cbe2e3866092df1c54388896e964b11842004b0980b6487a4b7c4e90d0d1eb638b87130e221eb44b78bd09583491c1ef4aab8e2e1c4c3888bd103ae1eb253bc5cf03bd280e6b984371b1119ce38a87130e222f4c3398bc492df17e457847ad8e2e1c443d647d38e2e1c542f647ad8bea17ec57641d791ca0012042c0850e221c5c5d08713174e1eb42fb8ad711ca075c00247ad810a33f40eb87150e261eb45928dad0b8e18bc330865f05b212743e981f9105e35a4484c42307e520be1f0882ba48e07223e9c085164a36b43d7c5c724951eb63d581d7010a16bc1e883c5000a239402d818301311eae0eb80850e221c4c5d3871717420f3c1e2827515ae1eac484882f2472280a3d5c0850e2e1c445d08713174e0f141e7827515ae17dc91d81d70b720f44072872780c20012331c28d03e5075e04287110e262e9c38b8ba10e2a16bc1e883cf078a075c331827515ae17dc61f8c07030e280c0348909007a00fc2f6466383ae021438a8711174a1c4c5d3871717421c1c2da83d10796019c0038b25180e2f540a085f712de2b5c27f832301061a5c484884b056211d406f85958e6a1d520ebc0850e2a1c445d28713174e1c5c5d087070b6a0f441e583c5004216540a0896f09fe0c8c0eb89090106020456b8a030bee4954075863d1581075e38a8711174a0f441e580210b6a16540a0896f064613fc0da800f00ce075c5558713174e1c5c5d082b108ea00b45be85db0cc62b5c0448a0306e61c9c0758b2e8e4f0f141e7808504e21c4438a8ba50e0e0f2c176863d0c5e1a5c2e28843045e08cc3978b0916ce1f041c483b28cc71c1c2fb81970c4635a441583dd0e5e1f4c42187270d2e1e5432081c88b2b00841e583cf010a1c440eb8aab043a000c3898ba70e2e2e842dc85af07a20f1413a80e915ae24242fb923b187e01a40698a0318e60614146823d02aa031a0ebc0210e2216e42da83d1079e0f2c0eb80e9121200ac5ac41d78e2a1c445d2832103f200840428713174e1c5c5d087070b6a) (q (ReplayFast.packedGroup 6 0x221236cc00b121119ce3d68d950e2216d42d784c51ad2129c506806f15c1188e3b5855b174202143d68c3f1ad210e46be455b8b9a1cda083c7130e2219cc0838bc48557204c3c0425988260152083c1071959057e31785c480930f141de815f0db20d748b8862f0b5e0f141e881850c7a011c38987110e0e1ccc024808508da1eb43968c3f19fa28744df82590ab60aac31186de8db316e42d7844b0d4618f43b58047010a11b42d783c507a2061438987110e0e1eb43968a1d137e156c36c82ab0c451e362e685c48e671e3411985c484df1eac50b89f1029626920afc15f0e6609bc02487ae8f571eac531814716ed1ebe2d783c507a2061402387130e2202143d8872d0bea1ebc2be47b1808e1c4c3888a1d142e27c435485f51b651ebe5e5814916f51e361e783c50b9e09d2399c7130e2218ac2f886c684df16bc2d3854682bf1e342d783c507a2061405a87150e261c442dc85a7079e45c4317826f02be1b1c2df865f0a86112c248873307fe001401f80e882bf0f141e7917104de16bc1e881850e22169c2a280050f5e02140af87ad0e5a26fa3d7c5b90b5e113c1f687368f1b0f1402387130e220f3c3c6917104de1ebc3d88b7b0f6e2b1a3d8c3c5079e45c413785af07a2061402387130e221ec45e58ae70f6f17dc91d47b1878a0f3c13787130e220f2c1de8149143a26fc3548d5d189e093c68547af878a0f3c13787130e22308c6608ce5196a093c5788ae70d522b1a3c6c7130e2218ac364477b87c6113a05ac3cf078a1ebc030877b01691cd60a58ce481af1cd43c640b58f5e035c03085af078a0f440c287110b72112c04287330f5a1cb405b80b51396011c3888dab0c1e28123d7c0d70ed61eba399c0850f5a1cca3d7c5b9079e0f4407285af078a0614388844b010a1eb43968c3f02ba2292396ccd102e230fa311c85b0e5a20a4311476b879e0f143b547ab82920514545477ba2e209ba3b4c33b044d035e2dc85af07a20f3c1e280d700be018c072818700920214399c711079e0f1461f827305e70574452806f11a10576035806d137d011e38b87110b5e0f441e282f3008e061c50c408788260142023c2f30e221c5c2dc83d1079e0f2c1e283bd008e03ec04380e923c224644c0815d010a01ac0958be8871f1eb461f4317879e0f140e68274810f0bcc2dc85af0ed20c5c0d987130e221c5c5e8855f06e60e3c5dc80870e6605e417983cf078a01bc576876ba2e209d218bc7110e2e0e3c5dc8317130203ac59f85b50b5e0f2c1e284cd05da002c2e8815d12111cce17985b90b5e1ccc3b4c44b0f551cce3888717071e2ee418b89810b6a16bc399863d01d62cfc1e583c505da13342e8800b085e2422399c77b0e5a21043888717062e260438a8bcf09fe0c8c399457d999210f46114087808e03ec38b87110b6a169c1e883cb077a050c0d48a91028a051c5bc808717910e3e3888717071d11be2da85af07ce13121c7c31701da260218bc04701f62e92043c087027a2602043c7110e2e0ef42d3804701f60f440d48a910e262f4438a8bcf0e0e16d42d784ff0646040407f8bc1010e124427585450cd61a8c18b8641058e2cfa18bc3730abe1b6c9298692845b1244262415f878a0f3c13780850f5a48ea023c04702bb0bcc024c5b90b5e112a023c04705e61c5c38883cf078a021413a8aed0f5a01bc61f404785e616e42d7844b008e0024042815d0092021417983cf07960f141de8c33187e10dc61b415d85e61c5c38885b907a20f3c1e2806b00de0572024c047084601220aec91915da039408cc72704e5045e2e883f481af16e42d783cf078a018c139844b0f5a0212024c04704321f4a023c7170e2201245dc80470e221c5c1e883cb0b6a05044c080eb167e16e41e782f301d224645bf87d301ae07340348aec80931c5c38885b507a20f2c076804881af1c4438b85b9079e0f4417980e9123216d41e58be9005a01260a08980808f2d4438887170b720f3c1e882f301d22464023872d0fd61dec3898bd106e6157c0d985af0b4e01241ea83e3010a01ac2378179185611040a187a3189e151c5ea40498b6a16bc8b884cc808f1c4c388871717a20dcc0d982f30e2a2f3c38385b90b6a16bc1e883cf0ed2210406b8b3f008e260427f83230272008407680e917722464015802d155a2dfc02481c1039a2bb4034926705520f541f1808508de1ec2024c70707960f140ae40478b6a0f441e5813d05e61c4438a87170b720f441e78117123203a402380490bd9045e38887150e2e2f3c08c8bc101ae2cfc11681170642057c55641178e221c5c06b8b3f02322f043df81b30e261c4438b8bd106e61c1c4208715179e13c411683b3101616d41e883cb078a05040af811700120576176863d0d2d045e1e883cb0b6a05040688053000a1c4438a8717179e13c43898bd10abe06cc1798707022e2a442be859f08de1eac2098ba0822f1c5c38885a707a2045c0438387071e2de458e80bf02b9057e1e883cb0b6a050401087110e2a1c5c5e784f110161d343898bd10abe06cc383804d00822dfc239859f244203742be8bc9013a2a440af921e845b0bcc38b87110b6a0f441e582ad05520a8c5568aed163a478c11681410082001208cc7110e2e1efc3898bd106e606cc38a8bcf0e0e046408d8a91010e0c5c1c883b30e221c5c06b8b3f0e2a) (ReplayFast.packedGroup 6 0x2d943528b60907f10dc66248298c16236c0518a3a8fd72ad43058ab28f6330ac12b8d228f5f1c4456e85b90b5e112c38b8acb15b22acc30687d88e6b0f3c04e83bd053216bc2d383c506ba151c39a87af15f62da413e87b08f5f16bc2d3854707a2027490f84590f62296c0558afc8e6b16bc2d3854707a2027490f87130e221ebc13e84590f062c4c5888b0b0d4e1cd23eecc4304ae36aa3eccc43087a36aa3e9cac50d4e2b923dfcc4f087a36ca3dbc6170c1e011a3d8ccd90a5a36f23d7ccd9067636f23d6c8d5120202ac45747ab8f5622cc05588d88f57028c0528a388f071c5c3888a7f14f6183451b478197322e5c2fb8ace8edb021438b871317061dae3058acb0bee2e1a3aacb090e2e1c4c5868a7b175a0284487807b00f22e0c2fd8ad88ea7062c00d874b8166195e00091830e95193632686570b891d462c387048e6f0c0c16b839d023d188638786208e671c4c19786530d41061e0dd81868e5b08ac9084673857a09ca2aec6350935147e1b986dc89f7002c2e4890880fb046c194807c88df16842d2844a8883140c2c584790b790e3e2cf87510339057600091a7029901f6283813c80770f141e585af0b6a0f443888713007601f4083838f00c2057426684411776061c50e80f11682023c176415d820e00ec389871107a216d42d783c5088249844c284cd030e05721c7c38f088311048ad807c8883041c003800d08810e3e2d785b9020e111c3898711079e0f145d3827315e20e3c0379239143911b600880048887112c1f84317851a09120aec15d177501f603e81078e2e1c54208921a80fb00ec03e8c7f062e041a03ec31700fa106c208844180761c4c38883d10b6a16bc1e583c505da05042668b41130a03bc5dd407d80fa011c3898711170211c438a8bd309f610243ed881310920c5c01d87170e0e0f2c1e285e50b920bb40838b67168101f6389871117020f442dc83cf0042039c48e80d300f90c861908200862f1c4c38887150e2e0f442dc83cf062e2474073841b0f050c5e18b841b062e0024068821900a50c5e220800d062d102e3199174862f1c4c388806700fa2e041e883cb0b6a05044c2803b0b5e0c5c50e80ed17761044266407d8e221c4c1e883cb0b6a05044c2803b0e2a2f4c023802d081601f460744418e221c4c1e883cb0b6a05044c281c1007616bc1e28187143a03b40758bbb168213342e8844100d22bc40e6924a88830f5438987110e2a2f4c02383cb077a2fa4205802b17022abc1f191e7071d102e27f8475056206dc01680df08161d543e487dc862f0f442d783c5173505760768a1c80fb00ec38987110b6a16bc1ea84b300f9041e01d87130e221c545e985b50b5e0f2c1e282ed099a2d043218bba80fb13345dd404390261d4a01ec2b108ea036a01dc5c70c7a1c4c388871517a61c5c38383d10b5e0f1401d803d24b6010c0c38a1d020e261419184ff0d2e210c422874f00fa2d6c2f3407d8366008402387130e220f3c1e2891d009e0ac423a821900f9041e01d85c70fb1010e01d85c70e261c4402187d91309010e033803b004218f438987110e2a2f4c0238707036a0c8c27f8697108621143a7804324ba2472021c7150076496c2e387170096179a01ec03b0042171c31e87130e221c545e980470e2e1c1c1e885af078a002c003825f030e28740d98043170217b423884fb008200f44c2891d06460ac434b8843108a1d3c06f806912b22bc2021c7130e220f142d783d1000e061c50e81b30012008431e871517a6011c38383cf008600fc4c2891d064613fc15884750d2e210c422874f00fb037c034827515e100ee2e387130e2a0f442da85af079e0f2c0a0810700fa00ec925815d001a087431783070cbe048c0c1c4e3098905763888713130a0f442da85af078a483c0c18a1d01da2eec26284e3000a2c24090407d8e261c4438a8bd307a20f2c2da8141130a13fc191863d0e0e1a5c42488130eda06d408380fb0272496c4218845101a210442e87eb0b7216bc1e783c507aa156c0ae807d07c62e9c220818701d2287448e80eb005601ac5a08aaf062e0e3a220c04708da1c4c388870707a216bc2d383c500ce483c0c18a1d0aba167c22085431796147c2918ccc80fb1c4c388925b02ba0f441e585b5028226142e385af078a2eec1fb80ed143a061c03e872c82bb0f9c221410782ba496c38987110e2a2f4c31e83d1079616d40a0898506461c1c27f8697108621143e0880d036a171c02383cf00761044925800d04be087431784f70cbe11bc339810716ba0b1c0f78b7b16460a941c483b306ca0d8c50e808915e119ce02387130e221c1c1fc849117622f2c23385730b3e15542a88a1d01162e9a0aed25b0e261c4438a8bd30c7a0f441e585b502822614191870709fe1a5c4218845101a06d42e380470b5e0f1401d841102ba0fe45d884670c5e197c2628491179600142b9805b0b3e060c2aa8a1c82bb00ec2dc85a70802001402c8460816b18a4024c5c70b8900ee3b58049016a1c442dc85af07a20f3c1e2818702ba1ccc042838f05e60394074819f000a1c44179800b007619cc311c4e302410e3e1c7808482bb1dac311815d016a1cce5d0872d8b9a1c54389862f0cbe0fac002415d87a20f2c2da813d078a16bc0c387110b720f3c04287ad194230fc0ae86730b9a1b640748c070256)))) (q (q (ReplayFast.packedGroup 6 0x49fe93f82fd028204840cf81a108c14986548867d086e414233ec5d30cf9479e23f8626956b017c55a819f02ce1e9c0b7874500ed301e23d8626978b10b45d2d1cf091919f633e8a9104ae10445e88feb15c23a8a41dc5b309d519f691c8c0f152210441fe8451174a10a48ea87e10fbe1f943f483371076205c8ca872b044a09dc0fb82ef0b921804301861b0da21794348867d0dda479c3644ba5882217249304a918ba62a42591c20b03e52a466078a91164609446038afb174a2dfc214845107fa100c20d8bc51c8a122c254910f0c560c1c5dc80171f65301e6078a911646094421e84371da2301c5d28b7f201e016c24584a9221e18ac1838bb91f66001400b80071c894a2600d8bb8a50f005477e528582ce06ec0bd85bca50712a424552818c56012293fc1f5024608340a04bcf8a522f3a93ed1cf08592c8e93e84cf04a22c8c200527d89aa094421b8fb3180e2cfc807527b8c720c1c2e285db03e949e635085e69523303c548825108220ff4591c45116452a466079239152149de3fc848a952310bc2e4825108220fbc5d28a90981f175c60785d324eb424421b9271a4e22da2939c7470fa911c61c4878f0f96205c0e581c707ba18041b08319054211c43e15271899e10041ff926f88a2100c935d1810851303e2eb8c0ea4d31cac11252678016104c1fa526586461f1a931c40d07f91b2e20883fc8d931b2c2e186c8a4c310bc21e83f3001e3a8a92ec5c9085e10f427d83f3001e373a92dc1fd038d496624e9195091549562e98f98a4a7002c8f8524f88960fba607cc0f23c7174c81e4c0fa47209442e985c908220ff422891e30f2a207492086010c36303c2f45241885e10f41f9800f1d6548e626792228f171e2c1d952358c724782911c41107fd48861f985010ad216f290fc5e90bca486e19992018a0a1a828f3c515091d478e8be9197085210bc54883eea3c317242e251dd8f9600028e5c33705de0b5a8dfc515085546e613c8224a36f133c2008451085a10a4294843d086e403c4108ed0a34f07e40fa518f802a1ca28c1c7a7044945d61d083d2a2b304ac00b8cfd82261d9c3914cd1802a1c92662c7290fd210a21a9c34505a90d261a4835307a532d619b82268407080c0f94ca1874606b263fc43707b930de0698074985710dc25383e0981f07e40e34c078a522e9457d8bdf90262f562168bd3899e11442004bd18a520ff41ff8451099e2f3e21691cf10252cbe597845107fa100c5e2c3dd0f9e1f548b18bc18f2e2bc25ddc52923a2204a5dcc71f0002458c3c78bb1844e2ebe0e58815866e20525d2c7f70fe6458c3c78af097430ff43fb84510fc610b25cdc0170e492e068cb879496ff07dc0fa827703f21c825bdc27704492de62018b7788a20ff2390c72104492da6253883c96cf0054069871f0e8601d25aec7950f4e2bc25adc30703ed2d0631c830705ad2cfe1839236965f094421b8b2395f610a258ec7cf101a180a57dc7df0fd21e3c3958af1838e0894576c1f904ee07ca570c05b231d1e36315878c958f129424545fd8da2186c2fe4ab5853a210c13b83370451219e174884e90bb174400883f6909f18e41ac82d4908b00440f0483d8916466c1f048358c5646da414c43d08512086006920e90371454228842c902b0b6416a48138a52123a408c61710511cd610f8734900f155440841978e16065a12cc00b04b1147e385851e8fb70cb48ee46978e1a1a5a34ac70d0d2905e60d981788def1c2437b46f98e121be206cc1b701b11a4e386869281bf06dc06f40db836e036a09cc1b502711b6e38586da8dbf1c2c36f46dd8e161b723ddc8130fb51e2e409878a8e531eec39447778f761dda3afc7bb0ebd1d1e3dd87468e7f1eec39f4775900e1dd23aec8070eb91d1640387448faf21143eb480390ba200a400c8671001203e41088348ee720843b9475b90421d6a406c83d10351d0e41e87428e77213c39d459f902a167a405c80f0b3d2026406859e8f8b202c2cf47199012167a1d9c7c50765000638c80008e531ca4000471d8e3a00020ccc1b10331066e0d8819a81bb06dc06e419d836206723a8c7110ea1045e00881168e5b0ddc396403d836e00f2559c32d24452abe00691b881d306fc07440e7837e039a072c1bf01c906060dd8180830b06ec0c241ad837206b20d4c1b90351189e38b8626955b1c3c8ac4141837a050209ec1bd02791bae38986ea8e0b1c4438246a18e2a1a820d3c1b9034d06ae0dc81aa8e071c4438147018e221c0237fc7110dfd1ba638986e88dcf1c4c37346e58e261b9203ec1bd00f91f060ff83b30f821e76422879c95571b4436647c78766167c90087c69523127424547bd87660cfc3dc87bc94ff1ef41d947c987661f243e34a1d833e0322421c19f24690a7602f8842852f0a5c1dc829c8f67219c3d94a1983de179a18bc061062d26fe2f889be8fcf1abc8e587e68e471c8c0004a17851a07da506c061019d281606980ae937f1c4c3888639137d0f461e885b9079e039c00380e490a7208442949f18e2e1c4c4e5cb0d0bee2c424dfc3570d8d261638b8713008e2f1c3538b7093031bbc35749598bea021248cc52d0859243e5ef923892132ebc587860d1755236e262865e91b30c1c09348d18d5e46f4247485b833e049a3d4c7a90d5e1eec42b4843833e033a420c713010a) (ReplayFast.packedGroup 6 0x133c8eb91d325573cb46f38f0304124aac0fa45398b9618dc2e292e90a72474e2e58637000a01646208c431d660b5417082d70412494c97191d28a7314e46f392b31e054ba62e586370b8a027429c91d6a5cb172c10c841b257207741fe82bf180d14e69168ca909c614e41ff841508c1475e8eb928d1bf5201697780a9156a175c10f92e90c6e121c351917525ca3fec402853f09321f3c24e92aca5d3172c1048b5124a607d40ee92e903bd4bbe05492e71569201640687e322c6095c21e8429100a10aa975c25725d54bb62e581e1048e4bae94c8226900b15cc11286030c02154c15284670a5e18844168804a5d30e841be82b3064a0a641e9922b19a945d62e58d6d212208240ee917503bd4b9e2e586cb244610442c5811707e612e423b844b2517469423052418b9610bc21b924104122d440ee81df251645d2920c4372122104492052e59ff6483c75952e3856607728e9c35323a54b862e585c4a31f463c3ea52df8a7e498296dc20505ee07d2946c01b013549763918773029d48860d480ce956b02a492e8ab524424a32951c37d05660f4a910c5cb04124b6c6ce8d99043e488495190fea5b7091c12b81dd001a3b8a951c43725b54886929820903ea0e842e58011244207741598298a49710dc8ebc015013546de36786c70aca4a8a61dcc3b18720f4a666cccd19960f4a55ad25d0bae02a48eb924b001a46dc12b8225156a1e9c1049245185642428dbced1086e30ac5b487cf0fc646da55ac0a92496002400691d7044a1e9c8be9197236e2ad493ac43725312ad64099091201e3b4472281f5087a2d9c177848f08523d1c8ac851508a22ad47d9524ba3ae492c1049274a497475c2e5924b03ba077c12382250f4e4914615917586fa35ac848925303ea0acc1929174a5bb468411252c1887a10dc7554c0fa5821f3c3f1842908a2303c20052dba53208921a9c63905ca0d4a96cc0010f964ab296bc2bf0c4d4b568ff8696a37746ec29752d38dae154c3e352d185de0b42910c5cb00221b2c911841108ba117c9108116a59f15a422552cd88f60ff292cc0190e51475e008922323ae104426787e524b2045a965c7e308554b2617482d2a58f4774615527f82de01da92ec2770152494c2eb90a724ba175c93f9091086e10a42288401099e2da2962c00d22b54b0e25992aca4ff1f7c3e58c2b24fd4b061ec840307fe303e2678c0ea57f095c03a52b98b96086420d85e8a56f122c957c40324d3133c1ff525d815200442e885d7020e1b2c91191d70822133c2c587e5022e0fcc8ca849d0a0215a423b848b1a3a16f2929c20903e533fe23b846096ef49a43f4467b88222dda054c5d30151071621192528153071433d80a90cd6340467f92af20a210dc92e92b90b7e4adc70b841b041e0ff40f992bd8bd24aee15c8c06a56f127467f8d0125264adc7c452b999fe3404957925d093a4a4c7c490510c6e4a0495c8e170836083c1fe83ff03e607d42c5849107421c1436786c506f615ac37552b9886e4ade00b8d24a4bb33fc68092931f122bec92e84150fd20ff422e8f1d256b006c394529389c648b41ff847925254abe2e49223082213641fe92b5097212f4957847b0bd2179410686a0a56b2bec23b83eea567005c38f52ad886e0f82952c27704514a4e1ff9261082e4a3a5e0c01701371c7c54887e32525025e04d8003012d2bee31b8499092e136494741c58cf602a433582510c6e0714956849d15f62dfc5e082ef25660ff41ff8451099e138c03e84291f6610f48ac8ed1254a3912959cd6d1ad6106c20a84171c8a4a3c93084cf09c64ac68ac8fb29783094421b83e125322f043ea52afa51e16f426f9260a55b094457d925d8c6e125c24c84d90a2a10ac216843708a235ac6b683fd082a4a3a0e2c2510b92488c20884cf09b2138c1fe8451038a10bc21e925d07e6003c5bf8e8b25570bbc8ac52a98b1a1c12953c6cd0d8e0e943a852a5841e001c02a52a387021baa597c32b0d4119ee054867b165e41928ebc5c90822475c1fe4b2f84a24a8c87f8437165d4a8e128866b244610442e483fd08a2162c57d8b7f08520c1c21784eb0a020fba950c79122c6089a94fc41307fd02a62eb80a8a53b18dc20a8417251e498424c84df097616f294dc5c9251710441f940a9815240f2694c51509321274692d1dd07c102a694585d7086e02a4238d2970f2902a621b929904a2071c11282a1044e0e240e58361063210dc6928d2914fe11c43d987df050610a40548000a5331e9c94bd24522fa4a561ee929396f210a2334c66910154a46007800b1b9d4a3e29985390b794a2e94582510cf64a3431b84d924fe19ac2e4841107fa11440e285d7248107162e484290fbe1e3c40b86030c021b4430d85e90bca07e419981c50d420b6425e8666a51b175c85351d788a2475c1f9528ba44649fe2eb9090a4f712f424b52618c6e126a33ec20d03e519ee33d926116d219f27f1c7cb07b9303e24587f70fe61f8c3e5842916f20f62548d1dd07b919f62e9867d1522414217ec20d05fa07d25aac0170e4519ee607926109aa133c33e8a9108020ffc228840308521f7c3e5867b0cea3f8c945852924f62d0418386c30d7a2d527f1c4cf0802114421487df0f960ffc20184d5251649fc63f8fe2a51731fc7c1527f87fe105c20d840108f249fa930c5d324c1)) (q (ReplayFast.packedGroup 6 0x32645c88d9d081620bc25284c3171d075e2e583e507fa11445d485c90b8e07e42e085bf0e261c441e783cb048e075c10e85ff1b6a34046b681c7086e1e543c8917d101a109c30185150da62ae20ebc3c5079e09d400381d68bff16e42d785c9088a171c0fc93430bfe2efc6b745ff8b961724609931507960f141e783bd23e6071c3c8880d0b7216bc22291b1160a17fc5d5c6d317564dac6bb4c138b7216bc2e48445177f10dc5824b838b7216bc2e484450b96171c1e583c505da2e0a582c0850e2e4c543028b049753348c6d5482f8c8218fc4174b93810a1c5c3028ad097231c543898ba30bee2b4a5c1c7170e2a1c4c5cf8b9d0c822cb2554c3fd08c24d0c030824092b336b41288d5287d314a424643e59726256401d860512b20fa42e087170e2a1c4c3888bad07ca4da434343e58e261c5c4ac83e9175a4c8c38b871307ca2e7c2e487130e2a1c5c5e6803b140617b433783f9177d0f962dc85af07c925661f493230b962e4c2e087170e2a16e42d785c9088a36342e385ed08364dcc0238ba917562e745548b8307f22e443378d091b7e304c36981fd1b8a256469893371ab12eae2e98a0297531c5c38a87110b6a16bc343840b07f2130c5d58b83175210dc31f8d6ea6e716e42d784450bea18140424d8da6464dcc9b58d8d0da6171c6c253739726174c6c45337a68607ca4acc5bf0b824c5499b43e98b9216e42d7844526462e4c9b9895907d14dce308803a92b3182c4ac43e98c22011a1f2c44507da0f941f491f0a6e3100c1ef532397264d646be85c10e2e1c5438886870816133c6ca93231b66149c24787f30f9617242e385ed1ad236b4201936f894a0f7a991c5bf26454dae2df840b264545fe8bf842a972717246b687170e2a17b42018d811b5610dc1ee87d1232a171c6da85b90b5e11142e08b93099e4dac9b6c66b158e36729b5c5c10b921c5c38a85b90b5e11146c08dab1ada10dc04285c71b6a172c2df87130e220f3c1e28db9193219b46958ba3173a07cc36985f71b7a2b4c363822b04e12e4e04287150e221a1c6dc866d0cea2e4a9b4c3f90bd94d9e6d782511a112c6e01d87170e262c6c58853658baa347a9b1c80d0c0117fe30285fe95d718145755361808e17d401d476f8316006c0a9876f0229348e9ac84f70baa348a9afc6ef11a14d7627b9358a6b71e3c0e553598ba636ba1e8c5af079e0f1400683d1243a09c404b535784a22d129aac6a514c54d4e2fc85f716c94d4698a89f0a69f16e42d7934d820e11123d7c5b90b5e0f3c1e2827308961ebc4f8934d188609f4617534d887a095c3b68d508fbb0f3c1e2827308b235443ee88c7014a2ac26cecdb9081636725f4cc1f22b22fa29a5c5fb04494c8e31c87130e2216bc2d39322a693099c00681dca68f10bc36c8cc89a170f3c1e583c5077a36cc68582511ab94d161e783c5058e00140f0923b80b209ca676c63109d5309e91d934519da095c613534584a2096c61753438b72169c1468460a68316bc1e2805900be061299fc5b90b4e030c230533580124cd299ecdc523923562664cd8d086e35da41fc83f1991035e06b859ea677133c2474d179a2e1e8c6bb53378e261c4499b5339a32610a299bc6c50d8e145419b919e95fb2bf46de5335840e0772999c01923414cc616f81c8a65f1ff4941532da61635bc995c4b309523592994c5af0b4e12442a0532785de4c9616c82d2a6471b1c36283590a852dde5bb8428a6431f2c1ef5249a4920f72696c5d51a591ea63d482289a3f13dc68f531fa55e122269ac43916d12bf62ea8b511a692b7698f8004930b1c4c4c2860d15ba2bf298fc1d505a94c762dc83cf01ca0f44907531b807e03a298cc467162f49443e24add8c1a2c5a484cadd0e2e1c543888908a62f149c2474b1b8c162c6a98ac6130c12011a989c06306b60912988c5d51a614c3e2ea8d16962f1a9c58b530d820e35da985c4b3094e3682984c4030bc94c1e1aa8244964313ac59247359aba1cd464147eb8e2e1c443f54b19a2c608a256ec7b70e2e1c543888b190c162c8256cc60b16092ae63628dbc8fd72b643f58ab895b31edc38b871115b2183456e53058ac2151a981c01107e54c062df841707fe14142f252ff841a07d297eca75028a280214bc29705320ad40fa52fb874e06aa026c04d0662050297cc5090a020fea633cc6518ce16f297bc01925eb007c6fa52f38c6e14fc24c52f1819e0324977c2b701d14bb620183fea5d713548ac52e98e8e1fa2973c62b25914b8e08f850702814aae2e98538a4831b6c8e9d25124192ad626a848a8a7302a429c80110012003455a85d7248210dc94c91d304ae089413b92531a56349c713929317823e62920ced11c8a35b48488d6b04ae494c94982771f66089400b91a0a3af10dc1f0842b093a145424c51d39882310c6e7929317823a2a8bad1a1044d14e62eb8539156a02a42e586370b8a4b9c972924122ea4bb497591d30d8632a4163800524c2475c26792ab00b23acc8f6c20903e9474e94c822904ee494c6938d2b2526474c8eb8f2c900b01dc3a1871e8a7320140a192ef066e02a455a85cb0c6e171433585d722ea4904972853900ce095c94c822504ee494c6938d2b1c4e0d4c16a82e105ae4a4c0c0813b06263e648f681710256248229cd2e5248245d419b85390fc610a42288401245a) (q (ReplayFast.packedGroup 6 0x50c5d4803b1756074438b87150b7216bc1e783c509e2112c19f863f0db62184155817901da03c421e8969129a17dc936893c867f03ec2d383bd035206b427885b90b5e112c5d581d10b6a0cfc3bf922b0022097c1f284cd165626160758964908f1904595477f867e074438b87150efe03ec2d383bd035248ac0d6477f83a6179a19fc0fb0b4e0ef40d481ad00be13c42dc85af0896157c0a18197175200ec5d583cf078a09d428c86db10b221843dc82ab02f210f42ff82d9000a1dfc1ac89bf184e2b0c1c6833e8eff2eac5d4843d0076343412d81cb127a1e540959245182e0f840058d768bff07442ff810704bd17fe01d884f1b81146638b83cb078a18f432082ed0a322af42fd8b2c8a3317d42fb8aba89e3157c07d85a7077a06a40a1803b00ce05e415588610db618f431f864101f6169c1de81a9035a017c5d487170b6a16bc1e583c509e20014007800d099a0bb459585f5166113c62dc85af09874694222442782f200f4398877e832f16e42d78ba9269a2b8a042c12d0f8d011e38987110a7e0d64364403b97561c5c2dc85af0b4e1a8c0838445108e109c01d80850dde36bc205854115ca365201dc427108e1a8c2d785a70076011c2a0403b9756109c423803b0a4e3654023c40b26b100ee213884726ba2eac08383e5084e35a42188439108e074438b87150bca106c2f386a30e220f3c1e5821d038200342788daf0dde011c01d819722e22b9c2618267156618ec66482d489e3109c20591710985109e42385b90b5e041c22281d10e2e1c542f2841b079e0f2c2f386a31756169c1de8ae30dde17fc10e842714060f94205800d0a82340c2938adf04ce0a546648984884f17fc42385b90b5e041c2228ae30dde1a8c2d384f1084e1504205931089e317fc42385b90b5e041c2228ae30de61bc40e887170e2a17945d587130e0e0f3c1de85190a5a1a945cf8ba30c1a18743058b07170e0a6c06283f9013a29d45ca81b1033613c406b442795c61c5c1e783bd172e109c3068295160517fe42385b90b5e041c2228ae30dde1c5c3518bab0b4e2d442ff8d0919e2102c21b854119f22b962938605172d2b8e9b080848bff2d442dc85af020e11140e887170e2a179420185e703f21a8c2d383cf078a2ed42ff827115be15042058a031ae64d5c6ac4adf8e2e1c4c56f8acf15ca17d457145ff976a211c2dc85af020e11145d9842709ee280a213c717010a109c2ff8b97045618345814bb5908e16e42d78107088a1c5c5d587130a4e2edc2058d0317692ede42385b90b5e041c22287170e26280c5dac0850d4a18145cf4bb38b5e041c0e887170e2a179420185e703f21a8c2d385410816280c6b983dd0faa1e5c0e4933105b2497c6df4adf848e1c5c3898c87084d211e2dc85af020e11140e887170e2a179420185e703f21a8c5d585a71b56211c56f8bb3086e34046ce8b45090e149c1238541084d2ece0838d6c95bf041c6b687151b5616e42d78107088a2eac3898437010a32b42dc85af020e11145d58dab086e021438a871703a2179c2f28847080607e46808b450bee19b45ce48479756041c0e887170e2a179420d85e703f2100c2dc85af088a36ac5a891710e2e1c543898db51ada303469586d3086e006463f8b9f17461f3439d8039006e175c19184ff08ea0ac434a8621105a211a261c1c11756365429385af0d46169c2a081071ad216e422287170e261c442da8dad098612945c48bb7176a2ecc21c843107ca1a9c0cb800d16d62b7c1338cc89a07365421b8d6499eb10b4228933b080133261e283bd241e0d72656c66d17452c4619d8228961b1c5c3898b1116ee17d45864c999b5e095c6254c3fa48a0f7a5d5cd811756174c27b8d88943b017c50e4c138be24c4a5d5cbab1a35022e2dc85af0116112a5dfcb75028a28525d5c5d51b012e2e031816c970709445dc4aeb8a5a0cec8cf4aa9999236ca4accb911739210669d8d4b0e2e1c4c2da85af1a8e13142538acd0f032e3c2fb8b8a8bff1c4c0428b990d4e21022edc1471455109e38b87130f010f961e783cb078a0ef4213843d186610dc21341d187ca176c0e844279ad210e461f41d7860e047a0e8c3e503f2075c6c085ff048e07442138cf48bff17fc0eb8d810b7e16e42d38aa90baa346a2ffc5cb03ae17fc6a0482f8b72169c1e783bd08c20a643f545ff83ae35f467a82511b020f940fc84278b92171c6b08d85038e1e548cb83ff099e174c6c4840b158e4d920ebc3e503f216e42d785c90b8e172c2228ba903ae109c1e283cf04e21c543898db51a0235b46a8843704a22b544178ad2884f172c0eb8ba90b8e0f940fc8427086e0ff422885ff1a0625640e38429157345f43ca45ff886e172c1e283cf04e216e42d785c9088a2e4c2dc85a708c216bc2e48445010a172c1e283cf04e20f942e087150e261c441de8c2700b22e0c3068b910bee46cc14a80c5017a07bc53a8097012a1a245a5890f0ce2047c4b680ff1959109e2e583c5079e075c1388ba90b7216bc2e484450b8e0f2c1de91f31a7609445c9936107960f141e783bd23e609446b787170e262eac57541d7975217242df85b90b4e0ff4230806103ae09041468427261e171c69685b90b5e17242228437010a18145c144278b960f942dc85af0b9211142e381f90e2616d46da8d011ada34ac21b8b830bae) (ReplayFast.packedGroup 6 0x102c4a689bf098609c490e896d137a239436182c715be176c4b4867126ce4cf24b4c7170e2625a24decbab175225fe21b8a03015234ea4b6cbab175233040548ce091b7074438a87130b6a16bc46d4969969617dc5a4494d807613c21f3c5b50b5e0ffc24b83e7099905560aa80049287074438b87151432033a496c66d1ab120be0e887dd8c6e47223d7c631239119be0838aa882b327f4538814516c1055e29f816682ab03ec0cb804702ae05640aa85ff00be4c743b7866f0ed70f3c1e28273175216e42d383bd08c20a643b58c1b18f620bc12b8c628ed716e42d7844b17522eac3ee87ae8cdf0f3c1e282730b7216bc2258ba91756169c1de843d1836118414c87af0f6e1f622ffc3cf078a1dbc13985b90b5e112c5d48bab0e261c442d385ff0d92150c205876b11ca10f4625866f1259239638b87130f6223949a98b6291cb1c5c38992fd0bee29cc0a289fe8f632b0c4da814514551dae20582aa8bff1dbc03287a3079e0f1413985b90b5e112c5d58ba903a216d42d383bd066e18e42e286c315be239426785ff052a4cfc27b84eb0ed63304670857d184619c40548257268a2afa3b5c487079e0f1413985b90b5e112c3b5892d0bb51dae1e783c504e616e42d7844b17522eac38b8713121e1dac2fd85f9084a2eb23b5c7170e261dac539814713fd17fe1e783c504e62ea42dc85af08962b7c19b8bab0bfe1ec4294840b1a3d1ec61e783c504e62ea42dc85af08962b7c5d581d107960ef43d88c2f1a2610f40fb85db268a309a3d8c4cf079e0f1413985b90b5e112c0e8892d0bb6309c3d8934503ed24b62dc85af08962ea45d581d1087a0f9462586d90ce22fa22edc5db136917fe2dc85af08962ea45d58cc119b215f461182570bfe4752472c3cf078a09cc5d485b90b5e112c56f8bab0e2a1c4420092610d0e11443c18529198215f4611885984ae47523c1cbab175236949558d468edf07442dc85b50b4e472403086370c622c820aac5b90b5e112c5d4803b17561c5c38985a702aa33942a387bf0ede0184641818b132a29c45398a75029217dc529823114551dbe01d8c4f17561efc2d785a70a8e33942dc844b17520f3c1e283bd04e635741ae8adf04ae1cd40a58ac28e6b262451681491451056602e805900b62eac5d487350ede056442c476f8e6a1e8c2dc85a708c2100426780fb17561c5438987110b6a16bc243854309d61b243188689066e0bbc27b8cbd18ba14a43b747358b72169c230803b0e6a2eaa0acc05b0f4601641e783bd00ba0a642dc85a708c2016c023819717522eac0ac824711ca18443c1815b03161d54660860d1619056e5a88c5c82b30f3c1de82990b72169c2308ba90b5e1fac0ac934d0f6d05661e783bd053216e42d3846126a22ea20abc5af078a055c002815902b648723dbc7b7156e17fa487cbab10b22ea20acc7130e2216bc1e286c902b2487242ccd9d0a7235422ffc7170f6e2b6228cc3cf077a0a642dc85a708c22ea45d58c571982336422c827d13e21faa155c66d19c1055e2d783c5243a011c0028155975200ec5d585b90b5e0f3c1e2806300b6017c6ae8273089603943df8c4f1906022e12b8a2b118e022605180a116ed011e07d87130e22169c1de81ad0352017c044804702aa055c364800500761c4c2d783c50116243c1558aa912da061c0958007182d0aae2d783c5001e061a023c107008d03860708050808f0aac07d85a7077a06a40d6805f000a16e42d78445011203ec5d4803b0e2616d41e58047155235dc09e896d01da04ac1f08c170f9e001c004880d189e343412d860286e317c41ad8242808f16d41e580fb027a16e42d784450112169c1de81a90e260dc4023896c8987074438a87130b6a16bc1e583c50bfe0bb2023c7130b6a16bc0768047171d0dc62da83cb01f604f45d48bab0e2e1c4c1e783c5086e0f94006800717fe04ac4bf85f912860cfe4df82708557022407d85a7077a06a40d6805f17522eac38985b90b6a16bc1e58107088a280421b83e5000a04f4003892d02562ffa044c0fb0b4e0ef40d481ad00be065c5d4871705560db41b88373067e001404484c30a3246b44da85f51379146601d83cf078a216428c8aa902d626d44e881d506aa09c242cc1d10e2a1c4c2da85af0bff18ac023865e855703ec2d383bd035206b40cb81d10e2a1c4c2da85af0556130c19f80890bfe18ac32f8107008f011c26245ff8c7a14640838143007616d42d78aa91aee27f42ba85530db62164400852f090e131425389f88a3300ec0e887150e2616bc2d385410816156c3168dc51552197c337932913f5022607d85a7077a06b40d4805f000a130c5d4803b0e2e1c4c38885af078a243c0aa8157030e1b248d2800701122aa460b812b12d217dc49e433f81f6169c1de81a90e261c4419f851902aa055c3644519867e03ec2d383bd035a06a402f800509860f2c1e28519093a18fc979930b1ade004417685fe8a332eac28c83cb078a1dfe176884e898716e42d784c308951466006801123160f944fc433f8076065c19f840b09e319b46e2433f80763704320863f175203ec2d383bd035206b402f80050b5e150419f87a709e205ac04585af078a061c00680890a3113c65d4803b066e0d546ae822704ae342c0068c4e867f1d7407c42ab81f616d41e5813d0abe03ec2d383bd0352))))) (q (q (q (ReplayFast.packedGroup 6 0x36e2d785a70116150c0328079001a003c5d48bab079e0f1441f8d030a520cfc56f408b80ca01e4007800d0986213a03cc06503a21c5c38a83cf078a01e413a81cf0bcd01e603280791752036c0458257137e056a0c2c7170e2a25620adcc2700222102045cba915c61c5c38a8ad315a2022c0c2815b0f0506160e891c90c6219b46d2408b97521c545698ae300ca000c5d581d1011647242f882430c620d6c3608adf0a520aaa045cba90e2e2b4438a8ad315c6056c4968ba915c62eac38b81970115056e0238bab0c6225bc65289d11921036e032807917522b8c5d58717079e0f2c1e283bd1876036c617815b032e310a0adc3bd079e0f2c1e28c3b0e2e1c4c2da85af184e004461984c5094e1e0206dc06500062ea45d581d1239217c4121835b0d820e5461140799756041c1f2406581b64d3c03c8ba9175607442d785a7079e0f2c1e283bd000a019402c805f04e6056c21e857d07ca1b640c2854318760e562948ade830b16d41e584e3245a03040a0812082b7074406d800500ca017c31c85c5079e0f1402c827326822ea49a78ae300f22eac38b815b245a32a406086c311ca308c66c8cc104ae065a0adc07901b60014032805f0c7225bc1e783c500b209cc5d4934f15c62eac38b85af0b4e150c56f9161030a065c12b815a832f274456841859a8e14a4660415b97562ea461792ab189504fe12b822480cb001406d934f00f22ea42dc85a7079e0ef42308299027e1e8c032815b15c618343058aff0bea2c6a09fc3cf077a0a645d48bab078a483c98e82730ed610f455b87d9185e09f460d406580f20f3c1de80db05324d3c1e287a3027e09c4032815b96b634aa032c065077a169c1e782990b7211845d48ae30c221d540ad413f8b5e01e42dc85a708c248b42a1840109d2036c5d4934f17562b7c28c85290f05036e5d4934f15c61c5c38987110b7216bc2d3882f000a018403185430d9208c411b8adf22c211843db87eb0eda17ec2fc8bac81174aac6dc407981164d3c03c408b808e2ea45d58437020e325203cc047000a1dbc6528c91175616e42d383cf077a01e402c8c5308c20a6422c827d15fd01e65d48ae30b4e0ef4002876f00f206a438b87150b5e0f3c1e28273030a17fc4ac4079808e32445d48bab0b7216bc2d383cf078a0ef402d805f0896307c13981ad263a314c21e808a808f2ea438b87150e260f3c1e280fb008e065c06d8679027e2f0c5e6877f0bf22bbc1398271001a0014023813f0e2a1c4c1ca8a9301f619e406d8bc30efe0f3c1e28ba9032e1c5c5e685f915de09cc1de805900f225ac14c891b18f6028458f439581f619e406d87130e2a011c09f8bc30efe0f3c1e28ba9032e1c5c5e685f915de09cc138800d1612001209fc67901b62ea40cb804701f61c5c38a83cf078a17d42fd8bbd15d21dfc13892b901f619e438a804701b61c5c0cb8ba90bea2ef43bf83cf078a17ec574827304e207445d58437085e16d41e583bd027e0e540958bff181a4c0c27b896b07f22a3402c890901fe0a544a18b568e0f16041cb92188cf3065c02380fb175200ec0e885b507964d1c09f8c1702560e5638b87150e260e5206dc197008e03ec5d4803b03a21c5c38a87130b6a0f2c06d9347027e305c095839592fa17d44c140db832e036c26a8bab072a041c68143959752065c2678401008e1c5438985b90b4e0f3c1e2882f08c20e542fa85f915de09c4268d2c504e50e565d4819726c2036c33c866b008e03ec38b87150e260f3c1e583c5077a2f345ab85fb06262ba45a8827081b7133c0cb8ba90076036c26883950816041c50143959b5227c46d240db8076133c4ff84011752065c9b0857b175610ec21e8433008e1c5438987070b72169c3f7880b10d21cc437b83ad072e0e54230809d01b6245c2fa8b1f017a246a48bc7170e2a2a3405d891693ff2f8c5f089f18e2a1c44901490f890e20bc48741978b7216bc9a681968eff07442da85a70efd25ae02380fb03a216e42da85a7079e0ef4230840112120a643bfc82f19da472227bc5a7077a46940d64197808e2ea438b871515c62e740cb8b850c161c5402380fb0b6a0f2c0e8877f0db204fc4b5812b1819065e38a80470efe2ea438b8b9d17220f3c1e284f7137e065c13949d18c1618345bb477f808e1c5c38a8b9d17522b8c3bf86051ad91dfe02387170e2a13dc4df81d10bca2ea457187170e2a2e743898ba30bee100c5d587130e224a641ee87cf0fc6181421585150d9232d46a844f7808e2ea401d87170e2a16e42d78107088a2b8c5ce86051b7913c65aa8767021d065e2dc85a72515011e083804682ab2ea401d8c4f04b63432023c155008e065c5d4803b17561c5438883cb078a236c278840b09ee18d434384cf13a227c421b83e51a2e00343bf49f189e213dc0cb804711b6102c31a87110e2a1a1c26789d1137e0f3c1de82950b7216bc22289f1160a35b24f8c1d10e2e1c544f889fba6120f724f8c7110e2a1a1c26787d1232a2c149b68db493a300ec6e08d77155236a44b6c4a5107913c60cb8155007625b427849bd8b020e5c3e3496d975626fc31c896d07ca00344de496d8b7216bc22289698cda253601d81d1079e0f1499e8db9129a00341398c99172525361e783c504e24d9c5c948db8b7216bc2228ba9007607441e783c522e218bc12f85c511b6) (ReplayFast.packedGroup 6 0x16dc2d8822c969306f40dc8933000606ec0b38963028e3082553c84d037e06f402b8be70ed6004c2db81b90b6203b4075812b183a04845a4802b0307060c5534b498b6e06fc2d888f711be0ba42664a9f837e06f454f89550056238a59ac76b186216dc0dc85b1037a0bbc08f8c1d05e204ac624863505a60ba4598c4cd188a12cc4af484d985216a41e481b907860eec0de884d05de047c60e82f1189218d416982d703a60bb405a86990d122ca635e8702909b07e400181bf037206f4594887b12662134596c2770142031c60c484d8ed630c41e483c3079a0eec4268be70012479459681ed003e175c60e83ff09d23122596c79b0f3249143c783df01e20722426c019007221340f64b2983f21dac61885b7079206e41e185b1079a0eec0de80ed01d601948f2800903a62f9c594812b098a188c60e4b2181da122a4e7c0210ed630c41e481bf03760f340de8895124e008c01589ab161209dc58d82ef03de087461481d303da273c3cd80ef187d2c6e0de81bb124e06e44c9811f13b603fc60e4b09837606e44c981bf112a000c0638b2113851dae3b581f916111dae005800f17ce2c6c095876a9643028460c476b837a06e40078c1d023e1dac1858b1f8bae312258dc00b001e2f9c00883c9079a06f449c821d03ae307458bc017245d2c3639d871c96130f342dd85c90c4e17a2583c12b0ed52c16163811e93f711f44fd4b03865a0c940fa40278eba491439280f7004e0f7a57fc52b091d2bf61a1819695f7017c0cf884315df0594574c567030d2b9e20d83fc95cb34641788c9695c70ac423a862095bf0c8c27f8139188e037256cc431086a2022569c52b09192afe2e181f703ea0b4c16b839b056a0cb41738196957b142428083fe957715242a3858509be1002136c5a10b5a1182135c26b04da065a55bc48b1567466c1ef4aa9874a163434287048afb15f4200430d861a07da549c75f0fa92a360fa83a1064a00ea53ac5d103bd28b619481f494531b9437585a10aca1c143674a198aca1ba2501c1d303e527fe104832b03e90f9613383e492d3172c3d743e58482090c1f2896893f70adc05e80e493e3129438849d78a1e142c08b49bf8d921b3c31586ea936716441d287009307163c97d4969801a099c9a4892d12d207824bfc527178925f6031824292df2c5c36d496b80124b924b4c375056a065a4acc56f030d254e3e683de929b15b40c3494383c20cb40ee4215801208540ef492d84ce00349a4832d03c1246e3bb87e8921f0024103890e922f15a40e8490f83ba0df40ef444d89d2048a224c44d0b5a1122484c5910e051cfe39f87d491cb138434748db8b221c12462c0a10065211e09580389083149c3f547d98fb20c5a41fc20f03e520be35f855a9057116421647eb885a1f6e8e7848e8f7f07cc3df82448fb307cc3dfc24107321ede19382ba8f47091415d824086ef0e8c08e858f03590aee15d8377032d1e0e25983de8f0308242f5477f891a1dbe3af87fc8edb32245f78715837e06f438a476b9852075c60e475582e232e238ac0090e29075e0dc81bd03ad1c5e0dc81bb06aa059238ac207009d1c4e0df81b90d811c4634983e08d830a340634693a336123233cc1bf0372031a337c63b092d17fe2c781a68bf718e416a45f9886e10a22dec2e905a116e631c82d28b6b1a0c59744918a02124427545af86fa0ddc16a459d8b32166c2ce86a7071a49022d3c31d0c821a4a2adc58d0ab515f606680cb0b1e04741d1805f0351156e1d286850e011466011807289ef144c19a81408987130c035806f1189130e4d9806d11290b1616280e888834a04375440b89d210021f3c5cb03b50f9602e82410736090a1e9c01b0e921d8c0598bd302290f4610682ff03e900ee01d92a2879f00ec94e43cb80764a4a1e2c03b25090ef601d8afa872b00ec947434980760d2219fc03b08810aae01d87da84bf00ec90a41d1807616f20cbc03b07a506168ee83de82b71e5c0e3415584a22dfa083cbbf1511036e59a895301da275a05dc14713dd026695081ca81172e042464079a47a09c2032c82b07bd00ee2dc85af269a00ea023c63b093500ee032803b0cde011c01d806503a21c5c38a83cf0796179c2f2841b15fa0872023c08b00ca00ec0838d77008e074438b87150b5e0f142f2841b16a201e41238155241e487404c407980ca00ec0e887170e2a179c5a881f9168a3432023c06500764c345d5807903a21c5c38a804708a210a43ef87cb13f5011e023803b00ca32c4200922d099e2da46d4408b83a21c5c38a930880f3019401d8bab1552003c3df406597562ea4032808b00f2102c41780db02b600344bf8065011601e441783c5079e056c006827101b62ea457181d10b5e169c1de8185032e097c26188db243a0f440d48097017648b20cbcba900ca022c03c882f02b6003431b840b008e2eac4a683e709c602a4648415b81b6019404580790c6e20bc2058ba915c62eac1e783c504e60f944b4818481b701940458079105e18dc5d48ae3008e2eac38b91ad001e243c008855b184e0f9c2718c1f192210f40cb408b8b7216bc225800f088901e60328bab03a21c5438985b50b5e169c03c800f001a1314045854301b6056c8bc85b50b5e13149968da119ba14a45c4415b8b6a16bc26287150e260f2c1e2863d26560bb45c788471719)) (q (ReplayFast.packedGroup 6 0x133c55b4af38952129c8294aa788362f42551c34305a92a7e1a082d4953b093c0e34a77836606dc0384a6b823a163c0d444c1897e13040e84a6787fe11e42004a65a33a072a524caff0a5647e2521c6e706f6288e17282d493b7095c21e917e939f005422c91aa9387000c91845198a3203d24d5c4a707be258e3e88961a32a254a4afc2e90c5e199a4adc0090e4d0a3e1478287032d255616a832505ad1ede1cc81e10f6e29da4a9c4a70919252e2708400928f093c8c681cb12731d6c3c94933891a46f4356492785f60b8c16848ff882217242f448fd841217a247dc35902c923e60df81bb078616ec2d883cd088a025c472827091ef0a5406348e5837e06ec006809291c713549af415f8b8e057a46fc4a70e211fee36987fa915b06fc0dc80c8909b1b4c25982df0c951e6666f85d319a91dae6ab863b061223923a6cd190baa35fa311c1b9037a188a32ec6990cc1124e2db85a90b7616c463384a718d908b61e483c3079a0eec61d84a7186104360dc81bd00b6048464240258b6e06fc0dc81bb0b6206f43b5810d001a009444a887b115a03b407588f711be133432a865b0cba18f447e88ff064613fc1b9855f092608b447d814702f24b543be4493837e06e445681bd10f606ec44a812111f204046448c93165a07e42f541838b020e5c0cd40d986e61b6a012c10d0ed603640de81b9126606ec4938007001a000c0df8183092605944ad814517e632cc3a680250032005c04f89391972321462a8799023d124e001800d000e060c0de81b9126606ec493849302ce258c0a38bf319661d3400c80171972075c642474d91c6000407893208927060c0de81b9126606ec49385b70b6221343a682d901e2257c262822d092625844a38939030a042c0128bee928f06f40dc8933079206fc1e681f9043a0b4c0f780c7128e02845f58b1718a11d3619b83c907860f340de894b05da18bc163874d19122fbc4a981f923fa07242e382770f2217148b182390452323a4a9c1bd127207f40fa8c8a8e9b06f44aa81b91266042400087390f1e1d340fc88e303ea339c17889db1a09238e000878f037e06ec54881cb085e091c04b474d807207245fa418397fa33bc0c1874d109a324c00b80010e7200e40fc81fd1a2a07d4177926922b121360de81bb124e06e4090811f045a257c07882c712951d360de81b9126606ec493816512b605146614183837a06e449981bb124e059c4b18147198503660868007001a1dac0dc81bd01b22ff4095802b192604840eb8bfd0256324c2db83c9037616c41e6821d135603b40c140d9800604340068007109a238c3a689cf005604340038bef01b200740eb8bf681b300ac156831f01b21d3c3ce81e903fd1d360868003001a001c42689c301d603b41ef87d50f2e072c1b788e3055a00ac3b585b7037216c44e780fd12a6006c0828a651486292406c8a67099a196c163874d045a18f45358a5124a229a42af86a90db5276e1e483c30c6a0b4c17685c70d3217aa4e1c003021a003400388e3005621340dc81bb1326276c4e181d706162fdc2eb8c1093b72fbc07e89cf837e06ec394800115221f543c7842f07be025c07782470395270e0dd81b9132606f408f89db01fe2fba471c84d079206e40dd83cd037a2cb45a589931356087447181ef023e276c07f8bef00460002473c62f05a5238e0dd81b9132606fc06389c301422fac09581d718a121361e481bf037206ec1e681bd17ea04ac0158c89023e21344c989ab043a07bc06388e3138521360de81b917ea04ac644811f00560f240df83cd01d6213454e8a43043a07bc0638af311c7028462c484d837a06e408f83c903760f340eb82c7043a05945518a23028a32ca086c76b079206fc0dc81bb07860f341dd8c31154e043445689931692288c0758b2d1486074c8f2479983de031a086caa7021a03f460e81bb037e1e645a888948f3306f40dc8aa7021a03f460e811f000606fc04f802318322f9c063805703de30a42ea8c40821b2a9c3b58c31079206fc0dd83c3079a0eec0868b31112a273c5a48be700122c24000410d954e06fc0dd8799112a239c08680eb11c60b1c46f4799954e1dac61883c907860f341dd8a9f16922c1c614884d1636273c1778be703da00243cc8b0996964792583caa716921dac61883c9037e0f0c1e683bb037a2c1c5f3871500ae47945968b0903de2c6a583c1e3160e2a9a5a8c1d710992d2e3e5878f07be03bc0e44b49837e06f40fc802b00ae2f9a553c1bb037a2a9c4934b3588a20322598c003037206ec19b814502ca3082553c84d021a06f44aa8b490b52075c18483ff092206fc0de884d021a255443d81b912662a7c4a381ef00ae1dac618895f096603c45a58012821b21340dc81bd05de047c60e8953234e04324a9c1b9037a04240818932821b06f40dc82ef023e3074553884d0ed630c4086820703a62f9c095803912961cec0788952821b06f40dc82ef023e30743b58c3107920f0c1e683bb23ca2cb44998b49021a2584116895f01e245ba596c0ed01d60192553c1b9037a288c07f8938953f000c0df81b9165921360df81bd109a015c5f38c290ed630c42db83c90b620eec0098b35153e2a9c2e58b51062617ac34c8b3096a32a9c5a4884d037e06f402b876b002630c40dc8121045a257c25980f116973114174894a845b) (q (ReplayFast.packedGroup 6 0x1baa0a2c1bf037601e40a38893124a06e41d68397032206341c9839104de27044ec89df0d0227ac498847515be00ac4e989a880f301e42dd83cd028a189c5b84145837a01e44ae814516e613fc1918159037627a40df88ef0372296c0d783c30b6206545df86e90dd608040b98192840306e452d81bb072e15741374193832611d415881750f8d064e1588192832b0ac419183730402064e0ca81930766010c5b1420186e6157c23a82b109fe0c8c3e3859f032216545b1414582b201e40de895d037627a40df88ef0372296c08385b7079206bc1e185b106d6051418f831506362a945a18b270bbe1a045b8826f08ea160410086eb0d42178c5df866b16be157c27e8706840306f44ae81bb13d206e452d81af0c7a19543298b6b177e156427c896e82b301e40dc8a5b020e06ec1e185b10e121c2c5f2826f177e1acc220414580f20eac1b58145037a25740dd89e9037e23bc0dc8a5b020e06bc1e185b1079a0ecc906925700860c84928879d16be0d8c552802b01da2dac0ac86eb177e17742af851f04022dc40e084750bee037c562806704e90d8e03c83ab06d605141b143ab8372296c0dd8397072209bc3408b4286d706ec03c89e90372296c1e185b106d60dcc5938733177d0d8e0de895d037627a40df88ef035e0ecc19085e316bd0c86021884a82b318f43288bbf0abe1b6a0a2c1bf11de0ab41588aa50bbe2dc203cc107037e06e40d781bb0fa601e40a28365116605642cb859b0b3213e427984fd09fe2a045418a69150e0c8419e826f06c60eac3e482ad056228942f08a84875706e418f85e314490d8e2db83c9037221ac43186f70cd61a8431e86510f710cf62d483bb0cfe1c12190c1b903760e1c1c68a4d0d0209ba0acc1b900f205140df88b306ca1f4c1e481af03760f0c19e8a2500560ab418f815904de277c542870f08ea0d8c1c38a4d0d022a1c0b880df01d61d3c52391ff0f3a1a5c190863d0bdd0d8e18f82ad00560ecc02186d482b31f4c18f81bf0372051445982ad00560d940d785bb079a1c241c683b302e2010c06f847502b10cf60dc8079028a06fc45987d3020e06bc0dd83c30b620d8c19e83ab062a0c8c18d8a4d150e291c2ef8a8508ea1a0413786f50cd61a0c541857b0dee21a43f78b510e67194c37546f5837206ec0a2868104de06fc459847506ca16dc0d78733165e2d4454486c90c7a370c36d885f10c220b43f786f515c51a062d483bb0d021c1219ec079028a06e40dd833d07120e1c1c68a39149a09bc4e9c1ef140e16a41e683bb13a5281e1e185b10dd227d62ae86ea93a71c1438182950c6226b62f886cc867b01e40a281bf037222cc2dd83cd067a0ac40ac433d80f205141b181bf037222cc1b287d3035e0ecc021884b14d20cf42f18a868f731b6c544433d80f205140dc89ad148e1f4c0df88b3035e0d8c1b283b30086212c53485e1150a29fc3dc87c910c60f0c2d8833d0dd6196c0768a80935b01e407587d2867b01e41b28145020e06e40dd83c3079a2d44544851f0db619042fb8a470e6a0734138821f0679212e01684730dab05c406f436383721c3c3868a850bbe2a1a0acc627150901e63e981bb078616c40ac8a150dd601e4329865113a603bc50340798376056450a87d314260c8c27f81bb14261c342d883c30dd21bac315863d037226741c581bf113e06bc2dd83cd0b8e1a5c313884b14220ac43e4836306c226ec4e9855d0d9e17c403c455d8b520eec35980b50e0905660dc81bb133a0e2c0df889f0fa616ec1b3815914260c8c27f86d50aba1b4436484ff06461c2c2d481af07761f2442586950cd61c1236ac1bb0372041c2d483bb1b6226b4380826f037206ec4ce85810e1606fc44f81af13be284415884750f921f1c42586d50d2d277e2dd83cd0c4d26b638581bb037e227c0d785bb0cd61a5442587c90abb0aa415889bb25ae284217ac63505ae1a142ae41598da21f4c17a86c9020e36c40dd81bf113e06e452f8a110bea17dc0ac89bb08463054016802b13ea178c4d64423837e16ec2d881bd13be178c21191af009d277e0df83c3079a06f402b80510432277a52fc1bb037e227c0de85df0bba26b402b802b18290bd62d483bb0e0a0d9c38581b9037626741c581bf113e1f4c0d785bb079a19ac34089dd01fe0c543138a11056229fc63982f4820f16a41dd86a30e06041a4f6c1bf037222ac1588a5c926306e40dd8a5f028e27b205dc1b9037602ea492c1b9037606f4492814712612d8e0b8803c96a305142af8a888fa706e40dd81bd126e051449546fb8e1a0c8c27f9216820f16c41e186a30dd206fc0dc81bb0b7609bc0838b5111de2d8c37d82a905621f4c96b8b708df706ec4f485b107861a8c3748b750abe0dcc0dc8a5b0b020e5c0de895d037e23bc38481af16d21f2443586fb170a2dc43368b730bba2d7c23984fd0f8d2e160d787c9106606fc57188ee96d306e452d8581037a25740df88ef0e1206bc18f8323154a2dcc2ef8b7108ea178c3108b5f106213f43f74b63837206ec13785b107861a8c374810716a216ec1e686270c0a2dc25abc0ff062a1e2c0ce4107837206ec35586a7020d2d460dc81bb0d4a02ee05d8a60969306fc0dd83c3079a09c413a805d1663003c0494b2d998e308421e8cce96370c941894b17957a0742584c0f107c12c1e1fe84010806) (ReplayFast.packedGroup 6 0x2a2a077c03d037206ec0b485a90776338c0778703020e1aa43538a8a820f4d5452d40ef837206ec0b4803d19c616c41e186e90b520eec5448a610d561c0c54a404384ee06fc0dc84510085037e01e81b9037605a41e185bb0b620f3406f86e919c6189c52e8a850d522a3a06fc1b9037605a401e8ccf0776037c08386ed024a09dc4ef8a7b11b6335407786310da218643668823104a17c48be872b198e32fc9a58428824b06e409289df1475049608380df007a06e40dd81690b5206fc1e185bb079a0eec313870514ba29ec31880ef0da21b342f88461024a32fa083c0df007a06e40dd81690b5206fc1e185bb0b620f344df86c90c4e17c43688a5d14f632fc230810714760496063822100b209cc5174107998e333c0df81bb0186041c2178437165a2cc4661410788521c6c3ef40ef8b760f3431381b9078616c44fa8a8e8087033402140df88a200f40dc81bb02d216ec2d883cd0c4e33545428cc7084a11645398c55089601644564079837206ec2dd83cd00f2189c4cf4079837206ec4ce899102d200f466785a90b7616c41dd8cd500f2268c35485f50bee338c4ca89890d921c1431886cd0be2331c2258cbf00fe037c2288459115a315206fc5a9037e06e40dd85bb132e2ddc23080bb84ee031a03cc1b9037605a401e8cd5078616c437486eb0aba18144d24043814a315201ec0ef037601e405d814b037e06e40a4888713be267c23a82b10e1e06f448f8107078616ec2d8803d0dd6268c2a98367008609bc364838d1b6217d44ca80df09f213f44cc91731325037e0dc81bd0376247c2db81af0e321f1c432831506461bdc4c789a10cd62cba021c1bb00f202ec0a581b90292010c4c685b107861bac4d183670aa603bc0df888713be267c23a82b10e1e06f448f81070b5206bc2dd83cd07761c1438181250c621b343e2880b0be2494439886dd0bea17dc4ca8735089609c403381cd01be00ac4c34043817606e403c814b029206ec2d883c30dd6268c1b3855301de06fc44389df133e11d4158870f037a247c2d481af07760c6c02187050cd6049440487c723fe0e1c2d3898f0d022682092c1bb037206f448f84f309fe266c19e89a0808701e405d814b037206ec0a485b107861bac4ef899f020e09bc36486051b7500f607781bb00f202ec0a581bf0372052444389df133e11d4158870f037a247c08381af0c7a00f44d1855306ce1b6c43087ef09f213cc27f89991336268432a833d131a09bc18d859c807b18f407781bb00f202ec0a581bf0372052444389df133e11d438781bd123e06bc01e86530cb626844cc832309fe153c96a8808807b16c41e186e901de06ec03c80bb029606fc0dc8149110e277c4cf82b10e1e06f448f8107035e16ec1e683bb131a0d8418d812504de26fc1c685f107661f24021886b0df218344c58299013a00f4033844b04e626540368734824b06ec0dc85b107861ba431581bf110e11d40de891f0b5206bc1dd87050d6619ac2e2864d0c9e26644d0854f0df503be03c80bb029606ec0dc81490b520eec2b885750a4614844cd812504dd02ee0df81b90b760f3407788ab017611d43138a5c817716ec1e6862700f2249405d893109fe06bc0dc81bb01de26442aa814502b209bc2ba87ef106206fc4558a5d0c0a2b8a0acc079124a02ec49881b9037603bc4c885550b5206bc1dd81590e0a19ac37d41738b2a1b520acc079037203bc2b885230a4229642d483bb024b1c142708d7881b302d437586cc817705140dc80ef00f206ec06c8125017615c42ba8a59067a09ba0a2c1b901de041c0dd83c30b621c243858be504de27d45304125837203bc0dd8079124a13e427984fd14ae2964528833d04de04942ee89ed0372297406c81bf1156178c510802b01be010c41886210c160fe452a4125837206fc45581bb132216ec2d8806700d61dec52940d9837206fc455847508e629742ee8a50817701e40dc81bb01de26442aa81bf115624940d787ef0b3e21842ca80bb14ba177c2ee8a2114a20ab442540bb80f206e40dd80ef132215540df88ab124a041c1e185b10c360ac406c863d0dd602ec28f85f50bee294c39a812514ae05140758a40828b06e40df88ab07920f0c0a2806701be00ac17681cd144105161e185bb0b620f3413a844f0b9607341f185e8824b06e40dd80ed132103660dc81bb13220f0c2d880d914c21bac32880ed14ad03be03c892503760f0c2d88147028a1bac09289310ca2194c4f280ef139904960dd8079028e277c2bb81b9024a09bc38485b107860514375863d0dd226fc492832309fe16fc34881bf0376224c4f58475035e16ec2d885e50d2e21243f785510a9e278c8b989e4828b06fc0dd8079028e224c4ef89eb08ea0ac40dc812504de1c240a28577124a041c0d780bb0d92154c6d885f70bea26c44f1815912620c8c27f87c70fde1b5c424869682b306fc0dd889308463054016802b13c2178c4d44125837601e40a385bb079a049431389ea824b051403c81470b5206ec1dd87050e0619ac092893102e6154c4f786b302b105ce03c8925037e06ec0a3889308ea15dc0d786fa824b16a41dd8705037e06ec0a3889308ea0ac43878577124a06e40d783c30b6206f4340833d13b204944f380ff062a327c27986990dd6329c96980ba82b306ec1e185b10aa6153c4f789e50c9a)))) (q (q (ReplayFast.packedGroup 6 0x1982083c1070176037c03f802f037206ec0b4803d197e331c21587e90e56089466a8277037e06e40ac80c718a9041e05d80df005e0f0c1e6827100ce01d40dc81bb02d200f465f8079020e06fc0dd88930d46333c11387a1102e04341b98602821b06fc0dd88930aaa06f443c85770b6e16c40bc8779100214bc24380eb01da237447682e9098d041e03c85770d46037c0338075007a06e40dd8169005e32fc0df81bd0716041c436855506ca04340bc4107807a06e40dd8169198e00bc1e183cd017609c403a803d037206ec0b483c9037e16ec2d883bb088a04940c981070aa6153c28b88a31136333425e86ea832706fc0dd83c30b620d9c1b088a3111e0ba43754107824a01e42bb8079071601d401e81b9037605a40178cbf199e2f642d481bf035e16ec1e683bb020e2d343138cd5114205644e8861d0c3e2d5c452871911221c1427986851139041e01e81b9037605a40178cbf020e01e2092c079071615dc06f8067007a06e40dd8169005e32fc2aa836502f21de45a68107820e066a05dc0df00ce01d401e81b9037605a40178cbf00f206fc04b88c3119a222c217838b0aee02ec2aa836502f21a8c086c779169a20040cd8531020f056466a40df80ea00f40dc81bb02d200bc65f8ccf037e0f0c2dd85b1079a3084139825708962cb446340bb837e0f0c2d886e919c61aa44674075807a06e40dd8169005e01e403a8cc7085e333c65f85b7037e06ec1e185b1079a10dc5968cc3012e003c12382710126217402c8c55014208943d380dd17e6482c1748b9b098e3214271810c80eb06e40dd8169007a333c0178cbf00f206fc2dd85b100ea091c12882571966308400680970122016462a8cc7088a476c05181dd08521f948ca820907920f0c1e683bb1972175c208922319be045c26784e1093a122c6664075807a06e40dd8169005e32fc03c81bf0b7616c403a8cc70896022405d8c5481bb06fc0de808680eb00f40dc81bb02d200bc65f8079199e0f0c1e681bd00ea09cc4da893d159e2b0c2aa85770716331c5ec81af0112066c3c48b4d0e62037c23480430e32089409b87a101ba205c158860081bf10a45bb87df0fd20a8c40b87290c02008c23a80dc80eb32fc0df81bb07860f3404b827111ca016462a8089198d00be0178125037206ec0b4803d01b206fc1e185b1048e025c61080df00d227f44f180750d461aa43748a0081bf06e40dd8169007a04940df80d911d2241403a81bf078616c435186a90dd2241a03ac1b9037605a401e8125037e333c12380971842096c65980df078616c4083402f81be06e40dd8169007a333c66380d900f206fc0178cb3155e30840c98ce3135a1b44301881d0e8a45f4214807508a206fc0dc80a318aa01840644193837206ec0b4803d024a03642d483c30b620eec35186e903261c0c18a8b990d562e9a0c9c6a30b520eec5b287030629041e67185f1135a20d4375402f81be06e40dd8169007a333c06c83c30b62041c0e0812501be06e40dd8169007a036401789ad19c6064c6618b49159e2b543548ac2832700f40dc81bb02d2037c01789ad19c604946678cc701b2064c1178603062b2a8435286a716c108be06f802f135a08062d483bb0e0506562e386990bc9064e40e881f248a1e5c95681cb093a0b642e38666805f04940dc81bb02d200f466780d9037e0f0c2d881bd0da21ba4301881d103e49143cb819319860f740e381cb080607e402b8bf3005e2c2444b41938be21e32092c5b10b76111409285cd0376112c00781bf00ba02440dc8169007a037c2e2822f19aa174c2ea8cdf032332e40a2c30903ed04960dd85bb0b62112c222800f037e01740488247037205a401e8ccf155e32cc06f80d90786041e3758cdb135a338c3698603103e1e5c91340ef8fb610aa06fc1b9037605a401e8cc719aa037c66a85bb079a189c66785a907920f0c2d883bb0c6218a431986e919c61c0c66d8ccd0da6149c5e386051795037e2e98cde80f316c41e180790dd6041c2ae80ee81b3331c66781bf037610bc5968437012e2abc5a48cc280f301e406c8365020e03bc06f81b9037605a401e8ccf0b5206fc1dd8cd50e0a18c436685f1198e32fc09281450bea056462a819101770164456845101762dda0c8c1b9078616ec2d883cd089609cc515415988b209f45bb41458b5206fc0dc83c30b760f3454488b5146215541398067084e027422c846114f904961b281bf03720f341dd85f70442095c54488b5147a1554921842681b301e40dc8a5b0aaa06fc455810701de037c0dd8169007a333c2d485bb0b620eec66a870501b217c43598cc7197e29841b985f50bee294c8ea844b08b2019c21340d98c620f0c2d880d8820f03bc06f8079007a06e40dd8169078616c44df86c919aa17c40838a630c1a049451a4107837206ec0b4803d01be03bc66a83c30b6226fc2f88079037e0f341dd8365020e15540a288b702b20a6404e842700ce01a41398a3282b332fc0dc83c3079a28fc13d8221197228cc9298270828b181466a412599aa182c65f8cc7037e06e41e683bb0532051445888ad00b230845968124828b0f341dd8295053233542d883c30dd6170c2df861b0186051420888ff0bca07bc32982d0828b32fc6638ccf037e06e42dd85b11986111447c8437115e3084092c06913a1041e66a81b90c0a) (q (ReplayFast.packedGroup 6 0x405a449c25b1125263600b8dd8912710fc0b8889307c1262e00d8987894e244a411c72510451b1e32c86c68fcb007c69247bf8f7e0f821ecc4370a5218343ef87e50f96465498f83d892bf10dc607495d84a224e600d893184fa4b72493c61b0af524963b98152923f18345e887df08063f8a48ec3a10525244e394890d8ffa1f5439949078baa3faa482c5d31fd923e658c92b291e71a2c1d2890891e310fc47648ef882e136e26d83fe91db096c5b3441989b61062475c52922f523a6254848c91cb10dc46ec4b31a49228e21b88a291b710f48b488cfa5d210aa466c39d0351230e2e391289017172440548b38b9622ca45bc5c7216122d62e390e29167171c83648b18b8e3f3a455c5c72249228e29491d107d312941f447c78f8e4632450c7450f29227612b8076912f095c1134893a4e601da448c24f22d521e62c981a890d7096c8b548698b8e408a432c5c7226d218e21f825b00ed20160b8843f04b620123e0c2a10f812186127922690bf0b7c10048338eae46323cfc43f1a4907fe55681ff0f3e20ca425d08104b63aa2056c7490159212613b883e905b1b4436b482584a22d72411c7a72371207e28a8aab0c95202e2e39108825304a407b48098b7e1f6614687d9142d201e028804f080607e45a2480185be12a43f047ef97024cc23f0c0f712724cc2297c5290a5d1f6e29491aa870f0e1c02947d385be12cc07b87c795260f82288c511009d1efe9b187ce8f730c2450b479d803e1e723dbc27b04491e7613d92dc8f270e9c0d44789a5961f3a3c0c5290ff21222288c13b027a1444029477b8a0213122b7c5c1153d025604880950ade48723bcc58526091d3e21b84710395186e573820f03e607d41d5861a8e6b09440e58795248a465c399d2b707bd1cc62948ba508551c1e3838f308e370f0c1e482ec8b0f10dc12885868e33175c2ea8f6a8e2f10dc04d40e381c61182389c5d51ec509162e085bf06960b5c1d082448e1f0d041be82428e0f174c79646fb84a245aa37cc1bb037e024237bc30902a91bd61ab82428ddb0c240f846df8a4e1fea290c1b10a411b5e0e58603101a1e4236ac2ed06ae0c941c846c1861648da35fc3a100751ac61d486888d57083c0fa4549894e152234bc3990d2d1a962e086a4883310641ff46a589b22af424b4697873607da329c4970ca6126a32ac3a70359186e1fc861b0ca91a063368b3681cf0adc073465587f2301c2f646538ac21332328c4d9082e0ffa327cc5122b22faa310cf690ba63dba30fcf1f0ba63c7230ec7d507c1186e15c85ec8c3314a45e8848d08062aca306c5290855015610780548c171b4c49945d98bb21a2a302c30905a517de79785d51ed117d600f87288bdf0cec8af45df882e13741ff45dd8baa3d6a2dec2b3053516d62ea8f1c8b4f174c798459d8a52254a2cdc529085916662598c7c8b2f0d5c1c645958ac207422c3d29903d608922bdc41b07fd15d627084968abb14a48c34555a5da0f7a2a9c7f915a5132e1aa82d48993132c2d584c88a9f1b4c301454b901e1e4a2a4c4b31eb914be3fc848c807b06d401e45218e1226f228fc39915f90f1602d83c489f318ec52144f38b9e1eda18fc7bf03ed0a9623b831e84ab0a9412a4491851607ca242c2850405038600380e088f3173c4af444f8c5e249a220c583092110ee159862688670184389442780c21b02211c5cb0f010fc61aa8b8a87c7018c9834173873e05ca1d9c3a314d50eb60318716875714142da42c5890a0b121b8c06306e10136288804c872318ec16b438d8c760b521c5c62f25910e1e198813c86d711f407243638ad61ba219ecb0305a50c8616982d706ea0bb218fc5ad0b6611e41f983f10b9a131a18dc54b0b42152218ac63506160b4a158c62f0cc90956307862082e71afc2c38702805b00b423981730b3d08be27483fe8443157c36f4201a31a1d5c0004193837206f4090412f837e06ec466806b1375041e0838cb8821b1ac48f041078bae337a06fc1bf037229e448680a1161502ee00d91aa80f318cc270849a80eb19b45b9403d89fe4992017c5bb0376037c0df80bb048e06e40b4803d199e00bc65f82511966003404880590b52041c23081bb0176091c06f81bf037205a401e8ccf005e32fc1288cb3001a02446638097085e10a43f0874900b2315412a806700ea01e40de890d11d6226443f8577071608842aa81790ef202bc5a680fd0331041e0dc81bb02d200f406f80bb048e06fc667802f197e0944659800d0122016462a8cc708b2335205dc0df00ce01d40178079037206ec0b4803d199e2f640df81af07860f340de80bb04e2041c2178cc7086610ec21b8cc30ba2043444f888311de0d941c5812f02f224343bc91c30afe2d343e281990db204cc5f9410d807a06e40dd816901be041c6638425199e10ec219806700ea01e45ec81bf037a04bc44c887f021a23aa097c02f07860f3405d8271020e037c21788e500b204962d485bb08c104361c5857706ca05e44038779169a04bc0cc410780ea00f40dc81bb02d206fc08388e9120a225c0928cc6820f00bc1e183cd017609c403a803d037206ec0b481bf0b62041c3748ce3021a08040c986a90d4a23ca0c9c8f10d562472086c03d037206ec0b48ce30b620f0c3748075199e06fc47789130d4e1b4c48a8cdb0c5e173c17485bd0d02) (ReplayFast.packedGroup 6 0x3576882852d21e5356680a900d0a4e402a6a9cd531fde3f9c2938fe49aa741a4296852b20b106a618083070351354623d86630416189a53ac01114e9352e84d908b087e3ab25aecb5d215a3fdc296909896bb2d7429585271fe92d765ae90009a8f18ec24c4d418ac6151a69dc2e90b9e076a58dc39116360e32698cd2d211a12a48494d2d8966129c8544d2b89d6140c1fe4d23871a17ec18d4d1f82ca0e8c16b4d1b84ca0b9412185c305a921e606388790195345e31d82d29a1b18d416b4d0b86aa018c11e4d0980c60012380c34b06ae1c02279c4f305a92d2e39c81fd169600e2681c62d093134061d082b9032d10ee10485cb03b610ec9294cf9887210aa678c32506561982676c58503a133962c58460922f0fd41f98501122d338620a92cd0bc9337e863828120f93376295892499b709447614cbd856632f2502d1c71409336612788228a9f10fc2a74a8f8b8e2a3a62bc00d18ad0c5e030831686a3171c1a84c4b8b8e312a52bc05b14ad181631986048deb17c437a425588ce0952043c00b010d3326316927a805b06dc0164cc1865a087265ec16d074e0a6a54ac5c7152932ce0598515066e32c60c4816c995b14540b64ca98baa39e264cc5d51e791f6639487fd193110ce21980610fb1329620d85ea8903120496b480988662022643c61b190d291e2e58a469933129c2454c958ba6393a648c5d31c6d321e573857b0836083c2c585eb0a0a13aa18bc5f1062d320e2e98e2698ff175473443e580ba0f9263dc5d3213931ce2ea915498cf45b492d4c63803e3176253852e8433086400481de951f2b9c20d8a8e90130184404465d8baa410a1a8c6290cb90c5e219828d062e198c1208351041a0aea07ac1b3036a03d262bc1df03c2081413546938a4e1a4a629c5eb189f0b0c31346938d264ab2625c6290d32197a623c20f0cc5310e7c58c3f8ba63e22482c9051fd51b8637086c898670ba40f04c2f894a29ea613c58d0dfd308e57a848a983f149c4a94c1b8ba63eaa60bc6ef0f51304600d8724981b174c8534bff8ba644d25f4c5d721bd2f9656190de97c7175c5f0c5d520e92f7e8f1904097b318ac8e44bd58ba642e25e3cbc720dd2f362e98f6c9797174c83d4bc78ba641aa5e2c5d321c12f0e13e91a8977f006c5c44bbda096174c8244bb7a3ee46625dac5d717592ece2eb8eec975b17548a54bab88723baa1e9c18b07a5044e00b812b02252ea621c8eb0974f449c2e99122974b150c0174ba3841207725cfc5d31f852e767e685d31fa11996314866497331754727476f8ede122a5cbc01f17112e5695788469727280481c4b918baa395a5c7c43901352e3622c897e921b12944864b8b8872303a5c4c52716ef1ca45bb4b878af62b9c5c2c5271703133c22887ea96ef48cc5bac7e917a92dce21c824f22fd1cce252873296e3175489a4b6b8baa40b25b4c5d522452d964de8ab296c71cac4d24b61802a38b2559c4a515660fa25afc527139d2d7629490a296af100c9904b5188723a225a6c4a714f729ec293845117892d0e38286c49663071c0f282248e7f1cfc1ef4b2d84f627923fdc2df0ff52c9e2c6870293271cac3cb8992963328fc2ea85d7225528fe51f909c96172bf4583c5d50bae43a257ed0830ba6421a578c5d70baa44fa56fca61214d29363ea87e914992b562ea911c94a317548694a41948229448154acfa27a21348a046658d321994330856b098923ce47980b4958b0b648b74ac38ba6436a556c5d521b52aae00d818b15132a2439146758cea1aba552c5d522a52a862ea9128953f175489549258036062c4928722952b170c34c92030d661982479c5c3151e1a641fc88f30d0d20b616c882c951f1a640ca85eb0586301a546c5d320812a263b38114950f174c8254a85a4a62a061dd83cd0531081e38a820692c730ac293896294ff18a43324a7d8ba6417a53dc4a7160d199634c866494f304ac16c80f68e7f1cfc4234a7384ce0782535c6290d321a1a534c5d520b9298e296842a94c3174c8554a5f882a189a52ec01f0e2d296e2e9906694b3175481c4a57868e09a6134823c94ab17c4940490f8c724722103c90f2452081c99a81f503be0acc1d08b03032d294e00c809a94a3175c7fd4a4d886e4a52523d2530412077c54681dc948700546f94a418baa174c7ff4a3f8ba6428241ac5f1106928f600b801f1c4128ee1cf8704908f005c4234a3988b210a223cc5f121a50e0e368847883030e0c0c049df88b2277a51ad15f003e4682519c01d0f3d28c62e98fcc92133efc2ea8f929047007441143a98752242230cc4a70c3128be22889a2944b00546f74a21803a1ca250ac5d52091284e14080b2942317548704a078baa40a2500c5d520c91d4e13c875293fb100c24e83de93eb005c38b49ef88723b824f6cee113d7274c41249e985be12cc3e349d9825627645aa49e784f2279612882248f8f10e43e347e182561f824f1c439252d1f5e09580f68efb1f5c3be49e18ba644824efc27d0ea527663ad80f693a710dc94b49cd84fa08a24e0c45f08ba07424dfc437251926f62018bd09377007c29747898f120f824d2c529134926c629489a98e5226963fe87e917bd268e294927d12a526862ea9020933f05bc07c461b8af6171c30d499b8b8e3d924ccd2a503ed264e1288af09323175481b498f8baa))) (q (ReplayFast.packedGroup 6 0x6e40dd824f044e1e9c3a288bd17ee09e44608a27135e01ac04448bd849e06fc0de80d3186e21cc45c842f0062104426140dd81ba010a3d6c043102207540df83cd077634f46348cf303ae0a4c68c82790f5a300406ec00b01b9010e033881103aa36dc0178337037e16ec2d883cd0776111c0eb82930086231c0528451152e22f469e8d191802235467948bd887222f254bc1bf1a7234545fe8cef11ab09e43d648bd879a0f2410e81bf117a339c5fa8ceb04f2034c46a48bd879206fc1e183cd07762a5c6898bfb03fa034c45e4a97849e4752463c3cd079208742d885bb00ce111c0ea8beb18b2316c6308c6918ca093c0fe8439152d010e1e683bb03ae0a4c2d885bb00ce111c40881d51b6e00bc19b81bf037206ec57b8c5918c231a4632824f16e610e440388c71562176c8ea800302ce010a57bc3cd0776075c14985b10b76019c22381d50b5229b623080a49023075c40849c598d2319469a8c6c902306e40dd8db7138a059c40849c583aa36dc01781b9037a000c08f82c71ad920464e28db7005e0eec33883151022075419b85a9037e06e42dd85b1079a172c0f08003001a111c14a80c708c2188c53680a518d231b457b852918a929b661a8c49185a4aac61e49c59b6e00bc0dc81bd160920460ea8db7005e06e40de80110ba22c140f047738e461dcc8cc47ad81a6093c46040a5837e06e40dd88110f5a029455880691389029605080a514d936de0eb85a90b62188c2a18541246e0c2c6db88f493e714544f94db7959234bc68892ab1a412b262ea85d71b6d27ce215842d08a2204247acd870bae346203fc1bf03761be403f8092898706fc0dd84c313e623d40348ac89747172c5d14f6b8b5216c403185469ecb075404b4da3837206ec031816687d70fac24c4d9983fa45ba6abc4610d95349e20891f098ef104408b4b13837e06ec0698171111d27566d185d31b3125464ea80ed12a12c3e208822e95f3000c2d481b9037616c401781650a852bde6348c6113b631c2572c43911b9265e0dc81bd132d2a6e21e8cc4911b360c46e8d5e902306fc0dc88111536223403788a901562302446c1bf037206ec44680ab110d2a6e0dc81bb00da028c0358988902323240358810919306fc0dd88c900de2262268c30923d907560ea827107860f342684a858b5206e40dd85b10ce2150451bc05f02cd271e0958c0082b3056464b41f1841207c20eac271150a07524cbc30b023d25261ac853f005d235e2d485b1077600bc58d8542902306e40dd89c70142265a0eac1bf03720f0c1e683bb04e6075402c88f683ab07541238d4f18ee208c69346718b520f0c2d883bb0ce11eae2eb8d568e0b017c06341d587860f34382923b03a919c61ae8547005d07560ea86708e0b07541e683bb052a06fc0dc80c70ce3175462d41d5879a0eec14a85a90b76027423086710e0a252c0ea802f01be0d6440841d58b5216c42a1884f03aa48da382c6710b5216ec04e846112960eec2d485bb013a1184338840b1b8a235c1e68295048e16c42a0802f01be0cdc8d082231a7a35142938d5a8d7b1af435d802e8ce316ec38292d70ce11c162d485bb013a11841e683bb052a06e40de8623023e075438287ab01be20441ac85d51a3234742938d329023175468c8d1d0a5232e23d5c5a90b62150c1ac85408e0b16a42d8802f0bf615020eac8d704e2091c0df81bd03aa073402787ab044a1e9c8be82c70baa00bc68c8515105519c61dd85a90e0a235c2dd809d08c20f3414a82710b6e0f240dc81bd062620444a48a3716262bdc07f8cab0ce21bbc5878caf25ce1a8246bc3c907860f341dd88d68f5716a42dd809d08c20f341dd829507920f0c69e8bfb1a26116414087aa90230f241dd8313037e06e422c88111b0e2b9457c48d784fa0a0468947ab837e06f44a488d700562a6a06fc1bf03721eac06f4f3189c2194a797d37100a12e96107804e846316a42d8823100c62e926ecc1bf037a484a6e2c01d0036322a6e1c18b02e205726e0cc7d244e12cc92383e098cf00646334dbf87aa36f62dd85b1088930561ab8c149b77005400e8bf6811b06fc0de805080ff01fc0464db5805e16dc2d481b9078616ec1dd8db49b7334746a28d99146a326a6dac3c506b909c61e183cd04e136ce28a8337005d05666518c8f02b23142403c1bf037a201a67ad19722fa33d26d7c63505a536b67f89237211136ae2b484c69b5317242f54da58b1613aa15ecd9503ee0e9c0cb42b185d2173c15842118ba2004410882bd00ad368621c87889b1b172c10982bc827b363409e49fb93f6015a6cec3091b291b9637286eb0a6615ac6a34d9583ea0ad40fb4a19851207ca374c6e514321dfc37447518e0a1d442c680469b1b141c28684969b130b0407447ed8b961fb26c2c5010ad607426c0c05b0a8d0e6e1d0839b076e0ed4176862f05ad200e1a285fa8a631f14401853083cb07943924d7d87320c4a6bbc05d04ce08f26b9c26104220772279c62f05d213ca6b7c01d0e490af615e81dc8433172c10c4d6d8b960782681c37f030d2df61bf894c8eff12ec681470f86522df2101c28904051bd6254877f23191afe19286f50d7e47122b7c5bf00ba1c3c2b74d69866e359631782d49ac31cb49294b7d8a0e2df253cc63b22b22d54177875b14f20b4a6accd591abb3574294852b21f5) (q (ReplayFast.packedGroup 6 0x324c25980930e521f541f0806b027301b44dc4093804a12cc31e83c900560f0c17687151b8a06fc0de81cd00ae100c0c2402b8056024c0128c93192e036e21b8c9e8127024c015863d0b6e16ec2d884cd088a06ec0de8b2b130a27e2049c025005612cc649402b804a06fc0dd819918a200ac60e800f00b2036c04986f9191210bc138824705be327c0838caf0da61b5a08cc1b9037604e2015c06704e600940338119005612740df81bb037a32148c681710eb6223c49187230046067208cc025033231441e183cd05be32242e88011023207820ccc0250332326c0eb823705be32241c68d1714ea174400881e101b60cdc17781f9048e30741398c8502e20094392800102ba1e6c3a0807101a602843b681ed191508de0eb802b093a009411b8c1d04e608061008c8484e7009460e819919360e3419b83c3079a0eb4647829f19121744008827303c10a7e430824f254108de01280db1912009400781d722d6091c37c805d191e1bec64f40db801e06ec0df85d103c22abc0ea402b804a066464d80db005508c60df81bb037a21dc076888e83af00940df81bd002a06760438bee81b718f40dd838d1a2e19bc6a383ab033a036c32180f10c8a286a06dc1bb037a036c31f8950833b0f0c2d886b90dcd04e602f81648057009411881bd129e06e452281d7046e066464d863d071a345c3378d47105e0eac28a8b37166616041cb832309fe06743c3872f0272008c01580010e521e3c3f4933119122174217842b192d08c60128199193618f40dd85b1037a0b7c644838d1a2e19bc6a383ab04620a7c0758975054f19044bb429f9412190450542318d7213e20ebc0250332326c64b81bd037e021c5f78d470a2a273c6514199804a18f42db85b1090e12a426381d7046e06642548025037e06ec00a80d3183a003c1188c85000248143c7824703aa489c5578c88846f06fc0dd81bd11c2226c075888083af16c431e85b7090e131c01284a918a2075c11b8c85075a213c5424237804a2fbc118c143090e00942d481bf0b6206f464b85430a5214bc488802312e5075e2d8863d0b6e121c26381c4833307145f741938eda371209bc6310d1504d60128cc318ca24946494107837e06e42138106811b17c4940890f0b960232083c025020e0eb41ab88d6820f17c49408969011b16a41e185b1075a0d5c01785430daa165a021c63906ae0b5a018c3570721009631189970062010c0128d7f0ba6361a021c99713a900964de80248063265c01883ad0f31009604681d700620eb40dc81bd0c4604842678043004a31b462a8c5b24b200643fe923315fe1454640809f86ae00ba012c0250062018411880048087265c0eb8031075a041c012899703ae010c0468015037206f408f8121132e188c01883ad0b5206fc0dd85b101a605c4443886d112a000409a813707f21ce43a08899006e01c40398463054e150c017889f0e020b1c2a888a516260da42904025806201740df81bb155e02340eb8997000a003c0128d2f1ae2341400c8192804b00c402e81bd037204840338005004a0fe4456800f099e188c0df81bb155e02340eb809f0bae345204fc09f19ee339c253848b00321fe204fc09f0926129c00a8d1d03272d2c000409f87be1f543e891950916496468e408d811a0a7c0c98007001e133c5fe8623059a300a046c1bf037206f43118121099e02341188199046e021c57c81d700620eb42d485b1066e0d5c2a2809f1a3a358c61c801d152210e46bc409f80620eb404f82cd1985027e01883ad03ae06fc0dd836f0a562924919809f003a227c3aa8c2886df35d4166c4a7156d08de0eb8031075a2fcc6018dbb246614542958c15005d08c600181b9037a047c0908623006206fc2dd85b1115a031c1fc802515f20b341158239098617141f68446833306f40dc8121099e188c0df8c6d17d6021c6328493156d02360de81b90242133c3118031075a16a40df85bb0b6200142a18061046200bc1ab82370332023404383f9088e0dbc4e28c1886df0f241e183cd0776029406f8c3b186a149c62641998062001403081bd03720484267862303ae0eb45f98c0317ee30040cc8bea853f47d40184293893a19ba13fc1bf0376001c04941e588b2166a018c1d7132e23d40df81bb03aa00c404b842f0b7616a46db85b703720f140de8121099e075c0f28cb90c462eec68e41e5932e2b220ccc529003a48ca018c99703ae00c402140dd894e3492021cb1f185100c60df81b9079a0eec01881d711ee075c02180031bb102260dc81bb146d010e1e683bb052a06e4018881103aa36dc1e481bf07860f341dd80c700be265c02187ab1a25010e0df81b9019a11441e683c9043a010c67385d71a09010e01783370376093c021808917ee2fcc0b88227135e07943d34089837e06ec0de81fd0eaa222c0158920808700bc19b81bf037206ec54c8a1f134e22e4035814723aa331a018c8111b6e00bc19b80dd00622fac62c8c6103ae093c62d9333044d00c606e881103aa36dc07d83c9037e06e40d781bb07860f341dd81bd03ae0a4c10e803117b6344c5fd8ceb03fa034c45f888910e2229c45d88b906de051c2bb829f04fe066409a878a80630f3440883c901ba075c10e83bb05261eb402181d51b6e00bc19b81bf037a02246738bf504f2034c45d8875006210444694089837e) (ReplayFast.packedGroup 6 0x1144066412d824a0bcc096424b837e06e40dd8a2b131201ac454412d825a0dba055c02b003602ac8d4412d84fa35aa092c21f05e606fc0dc83230ce211140928c69150a017c91580c9018e09dc11487a70f4249143c7824b025a3002125c1bf037a00246798a9d03f2015c20183df07f20a4a096cb9b0055049610f867103aa10e40cd812d0852111c3f481250e564a92096c439028606fc0dc8451025a0224066851504ee464c67c412d849e00ac0968c5904521e9c5cd8beb23521c5400f8c5a833700ac0dc81bd044e24f451582710f4d04b65eb802b037e06e40d781bd0496094c0cd806910fa04b4457419b805606e40d781bb037a2654494812d872615fc0cd812d0f15111e0df81bb12022b2c03489f6824b087c33881bf03721c140924445843e075419182f30056006c1b7827704f20294228844508723312222cd1903e607e4222925319e5111612792a115390fb60dd81bd124201ac49e436f8056006c8d4432385e60c8c1b78c19078b087c0df81b90ce230d41cbc05f01120324063851508a209dc8cf436f843e06fc0dd8f64864700ac00d82f3037e06ec1918097048e45d2191c02b00361c943d3822904fa3102179c02b0b6e16a40df85b1037a0cdc01781090c760e341c882ef0646000c6c08f6b06de04641cb83c505e6309460c82e90ca6311426784b3256a45643ea8f2f17cd0bce19b802f02120e341c885a90b620c8c6c08f6b06de046428a8397078a0754179843919f21fa41f68c5905d216643c443eda56a00aa179c33702120e3416c83910c7600ac2db81bf0376362c6348cf300360ba43298d830ab6237425992b505e620e4353864a878b0754177863b005616dc1e68c3119de31946af82e90ca6133c95a91590fd22ff44f9871512390e5e19b802f0a2a042419185a90b6236047b5836f023206140ea838d079a0eec1cb8c3118ca357c12780db05b24d6c3ef43978b5216c46c082d90a2a0e5c61a8c1900564ad43f4842d08b231021cbc63b0a2a00ac12781cb0f2a45f467c928918d106160158d39030a30b21b7c337005e0da62d485b10a8d0c8e2d485b1066e00bc0dc81bb02ca151a140c01b03164972139ccbf04f63352084c02f0b5216c42a04103805606e40de8103021224d2138c0fd0e4908de22891aa840316a42d884870a4e150406f41d7940a1c7a0c2cd3d18c210e40b1c01b230d00ae0b1802a81b70a644f9402b804a325c01580db1925058e0128c97005610bc0df81bb03ae058c64f8b49087a06120b1c025005610bc0df81bb02c5075e0128c97005610bc0df81bb03aa058e04b8c1d087a327a0acc6090c0103b61278224805700940158c9680ff36fc13f402b804a00ac65381bf037616ec2d8807f03aa03b40b1809703ae111400786f900b2056435b86b5005d075e2dd85b10f1a11120c9c5bb0b62112a0b1c5bb0b62112c0128ca302c603b403f81d5191e064c2dd83cd0c4e2b444e886bd15ad064e012802b194e4a040764163804a307403f823681db01fc0ea8025191e00ac65381b9037619c40768db5183a059c00181d700fe03b40178025066e32bc647802b194e45fc8ea82270a4e11443d38c9b248a351c1fe849d097a100c1ed8c9281db01fc3388025191e16a40df81b9037616c40de851508561f7c3f487410e56058c0b28119000636046288c1d01da093c61b8bef100e021c64940ed81da1ca20b1c0250ce2323c0df81b9066e058c11482770326031c62841d7849e32242e78c328327009413e8ca2830b2abc60e407f804a061428a807f005e0d5c6574185830a00940158ca703ae2f640c941d7804a00ac2e38ca683270094628802b194e16a42dd8ca308c2064c2e98caa832716a42d886290b8a10042708541005e08e406f4185804a00ac65381bf0372041c03080c91946174c65580938b8e23ca03fc0250a2a14b46d18c84805700941e481bf03760f0c31e802b0126307403f8aaf05d901fe0df81bb004a024c60e863d0056061403f81d5012e10bc02c83c30b621bac0acc025193e325c6288c8f0b5216ec1e683bb1946056423086270532116413e89ca830b0f241e18a4e8127009431e802b00ce0b642db81bf037616ec2d88c970126324c2668447096610e43e3890313f2321403483ad03aa2b32049c025192e0614642802b0126314416c81930a2a14a4296802f193632bc19b8d47020e1274647918d0eb2458c10082268327009464b8185190a18f41e4802b07860bb403382d90b7616c464f844b087a2174215849d10661f7a0c2c63d079200ac1e182ed00220094049922b18a103b60128015032502be0fc840300c9024e0498025192e1164651409380560b6404980ed093a09c431e85b10b6e13340eb80af002206140cc8ba2815f00946458ca30502195c0574271805618f438d40ed805618f41e483c301da0bb20cec24722d503b60768247012600940df81bb033232140b8889b00e212cc3a18c9303ae1c7a0ccc3ad03a903b604981bf037606f40768025012606fc0ce819902e2232c64283ad046f323c100c257193d067604981bf0376226c0ccc025095212cc64d8c930cde0fe408b40ed913221fc076890a812700940698bef0c7a16dc0df85b1037a024c04384cc830b00941004093804a034c5f781bf037a021c01280d317de18f41e4802b07860bb438a8dc50376)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d040528d3d1af6095c11292bf0142092a052c1d50056006c39487e902063524214842b08a21454052802f04ee0cdc8d441038056006c54d8b791521040612b8b7a813f00ac016804f00e6006c39487e900fe027c8df8cc680ff06e40dd810080e706e40dd8c5500e601fc080c06306b6059203fcc6900560754630807f003e005c62d8beb0e2a035462c80fd049e092a06ac1bf037a24f4034887c80ff1ca43f4842b0a2a31c40178257066e066a039c02b037206ec0de8995125203f4000874100ee091c1b88c6104ae31c2027c02d009e01fc38f877100e6041c08184390202035446e883518f9035621c80d4820700ac6348171031605346d98280820300043a080d518b231a48b48c7081ab00ac0dc81bb031605c44ca4085837e06e40dd8085132a01a44574085837e06e40dd806f00da221a039c04f00fe03540ea81bb00e602146bd8171087e095c4da40858e521fa401281bf037206ec21c8cf90852145429485db08a200bc1278257066e33ec6c891a9008e173c174838b04ee133c0f082ef014a0334004864e80e7075401580010e821ca43f481b9035e06ec0de8bdb1a7a352421c81710f3e26d44ca8073125212b42588429055209740c7818d08d2021206ac1d500fe013c2db85b1099a03542db85b1099a06fc0dd8d83111a05c425981391135035639487e9087233e428a85291a8e23746cf407f809e06fc0dd807f0202075406a8097186a1c7c8b1822904ee1ca43f481bf0376025c0dc81031832033422885f91879040e01589df1881040603f804f005600b40df81bb020e04045578c3518321ca449287e90faa14a461c863702050406016810700fe00ac08281011831041601681070be201fc0df81bb012e091c0828c6918b231c421b92811b810416015802d0203249428a809e80ff00b403f81008207475c61e4101811a035203fc04f066e00bc39487e90a2a06fc0dd821f03aa025c61a81050855013e016802b037e06ec00f8017009e041c0ea8097020604040928c2917ce1c5403f4125866e041c0158017003e0f240dc81bb07860f341dd84390f6204946898bfb0e2a33ac12d8d48824b0cdc0dc81bb08721ec40158017049e095c0968125180904b6015801f1a41049638a8cfa820706fc0dd81d5012e00ac00b801f037a34f461a8c011a321c54679824f049603f41384101837e06ec016804f020e075404b802b002e007c0808c291a222fdc21c819b049e339c00487ec820306fc0dd802d009e041c0ea80970372040406380c908a2040c21c8105886e30f2081c2770056005c0df81b9037a040c99c8bfb08521f7c3e583dd0806015c0f78a4b01fa255a080c02d009e041c0ea8003174606fc0dd802d009e041c0ea80970056005c0808be717f62fd421c824f0335040600181bf037a2e9203fc1bf0376075404b83c907860f341dd80d5187a27ac8f2404f8056006c634810118e200ac00d801717d606f40df8003009e07e400f8c5b0e2a31646348a4d00fe264c06a805d18310406015801b003e316c00b8beb0e2a31641e183cd037a09fc60c843904ea31c412d893d01fa092a03fc25b02b62932016c02b0b5206fc0dc81bb0b620bcc092812d005a04040a180d50a8e00bc082809700ba01fc11580c7025e057600b801b17d504be2d485b10286151c015812f02ba062c09a871d0c76126c6a38763099e12740888d25138e10dc2968db082bb31a42968c80825f00ac4928c6918e210dc8c34105805606fc0dc8c4d186a14b44928c19084e0184614801f0e521fa459a8918820300b40968125005603541d68c21198e017403f80d917822fca06ac1bf03763d94616402d8b5216c409785470ce204b4179802b037e06e4016842701aa331c6718cb90872007c8c385271996351c24e87e481ab04bc33882f3025a00b40df81b9084e16a42d88547005606f406a815d02c604140c28da70a5204020c2c52d230d04162d485b10a8e00ac0de801f1a3a2d745dd810512cd058e0df81b9084e00ac01283c9077618ec24d8d47093a349400f81031a6613842968313168d0576179812d025e19c401681bf0372109c3a64101a46629c4080896681ab10e43a6402d805600b421c8cc718d2006c6e1402d8b5216c42a3802b07920f0c1e683bb005a03546638ce318aa3334293816281ab06f409a8c69190203542968966826b00ac09a8d790526369a09ac02b124a33742948d8a81ab00ac6348c6d177604142ae402d8b5216c42a3802b037e06e40de8d47093a04d45ee8d8b198e31a40c58925256a006c0ae8935115e149428e87d501aa0f6c27e802c826b16a42d885471a8e127401581b9037a04d40c28c550a5a29c44b380fd230d0a4e2968924826b00ac09a8c80825f019c09285a90b760f341dd83ad03aa04bc381829318c20a645364293875a353c0df81b9079a0eec02f80c7052a174c3b54185805604d600d8d24825f0eb469e8d5b150a35142938184825b04941798d39075a04b46188cc3005635d42d481bf037216c46af85470a5a00bc09a84271a2a007c394871f0fd21dc4216842b02a2114403780cd045604ba096c1251a720eb46618d7505e616a40df81b9037616c404b805d1abe151c296802f026a08ac0634125824a087c17981bf037219c46af812d072e3192138c3ed10e5094e0df81b90e5246a43f48277085a) (ReplayFast.packedGroup 6 0x941a440a1804a0cfa04fc0250555024601281d0811b00940cb4089804a10042c28a67092e1a942ca40858a4e03ba03fc30b1a1901b602f81a525e101ae003920e805f00942b084c509c2299c6768400805b0ca40a04025820200b40dd81bf004a016c0078199012100962d880250b76112a015c8a1186d009603f8089004a14540dc81bb020205a419b81bd005a06fc043806d005e00ac0358c2d17ce04ac5aa871d23521d9c39d827704f230a40fb81f305de07e4037c8c5021d01ae04480250a2a07540dc81bb020205a419b81bd005a06fc043806d0b5216ec042806f17f602ac230806a80df0754044802b01a604ac0df81bd013e01bc06a4089837a00b40df808700da30645f5802b037e06f40ea812b014900be01681bf037a00ba036c10100be06e40dd808902cd01ae0dd8447119201b403589b681131454012c025099e040a03fc3ad020100be043807e804b009408081bf037206ec017805f02ae022439487e901921144919842d1af10226080805f005a00ac0df81b9037a005c0648451010e300c3f58c0080d3138496f402f80560094080802d037e06f44a4923705de45640438c0300fe48ca012c025005a16a42dd8d56804b0404016802b037e06e40de805f02320cdc0128087138e0324063845104ee10b48cf87e3025e023438f4025805e00b4911810100be06fc0dc80c9011204640b98337013a00b401284e108820fe405081d5234a028c03483c51859028e0168117090e04040a183d5079206fc0dc81bb078606f4440888510f621bc436855909ea03c4118818305da1e1431e87ff096901a60808143037206bc0de80a302ee01a44978945127e24ec3848581030613d423980d6814716ec2d8844b01a90286080805f037e06e40168089092a031c08c823923c100be08085a90b621504044802f037a00b40df85a9010e16c42a0807f014206fc0de8883037224dc2d485bb014611844b840a1a46631b2017c5a90b62150401781bd005a06fc04381010142022403f802b138e1ca43fe80eb01fe037c5908c6c81ff04041d68a8081d706f401681bf0b52021c2d885410202022403f8236814306e40dd810101120eb40158025037e0f344ce889f01fe2774184891d13920284327402f805e00ac01285b70b5206e40dd81bd09d625e45418a0f01fe2d4c16380eb16710406080802d020a0044084802f005a009491184411a4d042601681050ba204242e281010b6e0f242dd83cd0272211417486a102690426082802d0022174431c863b021204941659188827308cc0ea41058b5200942db8101020a13ac081412587860eec1ae8108820b04142df8125005a04042db85a9079216ec2d883cd0c4e151c6a384bd0d424642092c63b005a04946a384bd23c20f242db81010d4200b42dd83cd0b7e04d63139190824b00b41e483c3020a16fc3618d2305da12f46938411001e064c1f741058c76478401641018202049408285a90b62150c0178357197e0cdc015802d037e06f40438bf3002e46a413b8273032104960158105005a00942d481bf0b6206f40928543005e0cdc1ab8d451b720c2404381f7026a300a092c1050b5216c42a1802f06ae0cdc016802b037e06f40928d3d1afe28d468c8309010e07dc600813584ee23e2092c02f06ae0cdc016802b0b5206fc2dd81bd0a5204942288461010e04bc8cf825304ee007c00b814517ed04be0158bfb025b005c8d541258d9600b2082c02d0b5206fc1e185bb077606f4082812502120cdc1ae91b5047208ec33c8461025a04d46368c69010e02344d8412d99c6332c663820118a9049608283c307760da4017835d005e00b46a384bd024a011c2dd83cd236a08cc11d8627025a0b1c3418845005a0f241e68b14825b18d401683c907860b4c23682ec824b0f241e183090c0a46d4176823903e1041e293842a820b17240164103a44600b2080c02d01fb138491140f3a4d2044206dc12b16aa1d6c07940d98a4e237a046c02b037e06e400f801700fe109c5fb407f82ba00aa016cdbd005901ce19b82d90719013e1278b66805b013c016802b037e06ec0de808d18ca041c0ea809700fe30c403980fd014b027c06a806b00df01bc439407380e6145402781bf037600b40468c65020e075404b8c311abe1ca43f4842b087a359a039c04f037e06ec016808d18ca041c0ea8097186201fc6af8d3900e6330c015802f066e02940a380d501fa1c943d3822704ae359a06ac1bf037606f404f892100da21b2052c02f066e00ac0df81bb037a094c07e809f125601ac441408d8056013c0398cc3031601fc0ea808d005901fe02781bf0376025c0428c3080e700b40278d5f005606e40dd83cd077623ec1d6835900b6017c0ea802f1862319495a87e901b5013e016802b037e06ec027807300fe3084663809703aa041c62a80d9251901fe016807f00e616dc1e481bf03760f0c2d883cd0776075404b8c35014a30ec262822d187a00ac0dc81bd086e4b1c4b280fd14dd029601581bf0376025c01681b902ae4bcc02f849d1832006c96c8c3c80e701cc21c843f1af501ce027802d005606fc0dc8073020e075404f808501fa1ca438f87e922c6029465f8cc7085211446678101019902960dc81bb00be23ea042c0850495027e0dd81bd01aa24a2039c02d009e01cc04f81d50056006c38f91630002)) (q (ReplayFast.packedGroup 6 0x12a416f928309b61fcc0fc8757025209622c9c01f003a3bfa26dc5b12661103e20784da834f17fc0d3859308010cc61988a2c8cb700546f846578036005c6ed46538b8216fc40f848c8c9f0ff42c582a508c1190e88385d3221519062ea90fe8c7f07f44234623a4b23912304c7ef11d1181621e855c82ab055479a45fd8baa422a2f5d27d11d117965b187688bc7440c2e990fe8bb7174c86545bb8ba63d2a2dbd1150ba6443a2d8c795232e4a0a2d4c5d5218d166621787308a8b16642a28f248b33337c13c827d2121144e21b92ad07ba127420185128b2b111416b458f842602322c6c2b3056e0252075c2d501d636ba152c2a524c516162e38664806b005c01a406d8b4a01b22c1c0191695045e0058116811712a40454581869a347a0f0c5c703c1065e02e81968aff16146a04577801235ca2b4c3411a35081e00482068ac7171c53f45178c660f22019c0331a850fae34c86290b8e197c1c08a7e86231a2c2c68688806b04ac01a42dd8c720c445a142a184a21e543d381c70396089c112831905420b741c487bc86cf10dc1288789255a145c3e787d522c620343cb8227044a180c0e381cb07120a841b386db0632474a0cac3f307d6065434c85a5189e36a22b0c25b24b5156621e8527230d101e1eb85570cd2101a2aacc530bc9151e23d84608a8b3d1c13d8f348a873d447a284391ced0e762ea8f88814b029493041ab9ec639e421f8f4682c316241ce8161035514962c68a3a8a3f158c2c180908a3b095c61b4513989617f40ca450f89c20fea210c45b0a76024208bc421022e143402844ff8c761fa439587df0f1e09445d844698c0a0c2423444f980c60d541f1832304850f16185863500fe0f142e2430f8a52273a17fc30f05fe0232279c2e305ce023217ac53f25e6213c1ac92370cb61b241d282f50ea10436359810c89c749148cb8732898b14ac5db8ad283ab1da419d81d48117022c91344c385c60bec2dc44c1905210f406987df0e824afa0bbc41102ed12d60648793019512c62588fb5094e3f22258c4a909663eba24dc3a30119080672284b31ccd07c610081f121b9124e31d830708d20b4a23fc45d081a0fea239c6990b7e06542f582c3043911b668b8469888a0e421cfc68b0d120e7c593444586ea1a5c6ca844488cf0f1c90085bf04ba0b0c2f5402d89c600b4337445b89361264226c4df09720242225c437230210aa223c4a90ff51116581808c88830c2491b43eb87ea065423f810e87cb0bbc55541778b920ffc0bb83fc87b7104420d8e2e836b0ffc6d283fc81e7164c062865481cf173425e862d07de0fac1fa40b18ece044201acb0d006900ce1ed8d3708220f9464681b5036e06c42228bf9002e03cc1ff83fd099e114408887650ec2471c39c803303f207d40f9870f04ee039c058886f018a317a079cd0f07ca32342228bf9002e0f6c69b81b5036e06c4220811719d207f4019873d0ece03ca220c44517f20f946469269093a005c0da81b1088111161ed83a91a6d1106611811087cb0f6c69b83e524450fb6394890c81cf11f407343e589d235542e98d4c87b70f9425383db0eb61f442aa43e5899e129c3b783db894e03d21e7c5d31c2d0c36148830c879b084c0ee43cb85c200ea056c01501a602b438e43c989c2051624d84970802299c2c2856102890f162e184010d1e16441cf8b28878713a4185868b09ee11321dec6331e610eee28786a0875b17ac52f85e6875317240c1c00b0af6071436c8ae70a0215a42c581830121078634c862914fe15ac33040eb873207840ef832701d50e5e5e290e4872b10e4935437995ce2e042bd4373887e095c301436f82da059c1bc895881cf02f4073436988b210e421442c9858e0b249534127a5f6049a1a4c43716a10a3e0b3828f02d50cfe21f825b24910cd627084e31f8502262e0808909350cce2e085bf058e1b1a194c2d7059e170c04f824286470b544aa803a863f18e40319237028e132a12ac4670c1e09543f8845a86230d3c36783a505ad0bce1da83c105310b2e90882b3076a0a62072c2b701c90af62c284608177116405d42bb8b92464447f8333055748049114025804a0e2a110c37304410aa62e483ee851f0e740d6427f8a260cd435042738cfe4aa2138c30704d7171c31781010b8909762df921e84a7486c2f4424b87820ed414d823c8477105404842318baa3f5a116c24f25b908ae56081ca840312cc25490c283e3129c86441d58f4e1dd40a841d1849e3ac20dfce9b086e3a720ded0d1087243120ddd04f0872416a0dcc585080100b609081270a1a00b20d7d22d193a138c06a85df0b0a05cc53385350121066e2c4858f008d04de18884e9026d06661aa82d6826f10041ff81f703ea178c09b83a90d19065e13182850479064e377833b04f61ea20c8c33b0f51060e23b841d07e505de2c583f308ee056a0b9c4970ef2126a029c41b00a5058e16b82d30d2e0dd4046415d8b8232742718088804b0094279415b804a245a0abc0251b0905360128d00828f009435f4145804a2c5a09cc025057904d60128c56825f00945234125804a0f9208cc0251381043e01284c0821300941354105804a147a081c025051d04060128abe81ff00943d140eb804a0aea06fc025063d00ee012803a81af00941e740d5804a0f2a055c0250779029601283948147) (q (ReplayFast.packedGroup 6 0xc443448351021a1c0a060c251104501ee2e8800b0826499c36c83a509ba045c28683fb00f6084409080c106d51e2e00480248f0f1f5c3ad87570fa21fcc399478591de1612372c4d50dca2ad23bcc20905d2009469d838d001a35823b7c4b30c911bfe37f83fc8edb18ec0d7476b802205da3b2c76520311da64c78ff48ecb174c80b47618a661dfa222c44505a51d663ac8f9f200242241aa807e8eb31d647b98ff106ae01fa3acc359063e01fc7c74387a1023fe418f90b480a30e1c0284755a41202323a8cdcd1c8610e4726474d849e45d239ecaef02d91bfe26c81188c8f191c84545918b221bfa0a4c9610e4501de03b814908551cbe693842f093a10ac263d1cf24490dee9118b850d950d8e1bd83628143173425e8cc901420fba25cc63b028911362d085a3098d029625c844d014a10840b983fa8e37267c0b5471582563942387c6d31eb907560b881d48a0709ec60b45018a023b8412790628a03095c36a8e9e85870b0c2f08c0707f9038600585030a020382385c5ad0b66131c38247098be226b429286c48e0b10341f7847724c51b8620885c90aa9147e20880e6896b1e9c3a2916681d312d407492ef07724882162c0910a3e1b8215bc0e91b120b141e39278853b48ac02f829d01920adc98d47018d96177c08c46f987020b22352c7e90d491b7619d86dc8dd7044c57a92828d7f299c35f83fe8dcf006c00b8ddc8dcb2bd408946dd8a56234236dc01b003e3c2236bc2ed05a50dd616b837505a51b5612d82511d7d1b3e1788aaa8d93005411646c783fa072235fc417012109d61d0839907720ed413a823c8ce345b433846bd860e0402195c3ab06560eec1ff46958ac620b4625465f886e180a2afc62f05d20ac41c582d50ac61a7c6be448987c249343e782d922c632d41c643f5839649343ca849d22fa46fc6a341b38366157c4b7427f8d4209fc282812287e74c6436d43a587ea36ac1f943918a522e8424443338b7e18e41a78391071a0e9419991b6847318ec0b181f705ae08e42e24647a12e149c846419b8336233211fc34106fa08fa2e0c5c10bae175477745c18b823ada10dc67f043517062e98eb28aeb0a141a0808c83873a0c1a48e848373139c0dc415d85aa0b5c58d8325076a0bb2037ced702ba070c2e08eed0aea01ba2e0c5d70385143e25284d524ed070e758833d1dda174c774415d8b923b3a037c06f1dc2057400f87290fd21f541ef84030bae3bb4287881b00f101be0ae801f00de0fb4775415d8b8205742bd8dcc82bb01bc775815d1dc2129474481c303fa0ffc201806505b20c545d945c19d1213a45d9457580de3bac2e0849d094a15d4770458389e61982037c63d00dd05760ae8e888adf4ab421b8b1c8ab718e416b8aa90d910d161da83450ea21b2224cc6e50702200a246c55b136610021d7cd47071a2df40b5431d891a1fcc5ab8ba08113138404441c38b963a8206fc0df08622b643e291ff24a2070c34a83af063a1b7432541c38c92191c1b686dc81bf1c2c386864680df070c4cd86d50d7a1afc2df8583116e01bc45a805d01be0a2c142856f0cbe058a037c06f0d9e1b1c2c188b70d7222c424c86bd0d7e22cc40585c101b620548d4406f8d9e1b1c2c188b70386266c13b81f703e60bbc0fc86b9116204ac5aa80010ece1ce403746cf8b0622dc42486bd0d7e070c4cd806b10d21c742c188b702c61ae417783d31161160e35e86bf1156070c4cd85c10b061b1c03583b110d2017445a87290e3a09e48d4833705ae0bbc1e988b1134a1b5a24cc1c31336126445b801d1156026c40546bd9156202c21c81c313361af445b801d01351af640588ab0872126640581c3133622ac35c928d1161070e4598499116e202445a86bd0f2a1e9c0e186e70d7d070e0e186eb0d8e22ac40586cf0136005c45841c3893222dc37586c7101222d4459880b0b821b3c458801700021ce406d816317720bbc0e18b9522b1036e00b842f22d6276406d824707ae05bc01a80d1012d1b3e24c86ce8d7b1bac3638499116e2e6c35e46eb893222dc40488b5115622cc40591650d861afa373ca9d15da03b2361c43908e24a5c0fc87a703e609dc07644999156202c24c80190d8e459435f84390d8622d494b86e68d8722ac405849900321b1c8b286bf0872007c458815d10ca247c36144999156202c2e085830d8e459435f84390e5234943f4849d094e219424c851519f11b9e3d3879511662a740f380ec8b0722cc40588ab03fa170439487fd0fd21c8c000809b0ece1e3c2c181c908060f5c16c83ff07fa0b4c267845105de10b4089851511623274245886488e310e42388a9c8daf057443246d58036007445886cf8d7222da363c5c71cc1088e13c82228d871ad443446bf8b8e3baa35ec8b10d730c1c0b146b58b8216fc031824509f11ace2e086a78e3e1ca43f186a58faa475a347c25b19b51a3626a896c8b2b1654169468b807e120c074467f864e0cb468b46798ebe05c428c872888870ee42214671845a2bb454e466988b209f48cf433d8612058e6ca85c1067a058a332c43d02e22272330c8030b72197e17b808c8437086c04640b1831604ac0588b548cb70cc409d4657a2b239b2094d29f099e04a2221c2c110f103862d5850701c2110a12cc2590bff007c32b425984b23be400c8dd684b3007400d865a8253) (ReplayFast.packedGroup 6 0x17542eb91108eb3175c86546fda1961b3c7d046ed8baa3d1a344c24f0d12072a35ecf5b018244d2244d17d0859109e127822703960cdc16c85fa8787093c21c84888587093c5dc40558786048402a408387fa06d42c585b308c101561e1805505861ac4041432f8d422cbc19782d28767198c50b845d1b120ecc21340838d96488c2c580830d7a11843d0851f1075020e3658d510106147c15d46bd8576488c365847b19c918c631891e08d630154161868b8be248d22ecc52711d1144e0fc86ec85871d64161432d85be2762161c3c300aa0b0c243832d24461724208817705761b2c385800f2576162c5ad84eb0b562af4927432d865a01542e6862f0be61712161c32d00aa0f0c28982bb0d964aec16181f28a271734317851f030617147f390031c0e406c35e82510a263dda1b5c4d5262d0cb602a8639078611142ec815b0dfa0cb47f6902f02521e32196c44506d61a2c35884d509b607e419646fd80aa18e41e184450b9a060c37e878d9fda40248128f7d1c1a1c5e12885128db7093c0e5468b9ef202a47ba45d982b60f0c02a868b0bb212e2345d003203e4aac80d45d98c7210448f086cb0b060aec233c467180d10ce29391aa86931fa467c40558eb2015209ec2891645015648280550279051e00a8b76827b1e34809405580aa051c09e83c28417083c41f892708362b9c2e392bc827b056c243834901061e841058f7d204a04f438b420b890e0d2404187a1190e056c10585d30bb1082e8138f132496383a041c433051a01843318a170cfa2d6c002820b05860c043aa930110f20d040da823d01061a2a1a4c15b0db6056c2f9815f06911e8e29380ba8f430bf42ef830716b61aac0a081228f27005c5bb43498ba640b46179028867b135400b9232828f01541e1833d0be210cc94089270be24a040ad844506ae010c31c85fb028e0b6402e8793094a0d243d0813d25b240923d0c50f0d1a005c21b875086933de41a48e7d0f33096c9264793a0463c3c7058e95086e23b219ec3c302b60cf436d405580aa1d6609083c28c570c2402144458c720c1c2228b40859301741d840558eb20f0c315890505920154809413d802e006c7068c471e210156812815b2062274c41b8055109a40ba072c20f1949015631681af1efa0fd425c8101099e0bbc17b813d22b23834107883f08362b9c02b805508fa02f400380e485930b243c6c5d3201d0b261e1890502b60b2431d8493047212e417784cf0ba63dec81091590d4e382400d820f0cc63c323b4c083068208f2164c15b0ba60b221fac62d009101ce21c824f2532089c03983f48d670054353462b920a0f0c0ad862b0d661d6680f85d320391ace06a89270eb2404c8128f7d1c1a005c36d86b30fb91d66018833c859340842729004806317c424c8597059200c2315c3c3120a056c31585c723921b6c31585c723921bf60ad833d8ba60cf236dd013204a27ac80445838ca2171c8f584b901ae1d8426f83fd012211ec2f4820b0b0515ce3f3842c8957024420a84dc8787056c52083c309561b442b990010bf23ff42088527174223a2368c3c31fe6056c25585732002258c7fc457387863fdc52084ab0ae51a660a380428957290431883c31fbe12ac7f985c91ff21ebc7f88251161e0ea47b98e010a27005c5dc44ab878629047ef815b0956144c34c8ffd094a087c31886a300861d647fc8147086e018436d8d248d33144c2f886310091144e3518cbb196e056c7f886991ffa12941508ff889570f0c7ef86a3197632dc520815b1fee144c7fc8ffd09563fc4044c0890f5d1a660ad85138b8e243c7f885131ff11a5655c88288d0b096c633463f803236621e1c5d50c7e0f0c520815b0d0a3fac81683a90bf2149c704902903fa1822342c5d50b921ebc7f5900520420ea41288c671c1118fe1e18a410baa03f480e45f98752104405a439f8c6a0e7c16b43c387861da22b7c6990c5217e21e1c3c30ade056c5b585d50bb3258c81043c58ff24892185c635061613a411785d9078917e603f830b073d15be2b78a408ae718cc2708173129515be28b84ae87871da42b983c3120d130e00f809a87871754520863102b6130c35183c3200a281c252902119a6335c150d2ad248a0a82289c2510add130e2f8835700864a0490391b7028e1a1437e806114ce2c921e1c6310092130c547847307862684201856f0a26094439d8e030c7e3dd22b9c695095f175480e44ab886e0a84922917d255a0f742fc842b095612bc232857323751a5652086310791144e3e688190a2515be21b8695093a15bc92686d105b20d423b4c5d5201d1d962e391df09c229ac35d80468aff000c0bb451f8822172425e851f0d9615fc1f74703885e4a6a37fc01916ed1ac681180a9200d1a268ce87b68a1b1c1405544ff8e522dd212ac57304a91396128843709c9051e1ab814705a9139627f84890856127428a8d4689bb1bfc1ff43338fba0d5c1998b1a86d70dac7f043eb887234921b5c0a91fd10cf681080a92009058e0b191a28247047c4c1812284231a6431485c924460cb467083d109ca082c108810f07d50cb636581f3257623fa0adc15b0ec90c468f5858285ff0cf48da421185fe023435881f682b71da4090c6350612165208bc4f31ac90436005841307fe0a94272815a816b18a434c80b508e636a41db8327065a)))) (q (q (ReplayFast.packedGroup 6 0x125e00c849887e70e441ed83f316d209446338b9887e70ea4247439187b60fcc02a84970a520e4425383d9096e007c27f8780896f14a437f8df88723015424b84a7083615ec2678390892f18e424b8b6904a2319c5dc8499803e37da24bc02b094e45942eb8a9f151e0d244a3889305be44921f9c05507e6129c1ec85d706162eb2232ccf90fbe1fa43c7872b084d0fce0f1802e87b711941f9802b00aa0f6c1da84a707b226ec7d3446588ca00aa1edc3b5134a2f4492c83da88cb0ed40f1830b16150fce0158a51076b01840d9422d845a079c54e435b8032378a192cf3901aa3bea16dd245232e0b6a17ac18919590b6e4a9848b07c20f7c2b8855109de11ac298429b8752373a06fc43501bd052e214917707c1014e031835b182632f41b8402b80a6052c14d802b00aa213c16c86390baa3d8c128823f03d62ee214dc02b00aa0c7c64c414b8056015442782d900f20c7c0a58aad04f208fc5b8414b80aa0d640a5807f109e0b6418f829b05b609e42ea823f22923f3495a863f0ffa1f5439980e285b7007450885d522d618fc347806b1c6d0a6e02a8359029601fc42782d9063e078c14d82790baa08fc7e685f9151e441c72f84a713b10a6e00e81e3142217542fc92c707e5052e02a884f05b20c7c58382790baa052c11fc9e504a229920a5c5d7229501e696f853f05ea0d6424c855a80a7150c01580550baa0c7c00e91a1029500be1858b18805700ac03c802f0c6e06bc052801903c602240299259047e1a9438940538c6e014a017c079005600bc0f18de10c6e02940d78ddf1bca0964353402f8056029403c802b005e08fe31b81e3035e3d1477e8089003e2e0c79a402f85b601e401581e3005e11942f8859700860c9424b82ed076a0f0414d823e892f17c431b8048805f18dc27285d7005e3d9a232c637035e3cec52685f51df50b6e03c802b0c6e00bc16d43bd8c6e06bc0448df91bea13946f94333835e37ea0a5c14b22450af673186a71c8d022604483328297279c8694079829600ac2328079014b18dc2e480fd0822143425e84b7057602943128c070d9501e601585d7003a1c7c8b18637057a0ef42d485f1009201e401843bd8baa279c88342bd803a18dc353850b0b8e2eb403cc4e100f20ef424b85b3057a4be2285c6370b8a2eb43b284e100f20ef424b86bb0a161a1a27dc1fd2661119631b801d0bae11940c587230ece051426784e10e2a0442232c637035e3f0c6fb87650c7e0b7c7e044198baa4442017c3a900f2138420c802f092d052e1d4802b0c6e078c27d801d0e52119431b81af15ce15ec22884cf09c2052c29186a50df9052e00e814a8a4743943678fa6829709e43a591a9029646aa232c4650c6e078c27dc1af0af613841994465803a18dc38f9163035e2b9c2bd8451099e138423289e70a4511967d186cf21ad071627d84650389146e64a8e50891f175487b40e3a20e0ea472f40539ea22e0c79b402b80a6123c01580e30ac23ce2071cf4f1eb218e41288c671772378c1d485871e85014e247802b0ac2146a003c00715ce15ec029858b01c5146e00e87250f4e2ab44f38b70891f123c015851b095a1bb42ae801917a2175420d8de68abb15742ea84371ec5146e2b08f511e6e09446338de1075215ec7a084cf0a361ca439286fb0ffa1e9c16c8ac7044e35a47aa451b8b2613a416d448f8056123c28d8599801e05da28dc51b0ac301740d9451b803a1c943d3851b13ce2da2291c7531f79146e00e8723232a00043e590c10a361ccc86a451ba502175423c436d8a5e12741fb842f0ab906ce31c8698805706cc1b6802b1eb2146c1d48de28a371a1473a402b86da06cc1d48b710f6e2b5421e802b17210db60d9851b075210441b6801917a237821b6c723232a148c1b68e728a471c8c8ca85230c0a150e2ea8f528a470db47a8451b8366007439191950e4a1e542ea851b06da3b6228dc3a906da448c2b08e4e895b10445e84465893a16621b6d239102506ce0d9836d1d9a43cc7a190fd003a1194000436d86da3b2c738848f803a26c21b6c36d1e823d1421e860d0fbe11963a0916886db00741b6852919b218148628723232a18e41ab82d505b2123c267857b0c7e390a1f9d2810be2431a1b6cd6f0f4e007487a825b13ce45ac86082d90fb90d262ea8ed885b7175c7ab41b3836600741a48e751e9e0b6c4498f5885b70b6c7ac916925d233e216dc51b0a4627a421c8c6b18de1a8c2568f5922d2096c3a187450e821e4440e87df0396180432f882905b60fca1a4c01d19521f1425388931ea106f616f86f4836706f43db81bd06921ca43f48cf90872349454884f50e521fa400087410e4a207435185230a8620a412d865f10c64704232916b06da19140d945439eb20da489a434980021d0476a817110c6446a111c729069106f60a485290e46465439288370f4e06f473984a71dae279c75e87bd06ae243c16f8652837b00043e587570e4a1e9c25383e10f3e150c3cf8529037a217c8c682d90bf60cdc1ab822321a906f68c682d91aca0cdc1ab81bd0447093c11147dd86ae17ea3e3cd9908111f1621c891e8f7b3af452a8eda8f6f1754771402b84b600ac2b0436f83120dba3a5c01d04f21d2a065c27701951ec62ea8ec28f5f0b6431f47ad9cea10fc7ac47ab9c66395c5968e548f43006400e8dde8f1b) (ReplayFast.packedGroup 6 0x127414983c30b810a4e7c88a791c3d01be037829300a9055e2b281571a8d0a4e28b821f01420a4c1368abb1a8e11dc25c84d909990a4e28b80a10972133c10f83fd15ce0a4c23bc5f302bd0a4e23682ef09260a4c19984c3155645646f643339fb22aac7b642938c76100c23682ef09260cec29682930cd2174c78282b3a2b237aa149c09705263c0c8ac8de685270a4c7ea8333231e1e0a04bd2b11c8901be03780970d960aca04bc46d06020bdc25c84df09b2145c249863b08a20fe4230847d08f610844938477012d108618082f70a61025e17784cf065e17b43aa8aa30b5e0dfc04b84210ba6116e7c591591c31108678e8ea31c2e130483542b388da0c0417b84b906ee137c26c84cf0a2e124c1fe8ae70806105404885351a8e12742b68169066e0d0c3aa81f304ee08a43d3924507be3e0c53c8e12853f108429a845a80df11b418082f709720ddc26f84d9099e145c249863b09120ff43658ae708061054048853507e612ac6a3832f093a055c2b68169066e0d0c082875503e609dc0a682b30452179c3d3924507be0a7c0378f4d08b21492037c06f08b216ea14fcfb314f23912037c5b70a7a0a7c037453d84a21b4c56d448988da0c0417b84b906ee137c26c8517092618ec1fc846108f6122459785318b8e17a43aa82e715451226228847b0bda07e43aa834315460b641bf81c902d21e5428a84888a4b392476984c12219148e07e80a08a0342e42328f2c89ff006c4c644fd8ba63e2a26ecdfd002a3c12261c5d31fb912f63508b2f25fd12de9438df4896b174c7ce428f8ada0a3a255c5350efd119e3098aea88cb0cec1494427a4461b2c25e84df0e0a1182050d2230d96137c1368cff08c211ec05082ba87e7016c2d0817b0a6a0a3a1c8c45d24c50d9e7d991a51d150d2672b91651dc50a7614e8e4e85b7020469542a180be457214ed1651db10a6e72891651db900ae1c8831f005503e626f84aa80570e4403c802a8157093c21c924c80672b9c20d80aa805700cc01580f882f3469424c402b80564694015839100be4574427849905b218fc0bc85d5053505e644886890233007c6fd40f980660e44015805f22ba0fcc8d2811901f21ec208cc019003e12646f940f98e521fa407c86cb08a220a471a4081833e0a72019c03302f2020472080f9072102061c880f91c66392c4278e5505b209443a7403382f200cc1c8808101f31ebc427408180560e4402f8e2f0c720014721801301024bd45c1403382f200cc07c802b0722017c0028013094e019c0a186a3109e020416c863f01ee007c6fc8bf117da0a841b3411585b2213a07cc03302f200ac1c8805f000a004c02f8005109e020416c863f094e48dc177884f05b20d6402f8e351be630ac00f87cd0faa1d8c3af80f902de23ec116816b031214dc08a84cf0d7d00ce0bc839100660e4442782d905b502061ac805f033e177c42188fb0a6e020408c8a1c85b718fc25387351c9900ce0a186a3006638c469f84a7109e0b6c16c87950d8d08b602f853d034a059a0e1c7250f2a08b20bcc349072200ac21381790056070c1c88465109e0b640358e87003e14048b541c3a2ca3afa0bcc02b072211940bc806b0c723a0c00f846682f300ac1c88465109e0b640a184a7096a03dc00f806b15ce11440e1814a81ef1ca4391916b1a4a1f543ad824d086a10c41ef80f701f213f40bc877d0f8d12d603587b088cb01ac24c442780ce126425a842721863ebc127879d21fd109e033849906b2017c21c84b7049e119421385150e8a49fc0b544b789863e9225ac4b500ce126442782d9096e007c7d086891f6512de42782d9112245ac12d90c4896b019c24c884f05b210e4253924d0fca093c12d8fa686930e441a4802a89330d64427805f033e2bec1bf88fa8693213c24c91650691126616c8499219e1a2488e4499893212d434490f6896b093c253924d0d1210fc8914499a1824344253843f0f310e4601583b507210ef600c8b9087230ef4052839088f3093c25a80ec87230e441de83a90c72175472b90db00322e0c89a44278f4e1e5421344679d762e0c76743bd80560ed424c8637028a138406a846708f20ef425b8758877b18dc0a284e109fe0ef206bc76101ae137227fc0190c6e1a9c5da43bd8c6e051427081e3077a007c2eb82bc893300ac1da846708f20e4424c8e412186006431c8b8321f912661c8849900321ca45268b708933395493a87aa88cf0e44015849915ce106c2bd86410157117431b84dd09c202ac299877f0ad613fc233825c89ff1b1429286cc8933015423c8391005613fc2f88ae7083615ec8b2928108ba12642ea8ee313d244f2286c4ef0d4e3b0227fc47900562b9c20d857b08ba117c27f863709ba136427080ab0a661dfc2b5850b865e0b742df855489ff2b9c228802b22ca0e44556850b0a0213fc3f48a4d13de10a2285c02b22ca0e4431c8501177113fe3cb872b166113be39487e9087234a467c44998c6e137427080ab0a6615ac38444798722078c2ea911d0c6e0f2458c43f383c6175458c84790c610f6e7d892ab1f6d0e461ed83f300aa14a41c8863909322a9c25b86cb08a246ac2168019003e1fa46fc8dfb0e562cb225bc4b7003e17545c19106896f3ec46fa8019170512661ed839107e6126402a84ad0616106405489a524b2390a24ccaa700a9)) (q (ReplayFast.packedGroup 6 0x1a62e98dce8063174c889402d805a01a40188633035e035478140fd8c760e2c17485cf071a0e640ce4069806218cc016806912d603f41fa403180621c64016c5170aba148c0168637006200742ea846a805b145c03480310a7a00941748009071a0e7431d8c9d02c200b21cec38b05d20e341cc85cf03c618ec0cec313077e1ba467840698062067401580690b6903562ea803080d300c40ce802b0ad603541ce806900aa0074015818b0e3e471c2b6856501fa41422b6c01d08b2284a2b2c02b0c6e15922b5c031033a00ac5f14565803a1a9c2ea906a80f33e2c03c8f86833b145c0ce8564884f2554176419d8a7a18ec018855d084e067400e8b0704f217548d491550676015483a8279003a078c66c85d52352170419b805b05aa0ec416c863f1cd1067631d81af003a06741fdcfb70d4e3f420cec1e3003a0fec02a819d17c10fee31d85f50fd21f541fd91190d4a453a1fdc63b0a5a15ac48c80bb099e11441fd9110833b18ec0d7819c82e705cc1fd419d89960d540cc82d916360e840ce8d0a8a7b148c31d80310aba00742b68bad0baa14f22b6d1150d4e45322b5c52d124a472c55545658e3200c22b0c5d704610fd601885d507ea3d1a2aec5d7006115462e98fa885670acc8ac85d31bcd151e17b83010a021be4046453fa2b239a229ec8e522210fc61aa806307e215a4577453b944602321fdc66f13fa0fea298c63b06aa132c03184b716360ebc1728ae90b011396799801b1f3d12f631d84ee896f18ec1aa819904ea2c6a235d1110d4e452a12ec0a91e3500c6018825d0897172c104865123da07cc28b877925b612f467085e708760b940a6425d8a2e0974018876b0a11097628b825d0eda0a4a12ec517006225ac2ff863b04b90c96006802481131dac83e4047971e3a3a018c0470062022203cc0a91f0100c610580a501aa18dc0188079064a3bdc6f786b31f050c9601880790416029431b84ff0d4e139478b407981aa3c6c2728f868063082c05280d50c6e01e4225803113d6094425b8bb8806301e422580a501aa00c42988fa08063082c06a84870a2e10dc04d85830062290c192444b81aa11a45ce407984160294225846b0a7601e402a847b1e6a14c623485308a7718dc28b86a704161b9c298c5830061112e27284690895139603c805508f712e423684cf07c911ae4f588250e4a2e6c00d8dde8113011c05280d508d63e447cb8f7f011213947c7446b808e029431b847b008e029406a846b00f21b4429884e51e4a25748484531a15e277c795446b8c6e0224235447ba07640d423d8f1488d7420483e847b1e450e3e235838e807b1c3401e4525864e1d52221c2b508850abe1e0858c81d718d407541ff855e07fa0abc5a102ad084610885f88a1b0a2c2ba40e18b660382058c015016114068f58660880f172c47e402b838200aa1c7c4f5080d06c60d8838e832b171c0ca44f99c4e174c71544ab8c5a12ac0a280f989b203e2213c5c9084d130e2a386ca896b0aec3708c07078e1a82249c9cf1bdd12262618fd888f74ad4352444b9ec6174c7b34421a1d6174c878428fa2b238ea136c2ed06fa092a050c19909f20e841f140478c7609b407e8047014206bc14780550752096439487e907920fce5ea90be879319ec48c428f8c7603f40d7828f06aa018c0cc8b1b15c209d2147c63b0be64782136c63b0792011c05087070c7606bc284863b0526006c12ec25d0ba61a9c859425d8c761a9c857421d8ba64252050c63b035e12e428b846d099e0bbc050821d04ba015430f8aab1885097628b8bbd047711b418084b909be194428b863b035e018c27c828f0476097210ec5170c7606bc10e805504da0ee428b863b066610842e9820b1ece0fcc6f544218c76082c1facf631bce0fce00b86a6866716ec7a3426d88da0bbc25c84cf0a2e18ec0d78aab07ea0ff4228826d1576351c24e83f306663ee47e98437255a45dc51c43f392321f7c3e583f3255a2e721fac4b9099e11b41778aab0a2e18ec0d7840308360fd46ff8fb9002a1a9c7e943f58a5a0fcc2258b9c87e73ecc2e98fb6843b11b418084b906ee137c32885170c7606bc10e83f50122105412e84f907e50fd629a83f107e73cfc2e98f3c843b0874236830105ee12e426f86510a2e18ec0d7801b07e60ff412e846108f60fd425e85ed03f21d545628aa287e7087423684b906ee137c328863b035e1054048853507e60fc400d85170c7614341cac5db218d087623684b909be145c31d81af072a097410e83b99e06174c782425d87fa118423d842104b90e562e286b5046f306c7d4421d897211b41bb84df0ca218ec0d78403082a024429a83f307e23a047d48fa108b20e52037c4b314f1011e037863b035e087478a90431efe119402a863b035e3dfc78a801b0772011c2448515046d0ee62708bde843b18ec037821d00aa051431d84e1035e0a4c28089df0b4d0a4e25a8f98843b18ec0a2806f0526138426f821f08c211ec23b82bb00de0a4c26f846108f60fe427084d90c7606bc19785ed03f219fc1dc821d00d6124c284d095099b174c848449389ca11c475843b987720f0418982ed1a2d0a4e3658293091319bc02383fb0a1214ec29a823a85272b9c14983fc88fb42cc1e1c5d3215d0a3e29a828f1a8d0a4e27084df09b2133c31d81af082a024429a83f31a8e) (q (ReplayFast.packedGroup 6 0x11c0a284cf01ae165417780e908b600f405e8faa807b01cc14740278c76011c0a284cf0066035c0139041214238ac7ce801722b2026c177932501b5009e016863b008e0514267803301ae0b7407c85ad02ae15342ca830105de12ac1af8343068a01540cd845b007a3eac6fe8fdb1fba3f5c16f84b3004e05743d38615162100f614786570a7e00f400b8e6f0a5a0edc0aec33b0a5a119c2b9403d97721ca404d8cfd1512092441c8431031a063c01e82df0edd035e84a80d500d30bbc2ca4033805a18ec0a280f90ca2011c4b59165083601f4019806902ba035c54f415d8b5a18ec197816102ba0d0c1a6821b033a17b41e3862681af00b431d8145008e45944b580f90b5a055c03e806908322b9c22885c7077e1dfc25d866700aa145416c842d01ae1f7c3f4878f0bea3e2c36d8e8c835337f400c83fa81ef007c73682df096603da0cdce5122b23f0a074ce8d22b2374a06bcfab20963b1c2fa802b08721fa453190f081ab03547db4069a10e4254850904100e63ada023c5d7005a01a4962863b008e01844ad84b909b2137c06585310b9603e42d68293019b035c07440cb89be00b44ad92c50c760a3411c826f076606a45064047852200b403492c50c7619442e5896b028a133c07c85ad04060a4c15b819b008e017c29a8d47075e127419b80cd1cfe3e3c21c80ca819b00b414a843914f23874065d299029608a422880ca808f00b4962896b0c760514267865101f216b41018293033603340238f9f1ee639fc1638f9a808f18ec0a284cf052a10e416980172566011c46e87e314c642f2169ce2d1c0238a4163c52d0966368214acdc700de3ad2149c4bb0abd066e7c98e2100de427a06bc3f9065e1552066c02d0c76051407c85ad02ae137c4b585cb0ca24b141a980d70a660adc2ad850b069e066c1fc80e9019a000c14a921107990a462eb802d00d24b1431d865112d6051426780f90b5a080c70f8f911d56005c31d8a7922b212741778d4705ae145429a83370ee63fca101c5cb25b6082492982030ef21a842f38291011a0b9421d426fa5b616541018105060214ea098c52d06764662034c5d7026201a425c802d01f205fc2d684df04de0a4c0998b18852701f458c426f80aa00b41da863b04de04cc92a83c30d4e005c641426f805a4594573807d08a2478c13789190fbe174c2e08741215e05c4431426f9d7242d4100d1690e8e2932098c5d700d212e401680f9026205fe31d802d06aa132c1df8343084d04c60988069097200b407c85ad09be1334099c02d00c2001414682390cc606a406383010a4a1da46c4413180fa175c2664097803e12f203ac2e305a501a62eb806908da0b7403a802d0c76051407c8097026214d4641863b028a133c6a3849d14f20a4a098c02d0c76051407c85ad02ae058464185c70976199c16c85d31f3240f484e801700e6026c06d8eb2812f01a42664075961601a623682dd005a18ec0a280f90b5a055c2a684cf0ca216541778301091a12ac1af8345065e025c1a180550a3e01a431d8145099e04c403a9159187d04c62e991591f7d01d631d8145099e01d42e9833b0a5a04c47ea84b305be009c41b88550c9219b435741318a5a0cec00b8b9b177233f438f809b10aa092409881330ee210c4357852102a501d62e991591fb101a6016863b028a03e41a18055192a0f3c31d802d0b2a051407c834309be06a42d68157068a02f4034817f0a46174c19d852d1cce080416f854b260a01d41638b3d0cda2cea03ac07504dd152e2a582c70d022cca2a5cb6d0cda2dba291c5d31cd5147e2a8915919210d0e02f8535068605f60be816a89c3174c86943458c76171c25d82e70ccd0b76016863b028a03e42d6815709be194406b8533065e156c1a2834f095606741e3867f05ba16fc1d644ab8b2a0bdc2928a190119058631d816102b91256144844303e5025e2e9809688db175c016916500fa17042668c7b161601cc8f1407d88362b9c2bd802d08da015e107883f00fa015a14fc25704b640ca073c00d14e50296052802d0ca20e4420892230956138414f849501cd138628f84ab805a19441c884b50d9511ee6138591080111e621b8a6281cb186c072444b89660cb21fac01715c90efe255802c876f184430a819080a301448ae40bd887211c4576847880af02f402b438d99f210e48c0405180060ff405b8050866b174c86b402d8a2e00b422583f4805b148c016423b8baa43aa0b9c54b109900b63b6802d02e641744c8802d20ba11a453e4173847600b40b98517225505ce2ea802d02e615ac11dc38d02e700b423481af08d200b40b983351f86006c234802d0476435c31d8b83224d0cd6016817306ba006c2e9802d0476434c31d8b83224505ce016805502e6417478c8f8508f626420b9c055005a0cd42b283bf076e242495a87d50ada05cc270912b0baa42820b9c63b02e515b6015856b8a2e42822b2c335071b00b43358b18866b00b423484b9071a3d5c23d8334871b00b41c684b90c76165417784cf005a2aac1ae455d8ba643da2a1c5d3226514f619d8a3487770eec2f3446b867646a21fac02d16310efe2a18f26876f17f487b439d973e3efa1c6c5d31ea50d762e98fbe835f3d4c2e98f56833b0c4c36b416182c20e6418983bf06b9057631d815c82c30b4c1ba82ed076e0d7206ad1591c8d) (ReplayFast.packedGroup 6 0xbc497540f7817603dc0d2904305ea40da0d2c09f024206745e58a7d0a4e2ddc02b84ff05c637ba07bc0f720860dec81b40f78176018c1aa915d013e03dc0c88527033a2ddc27f84931ded06760318355060e2d6c0fa828b065103de031915d15c23c8470d8ea720c2116407b40bb8176296405d81758242296a05dc175033a069405d85d50327410c1638b8d1e2902ee32e85d50a4e3c542e99041161e02ec7bf4175833a06a40d282931aa6015404e8175032603ec32e833b134a1ddc39585ef058e4664297821b0471064e118827b0616064a13dc33b0baa410416383348463410c82b84a70e6214bc21c80191d4e459470d41759aa601540ba80fb0cba2f444d284130e5617bc70882950e5105d632e8175161e064e4d28f7f0e5617ba0bac33b0462064c6838174846341048d2898104623a5a0d4c1a5013a06740d480fb075e19742938b77003e0a5416390351c22489413d821a875f03ec150865d0a4e2ddc00f8239852a38420d4c19d04720c2c0d4427ba39e33e211cc19d05a506964c8819d832206740d2422f89aa21020d2c1b10242174c78f8f8b177e41ea0cec191034a09ec11c80551aa6027409089a50eee174c0ce9199045e1e4c70c42bd8676238a11cc055024208e47c68f8b067604ca11cc121134a1cac5ad827716222f2a0d2c191024248ac11c81a50ba641ec15e8527244a25fc5bb8ba108a2005c052803f1c3108e60208121054246940d2839b08a208e483d82dd1c3108e626a884104710e6e200806d1a5508e626a8e1b22b2005c17792770b2a12a411c41a58082048427e4041a4560694183819f008207d213dc121150d06c61838b5b052e1a5c1cd82ce8323048453e41758a4e09ec19d85ef03222bac33487a70de61bc42298775232e05440a98ad302ea128429e81b084c70b9c279810304c6342a19ac33515a5027e146809f0b860f8a1b6c01706d90d0e256834286bf0d7c2e9906e86bf02a482a82bd12bd0d162968cf9123646621a1d0451c2a40dc13d801923510cd63fb885113010bd681a82c70d2640ea171c527028e3c5c25386931e350b76293879283af00540eb42d38ba62f8c82042c7894e40d215ec4a720a90ade2b38540855b289477b42958032005c7bf42938baa40ca148c2ad16b1027e14681990996342c180809f0cc509b6031835509962554136428f801e47d2137c307142d08e6317907884031bbc2968200816732c40594231a39a4662117cea522ca3c7a10dcf1522ca3a5a107c4f311cd0106020811e8407458c3f180f884030cec2b941bf80b603e20ddc25722e906a62ea8f7e834b0bf4183819f25c6216a0ced07b06763fb203ac2fb00e9066e39487fd0fd2104491186cb099e11440cd418f802a1ca493b87e9031d066e245818f8852127421782a8831b148c737417fa1d6032476141618c221ea20aed0f101923b1a0abc527028d051613e86c88103105404041338a4e1bbc9af8bd30ae5046e2ea913c81b7036c11740fd804e27b476640f99056116413e8cb3139903de00a80ad05ea46aa074c2d90b0903965c780bc81c33d6c2e98f5e800f030c00340dba4de102a06bc5d3223903560358054819b093c11340cb9cf2006c74540c98a4e10e41c692af0109030e2bd86ab0d06039205ec0271dc502de21c9270814b017c0138a1d080203240d28d2a812f009c83240878016104c01383ff07fa162c070800509d6030c05b81f70236021a02bc057000d01f62bd84e91631015e2bd841b15ce015c35540739a620f82003c0270af6106c5738c870d56083c41f811b000e27ea037d0e70ba643b2013c76d004d01a619a90d2808f0064735403da5822ea2019c1bf1d41009e28b8026805b20a40dd8428804f029431d802d0ca2051426f80f90b5a009c03083b5006600f496280cb0b9603f429880cc807b00cc01680270c76051407c85ad09be05fc0998b19005a18ec0a280f90b5a137c019802702fe04cc02384cf007a01a40d4863b028a133c00f80010d4e0af404d873920de07f442383d714f101a67158f9d13ea42ca01ed055212a391c06a93270c7d00ce016802700c2011c010896b22ca01f425b8055006643e4850905f1f860a6c893801f100900ce4b58027005a459403e8061096e01545738451008e0ed4019803d00d23e2c74682011fa101a631d801f012e1a9c776403da0823adc10090b280673edc84a9119003e14b48d54027805a18ec0a280f90b5a133c32880470066009c1018293007a43e47288fc300de44ba01ec027005a18ec0238145099e00cc96280f90b5a19441018293007a1064118801f00d218ec0a284cf0baa29e4259915080d3374c5728e6c807b035c75b90a11c563e741fa90ba804f00cc016863b028a03e42d68157008e009c01e90f91ca2417c7e181fd00d244bc16f84b30fc101a62e384bb0f5e199a01ec0270ac2011c0138419007a078c019802d17c201cc033801300d248ac0b040738c76011c0138419007a078c019802d028a03e4267806902c2050c29a8d47093a01cc53c80f680e743b42258e3a80d300b431d814501f216b40ab85c70976199c16c85f50d4a18fc731403d808e00ac8378a5d1f15009e019863b028a133c0238027214201a40cd40278066009c31d8047028a133c06b803d1d6e38ac7ce801709dd00f60168033004e004c91580550c76))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2c77391651cb6005c23586152355033e296833b0dde080460b84510c1e09dc1fe8101179102fe296833b16b609dc0b08aea810f005c09584f0809b0104090803f009a174c7e591030d863b9c8b28e5b0896043c8a1404d808204848d282a10ba63f2c77380f71cb5011609085d3228d00fe09089e0804700fc02a831b024211ec0b980cf022214a45e884030842008c87480451f52135419e82cd1c6e021c863404596b60c1c186828903ea083c0fc860921cd008e2948b7717a2048401185d31f56005c71d808722ca0574865402382422d6c183830d051207d410781f9009a182408f90ed017e02e43778045122a25ec0118e38819f078c02a8121013a04b429481750676179408289a516ee094412487770e56054c0a88b1104ee0e4c0f98b5b03f2182406782830f6a494411086ad12662154253919706ce042c40940cf934a1cac588827703120cec09980cf02161b7430b8bce819f3a3402c91a5019e28bc7db417580aa04b4294812102ea05fc2e98bd116ee3f64201801709aa39ac1668087222505fe2948fdd02fe446436184a71dea459473780170a5d05fe7ee91a5010e3bd432d8e6f049e05c40958941030224aa0bac52902422d6c183830d051207d410781f90c12455c2e99152825b0484096852b020a05d41ce817f057a0cf414e417f85363b745aa91a5232a254c87c4175867614ac0908b5b060e0c3413b828903ea083c58881f90f4a1824429912f130244a2096c12102e900fe020812102e600fc08884210a4e08dc096819109aa174c86384a7059a05fc201916507fa06d432d8e3708be16ac55e812b0a8225ca0c8c5270242432c253815d12a645943f98e3b0eae04f43eb80bb05be43b2096c527008204848d282a107361144117812d1c7504460908068807f05cc0c8922b024204442938b770326005c1bd81d5007e133c26a840122221144253897e807f149c98b88411742114420180a5059a00fc72241d58322149c5bb801706f6174c10581211c8e30bc0878e6c832701041bd81931f6630bc0878fd48327174c02081211f6e30bc0878fda822306440908193022207548aa911309aa1b0c2538ef124ee459400b818c83ab064c09081d50ba639bc88c91650d863bd20eac1210ba64464225813d0176455a088c2a103220104090818d234a005c0958b5516ee1d9c28a81108327010409084888323082c0c881210326146c00b81d509aa49dc2e984a721ed075609090f90896043c89741938322048402091a50436005c0ea8515067a064a10dc1210a3507568d2801702562d543b38110832719c476e411180be104491185c9036a133c55e811106de0fba0c8c04102420e720bac543225905ce016904920ee048482e852702e6015419d89a50eee1cac8cc8b111d4609dc8b28b5b1c2e2ddc00b8f8882e7149c83a804124563e2426a8841067a4c5c2288e17174200fc05241678fee458c4cc4163820a3b8a087c13d0175041612781d4820317840f940f984a205cc91340bb82be02ec08040f7802e19c205dc30105ee041408b4079877617a2028c5cd097e0fba025c5b30d3600e620f8554806b05b412f8166805b009c0168a5902ea00b62ea8039005a0d5c2f8831f00aa012c1da8035041640d478a805108b2268a028c02d007217c481b82ff14f900d631c8239006a04842e2816305ee4a9c2a382d507821964176404b805a1a2c01cc5d5009606440288193041600e2028c04b04d200e60c880f70096354c02a803516ee2f4427f82ad16b60c1c0fa804d024500d6708830f1e2900b60168a59005a02ec01a830914b500ce0199158806b18e42ca4033802e000439c92b30fc604ac26784d709a610041ff8451080610a401a8039086a10e42188290805b1754016807900a200b4019819101f20c2c1059035058e3c547bf845913be052c02a843900d63a5a07cc0bb00a20d7c0c84079841640ca019c191013a082c81a82c71716086a016c5d5005a014405d830b0472048481a82c71c220a5496c903a805b02ec0288239150e097454680510176111403c810f0036116439289df256a331438f87a700aa1fa48e380f9005a016c019425d951a014405d844500f218e422291eb0956200c17382d915e6174c4ec8e18847318e481b8e15209a129c22281210b2a3e1482f82ef0dc901461d48050821f097478f40518472296411c829304720144087830b04b2175478a90371c2240ec22c830f0e521c7c26080550fd2471c8b181bf1d2d043e11c82d280a3043c185840f04e6104c0284273821e02ec11c86390722104491180b50dc21a743418320846316942d984eb08fd043e118823914b20ea405d82390c720e440bc805508221c042ef92230d961b842d084b509ee043c39b82a904e60b1419b8342847302ec31c8445024208e413142698826002c327929e84c710448f092230d9606d42c584c3260108e605d8445024208c62e483910822488c2aa8505036901e603c8f848323064481b404b8baa03dc05d8055046208e4131827b05ea018414684950cc6285c5e8867d0602023443c83410906012c1348d8884f7415c25383d920e1098e13782f5208508e681b87b914f908c607b80bb00aa08c4256903684630484146839116b6488c37086cb0a0a369207bc5d501ed06e61aa8635240e06644aa830504c506a60dc82b6834b) (ReplayFast.packedGroup 6 0x3f7400a83070d560632061cfdb22ae45441838b5f0d5639b2053c01b0266006c38e874918221e9c95a87e90d862efc8aa80a71de902ee09080310026019403780bb13d611147e840bb8c72006c5c182c301760c2406140bb80361c743a48c110f4e4ad43f48eed2296029e00d89df037e0152032c013006201bc053898b024244cc7e183070b2a2dfc317824f00ca3b74252814100aa01ac72880151225029e053844502423f0a053c63900362e0c090912680cb048489740138062004c0328137014e015405d8031022e06c436185d31fb23a2c293806b02a1045e0d8835c814f00c40098065026e00c4053862f0b2a0c1c08b4065802600c409b8139167e00c40a986c3015201940358e8880cb00c40a980a90d860d6459f8e891f9a37e402d827d00c9054e59f835c827304dc02a8445022f082c0a940bb843e01be1058013006201bc05d812103623eaa05dc01b0242435c04d843721c901be009806f0242049c0858fc309ba2e247ee406f8026049c0188121003601bc5df809b086e453a037c0310242049c23d801b02ba0bdc18082ef1ca244ac899806f0d6a0d5489388f11dba065c046811714ae0cac0aa406f803603ec02a81a70636062c295871d1516184c1e94013800e004c01880bb0cd6154418386b904e20bf45ad827f03ea0bcc14b8ce103f204e434b88d9059e139c16c846103920ff43ca8403248a4dbc037415386ba14a42e98151828e37ea05dc031021602ec51885d3249637ea05dc0bb03ee07d4145820d0a1a0ca4031805d015e3a146fb88f11f7902ee183835c802700c400981511921004e26a801b0cd60f540ae82ef02ae2aac2df805506aa34240a980bb032e004a0a9c4d50cd60cac67081530aa905760fb81f503f208342868ac5059d055e0af82ef06562aac02a86b507c60a140aac1ef0759054e20182cc82a319ac270924b072d05162e98fc6818747a406185b8826718d418481328283129419d816715a5029e2e9814107da129427180150f4e051419d852b1622029c8fd4145800e39aa0a0cfd522a60c1c0a086ab002a399a09bc4d500361f62099c1331b5d026616c8337013104ce16b80c385b2030a04cc2510131030e19b814480a33dc47ab82dd1bd500c6018813300a23d347a18333026e030c77e8f4105ba377a028c12100a104ce099833305fe0c242f881551e8905168d4916f04ee144a0a0c33b0a561c9491988550ce9042e18382fd03ee07d4145850d0652018c0854031824200c2051c50d00872b14168403180a2178c021800700a2028c2ae80310a4e174c0a38e448147444487c911916be391a028c6cb0822488c051858b19fe014413884ea815f0c1c08540438266082c0218445015e3eb47d886f707b502be00d80af18221c7c41291071c86277c0a286b11d9e016c08f4043824e111486180431f41049e31581268087006c02187290fd2050417f84410be201540f290c682830e54093c5f102be049a021d0c10c56010a099c4450c7204841314043a18243e418f804309aa0f9402a412d80361c940968825226904b64ae89df2235049e31c83570be2010c953830114520e042fd4123887a216208fd1c7040504460a68078821f3d6c7b483e91e8d042e0fb8123066205042d18507024d041683b8f1d02ae385a07fc5150e3503f63fe88e8819f133c26d40b3805a3c72057ce3f21ee43d4668827d04a2460a051c0270b92488c365870b19c9019600a871f238e273c22c85150165016629481bc80af067c0b240238242008a019c02d2091008e07f8023062e0164082805721b244e488d90fd0d8603f431c84451f8a363c6c9809d0b2a459417780331ca9015e02c80ff020a008c18b8057219e430c22284371f4a01948b28e3302561f4c86e813d0621019618b90cf0daa3afc4f1879503960b6409e850080b3016408280ff0046190c31c8595027a033c28083110b7e0b6419584a719c20eb4057855480b3082c0328059004618e42ca82f723d611140858105027a033c2558501062216fc1bf82d9065633841d6855503f2105c0e480a30f2e269402a406580ae008c31c85950216041407f8317027a033c28083110b7e0b64195801303e233841d68555245607e4201805500ca14a475d86f52191015e08280ff0216008c05489eb0c7211147db80570e2e391a085cba700460c5c034820b0a3604f401180ff020a094431c84450b2a033c18885010b7e0cac16c8ce10aaa072c201879517363eb4258822a8147028c1168090820b2f1c0118317177a008c8ec80a9020300b483a40ff8242008c1c8813d0822488c36586e10b92301c1888252814714dc051817c81ef00b482e40cf824218e409e85470b2902fe88e90ff08f244d204fc02d20c901360169050808b00b483b404188720212011c023007f09bc04f8061051a285c331867d0602110c07f808d0b860d0416a837d0479008e090802317ca048423d8023013a00fc6cd91411b2e419489f911d0082015418d833b0a5a04140b1834922ca469487f80451f8e196c09580330cee25ea022d0ff024244fc5ad8307061a09dc144820f0f5244f4264867709662d3a020d11d024244fc6cb8d9b013a01047e3804521fe1b0c1a4803308960bbc135913c808b3f1c8d282a11dc603dc72b403f804600b402680550636048423d803f008a14b408280bf019e)) (q (ReplayFast.packedGroup 6 0x2043b590cd01ca430417480272186149c0128d6500120cdc71792590ffa215c07a922481cb430401390c3219207c42ec87fd218a1b7c16c821924b238ba040c081064a1dac04080e5091e0ba4317811b094e00941c58d6500120cdc1cc81371a760c9c0a089870032394c26281328283002476f8dcb003206040ca4137810203941748d65066e0094004824722ea00645cc41338302056a08dc02715a9039604082e90c5e1dac09980e5004a0e2c6b2800d00120e6408d8019026e34ec19381411baa10e448f81811c1d050625380d90d261d4209bc11b00320ba46b28337004a00242538247044e1e9c922919718564894732411b804a0034253811b0baa0fac77840e581020c94099808101ca00940048027077903962ea80e4826702043b581ad004a04dc1748d65066e0024293811b00324bdc1858e470a06391208dc52705d2359419b871f078a214407ac49d07061ab2040c11b0102003407a8133094e456c0a091311eaa00742a9882102b50506040811b026603d42ea800d22b63d4c510890c826704cc07ac11b0282129c06f85d514f6454a06fc4a70bae1754617896b1cd6006492c92c711ba1c8c3fe87d510721d6c941878301ea101406f857100dd0506040811b0ed600340a091170a4e2ddc00e915b1e91050600684a90bae050488c830b0b9625ac7dc8e4913b20b640754141895217641e287f7003a07ac8b18b1122b6001402d8f0a810302040a08aa0834f14ac0ad4141823602040a0896b02722e620a0c08102671dac247408182360204099896b02a504ce09884a717163bca098c4a70baa30bc5c58ef08103046c3b580810baa443a040c5d5222612a429385d9078a25fc03787f70ffa11443b8896b003e1e846e4814102620ff40408e0482371dac0d8802715aa069c01384c90236009c006819f12d612cc410831b0bae17540998e57203644e489d830b0a5a04ec7e2812b12e504ce259800d004e456c09992d88363009c3b581b12202447c772843912d6294c72c41b1804e2b540d6896b004e17540d7ce5700322b9477141ad8ed6069e0138640833f172c170821703bd06769158f52832f0c1416b41958aa6056a0b4c63505ae05ac0b4830500be06b20c9c44d08de0fda0c8c94d12b20fda0c6c1811a75062e1728aa28303074c1098aa3011901de21e825724b206ec38f87e90e8601da0bfc261042634ea0bec2e10119054602d800d0d6a0d542b4892d033235dc0a883a1011905d61a682d682e7017c063819f0a2103fe001801900021d5c03784a901fd059e208819482c7444c5c490f682c3131c083415d894e267a0abced12226156488341558a4e454a0a9c0c90a4e2ddc61780191ba1054613081dd056a08f2073c5cb01cd05160318265068e092a0a0d2591be904e692c890c826f17548894133803a0d6a096c5d718fd045e39487d50ffa026c39984371755044e00f80191be5043600e80191bd5042e00e80191bc104163878f5881fb095421540fb8baa39aa01ec3d500790386013870a81af009c15240c3804e06d205dc027046101d631480748167009c08640b1804640e2009c1c10025008e0118006815f06dc5ac40838166020c01380071725020e0038083014f00b481e40a3a30a28e2050c5cd0305020e5348083003a00b4026809fa58e41aa041ca69003a066a037d25901f9019655380d480a3149c397929a808718d4050404185de0b3a018c5270bd5001e0188027000d00c6018801308d2027a018c121090e001e009861f000e004c04f8041002600c483a905d00864124082853920d5010e093819d20ee2efc7c44041815e004c0188feb1c2e3e2483a906509aa02c2018c02d0027009c090803100260382018c121002601440188fcb0362001c0854031808201440098031003601bc0328635061236740fb81f5053207e434b804280cb006c03290df227e02ec36180551dce016c035811f2566396a037c0310026014400d806500de18d418481f703ea0f440fc80a280df03ec89f8459227210dc935840301060ffa032c12122410106009803100ca00c4009805100de01044f5812d00aa110489c406f824e048486f404180824472028c01300de01443178595060e0512028c0310026014406b8bff13a6174c41b8ace80df029c03740bb88ca277c8a040a7802600c44df8bfe80df004c06b406580ca049c2228fa513d63f12032c4451f75014600980d7024e014401889eb00262ffa028c0131585010609390cf12ba446a009c0310242004c020805100ca01bc7828f71060e16543178c2f1edd01be0098051006201040328bcd185e174c7b482711e05019677f830b035d014602080130062014409384451df627ac7804051888a3bfa020c12100260194020820b00a1010626a80410062004c03281af0d8601bc02a80a70c5e165417785d31cf201ac15940a78ba63db46178f6880df14a42e9833d000e379a032c1210082004c01881af00ca27ac7b34065808202a400985d31ec50106090806f00ca004c01880411ee2129c3498f668083004c0378065006213542e98f3d1eda0dac02087f51cf21d8c1648de7002e044c177815c80df004c05385d300dd029e0938f3e80df049c79e4065802604840d74013824200c4009806500de02ec05380c30c5e16541838fdd1fae2d7c0038dfc8187030c2528c2f1226) (q (ReplayFast.packedGroup 6 0x25a07ac0270b3243fa05ec019005602f404885d51db22e2477840f38baa00b401580f501fe03cc8b28101894e39ac53d8e4e81e7175401580f301223b645c38ef081e703fc2ea812d1c9e03cc6e740ff8baa03fc08083a900d643dc553900e820303fc2ea85991c8903fe2ea809101fb3b44948817681eb17540168027017a459472b40bd8baa024405e40f38c6a021e4f18086813f44f427d8e56812f00ac2ea8162805b175401c8027005a2f8c832905d06163e2400f809e805b00e42ea809717c64144911857f04224574267802d1c2e496499740e58072040205cc039008900b601c802d20e502460e181e903d6093c39040878f4e1e541278baf0199020629381a680ef173c175821703b5011e2528b8a8077095c21e80010e3e331440b91630fc6180407e813e8073011c01c85cb121d00e6023802703c600e401d80b9161500ee01c81e3161625ac01c803b00ee0c2c52881130baa438496390c680ef00e401380f4807700e401390cf007607c4079403b804e172c008804a8073011c013807700720ba405c82190ed60394023886703c61c7c3f185d70baa2c64520878d11d6452a01cc96b03c600e458c808100ee00e404380030022003401d80470b9618e40f185df065e33842aa84030bae1754520878d15664542040c04700ee00e40438003001a00ec04083530b9648dc427835909321cf417c81d306ee068404680790c4a2c9201dc04703c6024458c80e50baa1ca44d2803a81230d4c91b884f06b21cf417083a30625021e01c8047033e021c04083530121021e01c81e3163200e403b808701fe039439191950baa00ec2ce878c81ff078c91582590bae17543c692c72295021e01c819f25360aec08191e680773dec70481a5205500e603b8039007600441858497023100ee01c8077007617547279129027243da01dc5cb004e012a01cc03900ee00ec008800d0616175407f8729134a045c807403b861600e403b85d501fe011c2ea80270b96012c0cf871f0e461f8c8ca835301d6043404682131b1a0774123803b021245d44118087066e11448f4857d021e3c32025c04b08220e92043c7db08524084749843f201d00e602380770d8200e424b8087002204662ea87292252243487b4087808e01dc01c923705f618e40c5810d011a084c2e581dd048e208c2ea819c8073011c42782d9246e0bbc36083590c72062c01c80030022003439e81890baa021c07fc0190231021e08d80ff010e3f5201cc047246e0bec31c818b021a023410986c10b96009c0f181dd048e0afc2f48039026248ac12c41318baa208c392871d0f4e1cec11281e70236100c423922b1e05046e72f92c71c8900e691b82fb021a172c31c818b011a084c0ee81090d820d640c8819302d214dc01c4077808e009c03b8af101730ba41a8856303c202e4371864d0d6e2a54227877b011a084c53a407780ee009c57840918206023201cc5cb026602444eb80388207172c10981dd057e01e203bc96b004e01dc00680110baa050487f40778206067c023802706a60434046821300ee2b52086c34f060a47a203bc19f008e172c01381dd021a046c8f484af060a04242ea8019226a01dc771411b8032091c19b9174821b009c5c84103833e172c0238639004e062c91b8305011a084c0ee81090baa05040be40f3a1b2430c21b87e506163e92073c30b1f7d02e631c834f060a0b42040c34f060647a2023c047010205fc17485cf0c5e0e2c6b2834b06820234678869f06c60ac2023c96b008d01be35a80e6808f02e4040804700de02542ea8027028203cc8918ed9094e28cc7a940f3810202540a880f2817302040238095004e17540be876b0f42055c87b406f812a17542eb802703c60fc40a280b90206170c037811b163244fc8a5810d258d040e09283e304c20e9c32a808d07960be491f40b98b4216240c3813680df170c08d876b0f19011e0408095017201bc2ea80270282011c0ad9123225a44a476c843f0a5627c2023c081012a175407989a50e52054c02340f38baa04c481440b980c215a40f1835507e22bec0d1810307c6010c07980b90149040e1aa80610ad2170c0cc895502060c4a0a0d11d035e44f2037c081012a009c0a081ad0baa01bc0c0876b21ed06062ea876b0c462692037c76b00dd0506030856907e2068c0a08261050e342a0a0c08d0282067c31a80110f1905f62ea876b21fd054662e801d003237b46178de880df3564702806f202104961aa897c81cf039c09285c302a1046e1aa83f10996066403f8ca10b42162468181368207046c0818d0a81cf15dc1aa806307e215a40a085c307c6090c1d383cb042a023204ac00d04ce01742b480950b7e1ad4122824101ce0abc0be409580ba15a4133800d024a24b49a485c302a20254160808d069635dc1d082d682830d540cc8955093504de1aa806302d504ce2d9841d0749046e31a82610466065c04640f5802217440f18b0b18ee4a6c0258daa81cb006409640df8bae17543c2913e8103020452880df01ca046c0128009001a020425381331d9203d471e4133894e00940068527244a1a4c3fb87e319f23b0208dc0df064a020401380df05d23afc08d849d0ac62fa208dc08101be039401380f50f1638ca07ac43924b2187206fc0e501ea0204013876b03e229ec06f90ee81eb02040138aac81cb) (ReplayFast.packedGroup 6 0x4b1c85840db8082003c7fe80911f3600ec81f805d210a48ac057895d2161026600b806b1c5101060488f9b1ffa00ec81f805d210a3ad41278041127202bc04c80171c52009c017884f05b20a848498d310155026602e9085007640fc75a824f022a45aa020ceb500820174842803b207e093c0488f9b1ffa24e40578027215201748428eb5049e18d4915810d177102461858040807700bc0779093012201748428099013a04147148109258a3ad485892ab2176036c7cd8017007504260779093086e42c2082c009013203bc8498027245642c40828ffc8133026401390a9216202bc0779093002a4b1a077c5d10022009c2e9804b217502460848091015e42f401780ef212603249628eb481df00bc04880af0ba200442e990bb01660c2c9158e291f360db47fe4091a17a024404cc96b1c51024602e9085002a24c45e1833b1ffa42c42e5824700ba421412b85d31d6a42ec00686350132250c0ee818b0b1d017602e8ffd063e018c1aa802701de3e6c04880af108606a402b409180ba3ff418f90bd004e42a4017852700c61ad40879093217a009c854802f0a4e051c04883b11c51043e01390a90306051c71440ef805e03bc00d8027215201747fe831f171242f2077c027215201747fe831f217a00bc293922b01de2ddc086c0171c52002c048909281df01747fe922b063e42f401390a9005e003c8498963216101760869093005e009c854852901de3ad402e81b31a6229ec85e40ef88720e3495780ee821b009c01784ad2151042601390a8820b42a469883d880fb212c12881d0805f042403e802f206d01f60e0807d21160ea4082407d805e40dc253810d213e0b7c087807d0f0e388203ec10d213e00bc81b83d50af601f4267815b12da01ac6a5410d805e40dc088815b022604340874111805e40dc087810d00d63ab42bd84cf094e20f421f909a805f045c017802721320f546a580dd12d628f4087402f822200bc8454111801a05da017c02f064a427a017c10912d600bc7c981190222428208cc117213625ac51e8e210b96129c3cf89d91d5a0b6400680ea822f1dac8454105820a2c62089c02700fa4262088ca3d0a1d043e0178f92821b28fc013909900ea38840e083d5094e057c3c2847305b2100c3eb8a9307bd0426013909880fb042484f84a5121a1d7c03e8f93256a02bc16f9165231a3ab2084ca8f163104161858f931c4240dc108909f020712a419640998c6a0c140ba404b82ce012a03fc315013201fa07fd099086e429207ec3a102e903ee71191651d5d023e01c808f1c45006e00d801f015d03ce2e5810300f20ae450140e38b661a8421140d581c6001c26892db01ea035417280e5841247b4088925281ab001c3b580f3048e001c07a80e509a2035496d80fb06020cac1838109066603fc1dc80fd09c639ec7b3881d0a9d03fe0038f59020a1eb4301881d084649142a4937081fb1a342e981aa81f747b400340f3800e076c104800681ab03cc7b08f71000e035407280f585d2082492983e7064a1cb46b240d5800e038c1038ded23da0bbc18380d51e0d03ce07a80f301c903d609380070b9e0ba48f781350412494c1f38353242103ce00392db0c7a134410485cb23da494c03c8353029902be0578f2501e63c9a057c0fb01ca3c9c07a80ae81f73cb41d484110ed602d42d340af8b9218f405740f5804e3ca41858ef9075209646ed80f50a5e3c245c489d9022a3cca07ac02709523ca2079c0f3086e3caa079c02724e23ca2072c5f702421882071c5cb000d037e01c802b0105035626a86ea807f00fc00340cb804640ca060c5d701c902f601c8a148173175c01c80b9042231ca05cc0b9075203ea05ccaa5017207f405e923909b502f601383a90172451472e82df0c7d02be07080a385761b8431383c70555025e7c9809707520964013819b1f29025e0138f95012e3e3c3658f93234a39fc1bd8f9f08a21dac1c892231f2e1b8405481231f3a0cdc34191e8812f009c7ca80971f260dec1da8f9e812f0ea40138f9504b2066c7c940319c42376c7148e2d08b200c2048d09f217a032475a40658d2600dc96340518036028a020c5d3217500de5b08f32805b025c01680f300a200dc38c827903fa0064668863f23521e6c16c8337008207b201bc63503fa006401b827919a202f431f40378baa18d40488f5303fa006401580df18ce1ca438e8f6d18f231d412487fd0fd21cec1e28433020e4c5c2ab84ed0af20e3c23180af006d0146079802d00a204b42ea85d715ce11442bd84cf00564554420912a80a303cc04b85d5005a0144060802b007201947a9801d04f2393c896846b01a90196185802b0072032c00e8279104646a41268249066e481c16c916f03f601947358c0b181229ec21983390f92128c24f845508ae167a065cf6d172e3c0a060c30b0c6a175404880cb17063ba2028c02d012e03cc2ea802b012203f402880c101c503ce04b85d5005a009c35e40df84f207f400c863f0e4a02f68d482d90f360cdc96881ec80a301441d4806b08363d045e88f0a80a3377c6f68de1001e014204bc0f3005a025c05e80190baa175c01580df22562e248aa40df91de0f5400c802b004e18fc39482d9121a16140a48155225102f61ea85d5004e2bc41858fc70c7e112c16c80df2279025e01680f30032175405e80f50b32)))) (q (q (ReplayFast.packedGroup 6 0xb6436d4057800a00e402a802700ae44b48a08c631fb1015e002803900aa009c02b911d11860204223912280af009c5a680051f8e007c39487e9017d00fe17d869d073d00de2ea8005800a00fc01b40058006001401b848525b615a4046828b069612440e7823c80a3009c87f89b1201d00fe0978004806f00fc00240118022172c10480790902038c96b40118b9601bc4ff84810845001601780370022001402a821f00a2186406d4051806e00440028055095a00ba002c011014e00bc10f800501b60c7c0188051086e00dc29386b500c600f41d88e251356051c20180af07fa0ffc22e847d0aaa18d404983ab0331014601780d9006d001601b800500a200bc18f803124720212002c063000a002c147802f006e0c7c01885271b8e051c0578eb1005e00dc18f80310a4e0d540318011088e00ec3178d6505ce06644aa8afb04ea0844189405180c60014005828f005e00dc18f80310a4e009c21e8e2516ee051c00b80af1f2e0c2c0294037804e00bc01b8051051e3abc21e90a480a300dc3458011004e02c401b828f1d5e014405780570752388a02bc02701322d9a028c0310022009c0588037051e3abc030915d1c46429c0288a6080a70d54036884300ae117c15b4051804e00bc31a830b1f2a429400b886b030a0b642658ff6806f00bc00880270162087c06d80371fee014c02883b5181a00c45ae90ab14c60c2c3f18f95256603ec46d90a480a300bc10f80db004e014c05790a700a23e541858a60806f087c06d802700a600dc05a4053804e03fa01bc355004e00bc94680af181a42ac90382d901364a5c00b879501f602640e54011843e0704008876b00a50046013802f043e429c04a8eaf018e004406d80ff00e602bc0308727011e005c7ca8037106a15bc5304037802e3e546988da107c214543e787d50e861d7c01b8519014a3fda039c02f002a0da471187df0f961e2c0394011804e00443938005015e006c00a8f951c461e2c03d40c7804e0254757802f214e031c0088727015e1ca422c87e910524292063c027012a3abc017821f171e036a038c0af0076005446e406f840a0322032ce2b17363e72018c02700030194000876b2085000603290ad006202bc0008e2d0252028401d403180ca42b403880312111019684b90ad094e00bc032806e80e3469475c821f2446133c23b803b0b622182032c06517aa0c2c85f4065804e42b4253806500e102e610480f2816f172c07240ad81be02e202fc0fd0645015e02f805680b300e4017404f804e0352003c00704d900de3a3867880030004844803100b1000604e8059000200dc75c8703009d016600a8027212e0164038c027122642b201bc0b7004e0ea4063802e800302bc001800f0016004475c8e2d006e410c000874101a600c4365908908a2093c3a680ad00e20cdc0c4816f02e2059480040c7a15a031c01b867b0fb5031e85691a51d7214a406387e90cf6166a063c1710062422412787470eee1cac038814f01da03440c482770afe031a018c027215a0fcc5878f9f0752087c082828f0ed600c2082c76b042102de570900080df2e2c75c40659f3e139400b91651c59014e06d805300ca029c01792c5016e00f448f8e8f06e2036475c406580a6029c39381d9258a0ed403291b5005e00f42e2862f007627c429383f280a7020c029826700de0194970406f804e18bc696802f007a303a032c5c3046a08cc56e4053810602bc0828053005e005439487fd0fd23174032837100de10e41b48107217101be60f8eb880cb00bc74783691ff5014e0178109258201bc253871107b2019428a80531c0101be037878b0076228c0238e8e821325ac7124105812a020a06dc10501b63e42082d07d005e009c84681050036005c1da8e1f0c8e0de2082c02f004e42340848ff3063e0412084c02713624232082c64716ed040e01c8a0081df12a430540bb8a52199421e88ce816702cc36c80bb259e499a06ec96b1c4500ae015823a80ff01fc84740db8616142203fc50900ba387c553802e80bb01fc7c880170c6a2e0a02cd0ad094e425a018c03b095200ec05380db005e03747138e1d0ba6016416f80551c560c7c71680310dbe017206ec32d014d036e0818dc6814b05bc4e1406d804e029403683fd0802120c16d407780720bb2012c0770c5e0d340c68024819327fc2f340b59f2a0c2c56f409984b64292048c09121010226044802f013202dc83e4099890e032c1d484111c3a026401d80b5210e03247c7801716aa13549758b89232a204c1778dac81930ea470e841107fe0ff425684cf08a23fc4420818f211205e405740998752387425482df13b23e3c5878afc8113022405b802e8123009c85280911d622ddc29390b50c720b0a048c091004e42945bb8027214a14a42128ff915c2037484740918e461d6c01390a50fb646ac2198ff90a2a42d4427835900b62b8416c816b02ba423a02ec6350286017400b8e250542423c04380c9070d017631a87290ffa1fa402e82c3210101760a1821f070e149c98b8cf9099e488c847403b807642da020c0271a5a257a01dc02f007640fc0488e290082009c854805d210a14a404c8eb501b612b484940db871a11c401482228133010401390a90b32424c69883d921610246017802721522a9c020cffd01223e6c020809901b6424c01780272152) (q (ReplayFast.packedGroup 6 0x133c01081371a0600a2010c03900aa02045e8810b2465003e001801d0016001403d8039012a1c9c007841124461b8428280210c6a00fc10880308043009c002807b0072078c061805300aa2f4458c400b8016104c393929f07fa035c672401d8006001401c801d00aa009c01584cb06aa255400280390d6a008401c818303c6038403b83c10c4e330447f402b804e00ac002401d8006009c002801d005718d4578401d8b92001403d801d0056104491183910146155401f80318d060dd403b8dae8057009c002803900430844578401d804e00142ee8027013a007405687290fd217541e4911c802f000c00b800500f600840158031004e175c2ea8af1169a4552018c0050baa007c1858031004e3f1a018c0050616007c03d8b4d006e3f62015c0050042007c0f185d5010900860108987004e00142ea82c9223a009c00285d5171e3b8a010c021004e2e44002402980c6001401c81e3247e132c13a85c3024a16f41f14021800a01ec2ea8100802f000c002807b002e00e42ea84a70042011407b869320d5008600281e3002e01ec01485d50bae129c0158021007207f401880e7007e04ac400912908e6100c39f4031800a07f400b8029094e170c00c80390a5e015456284ca80572c648a5869322a900a60028017005200ac0fe80050bae175403d81e3163245540af85270c124542015c0c1000900a60218029004e005c002803900aa01ec00c8d53135203da014c005008646d4185807b07aa175402b4017804e00ac014830b000a17540188795006649143ae801705be12cc3eb8fbb25863f12019c027227900c601380050baa00ac00b8021013d00ae013800515aa009c002802b086e2dc2015c0270c5e012400b802107aa001401c81e3005201d42398403082e0f743ea879701d21b1a014c02715e2001200bc02702060012001c003005600a400b80310106456c253904517163a62018c029000600c401c802b094e2c2c1858f8f0b9625ac0758e1d05b22762018c12f000700c401c8029001a024c04c840324a647b42e580030056129c1ef87cf0fa21f8c8ca895309161454267840108a24aec0378033027a031401a804b17161344034404b80563af42cd8e90806700c42e5803900520034049820924a600ac253809908060f7c3e891950916133c20092bb0bce1a44228880f0596013c1f382d90c9200cc07a8ec4806700c401c800d0126494c13b800903ae01b471c4031802e00ca015c027002e411c01c907f01ea009c0158fa500520f5400b9047007241fc09092db21ba07c4264896b041202dc8f68e3302760b94195812b07ce253c4ba8385054d00ae0138017208e00e4052907e805300a401885d3005641f409090ca8063009c00b802901961dac863402b804e005c3b580ca805302f400bc02b002e00a2015c0270056070401185a9002500ae01383a90382008c00985d500522c2c71b810521ce488c0fe80ce8053009c0e08023155a004a00bc01721a6009c0e080230baa004a00bcb4d004e0704011802b0027004c00b80290b323ac2009c02f002e0184032804b0062149c02e8eab2122004c7c8830b0439004e29387a3002645943c98e1e80cb00a40029080802f018400b80050111005e014847d005e0184014800503820c2c31a8f970122006c00b808700f1018601380292149012e0138029214a012c25380290382017428a852900aa48dc427835905b202ac758805b076205b40b58e2502f627647cb811d03421afa02ec4a70639012e8478029804e00a4025806500fe00bc0338647109e142416c805d047e387c848861500d601847554067804e012c0148065211a0944017808b19ea00ec317806680cb0704032802f00fa00142e484ad2446038402a80a30dc218d48f083ab246e17ca03ec027005e019401d804b04a216643658eaf08a21a54913406580ca07041084065805e18bc046807d009609440e08067232e028403280a900620dac04b408d8c5e012c12881c1011e004c8d280b100ce02cc8be8eb7005e023421e8107006102ce2e685c5000a00bc05485f28163009c56f408f811e012c3178b82811f005405084f8811b00bc8d281791d6e02ec02a407d8b9a009c7ca804b04a2019c5c18b9b0036388c8d280b28097009c002907f011e0014014907d001e009c0028b0b0b92012a014c027000a00a403e907f1d5200bc21b891f094e3fc44b18c2b0e22016c01887d50a2a213c1ac875f05b21c6a03ec07d0c5e18e401d80f9006101f6017825113a6019e3ca87a7176100a621f81c1000a0a7c033807d012602343c887cf039600a440e87451612218a014c7910396071c18c843f0f9e0f7430081ff00521c7a046c43f0e86458c40692bf14ee218c11280cd0c02470423a82a306ca0e24046833f168a0c643e1408d887e4afc151847515c6209c41887b30f760a0c28e808d0812491427a83e080fb019c002807d012600bc21f89d3253220740ac80ec80ff009c846807f1fe501e67128079211d029618391ec813714ac19d80ee80f30a8403c4099804e008c10481f307fa4aec20340958d9633949114093804e001483f808f81123aa2046c7a70f2a2a7436d80cd01da0c641b083890f8102160738b1880f70ed406f406190521f7c3c78123066e01849034079838a0152039c0b9011901b601380f50045004e00980ae80c3) (ReplayFast.packedGroup 4 0x17ec19b84a7000600f43c483e10a521f3c7fc8e8f22c6225a00ec63d16ca01047fc4019804e00e400080270006006401c802f214a03fc00e8eaf04ae007c17485fb253232d200fc003004e429475782571a5a052c3df8607214d007601c800d064a456c0384019804e00e406e4017866e0ba46b2400f801601645a6802700721a8c0078d31002e2d7407f8788802f009c01c800f1a6200ec00b82d90032208475740198006009c21c8da107c2052c3e787d122c6203c32586a90452185485340178072003c01d8003004e00e485286d325861f3c40683730cbe3abc123800d1ad9003e0138039064a0ba47578d65066e0d147fb8003004e0ba46b2833700720c9475784392532089c12380248017001c0138023014d001e0168002800b087c001c0270016005c00180050c82002c0018005002e123c00380030016001403d8017007217543c6804d22260c2c2938fb3220e007c223855900a2443c0dc8ed0800f002c00b8003000a00e400785d50f1a43dc7228635154e2a3c0038054801f000c0028039010607f400c800b002e003c02a83550f1a2b14903400f804e000c002807b002e002c6ae8039010607f400c85d50f1a43dc7a3830b0a5e45bc7d980f10501002e0138003000a01ec00e800b001e16b42d2840d0a820a3c1c88a67015a))) (q (ReplayFast.packedGroup 3 0xec00491651a62000c0358ff28007009c001908d0a5214bc04d85eb0036425c22892ab1f22102c84a400980720c9400680270006387c8468d3122b602bc00a871f0a5e3fcc02d811f2121001601c908f000a387c001802700723aac12b92c1211a02ec5b38ff3015e002484b864702c2276c00b8d308013009c01c8867109e126469882d9001d00160018027000a00e48478eab04ae4b04224908d00121e2c69884c9017605845668ff3212e213c1ac83530c720b840e6805f0ce62c040b98544801f27647c8400180160164005800f004e006401c8001003a219c01d804710420104758401d8072007401d82e9064a) (q (ReplayFast.packedGroup 1 0x8a001c1c1000300043b5800a8003002c00080f50242004409092db0412172c8f681db06020b940394001801601640138001001600e48478005064a) (ReplayFast.packedGroup 0 0x3800300260002001c003004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36924 : (runProg 6 (evenMask 217) (s36924,get4 s36924 0) p36924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h50 h51 h57 h67 h73 h74 h89 h99 h101 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s36924 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3733,Z7422,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1015 u52 52),Z5163,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z5998 u101 101),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6780,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z284,Z4744,(R Z7573 u118 118),Z284⟩,⟨Z1167,Z5293,Z1167,Z1167⟩,⟨(R u112 Z2073 112),Z6166,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3032,Z6920,Z3032,Z3032⟩⟩,⟨⟨Z519,Z4868,Z7751,Z519⟩,⟨(R u89 Z1397 89),Z5552,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2269 112),(R Z6388 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3260,(R Z7063 u118 118),Z3260,Z3260⟩⟩,⟨⟨(R Z718 u74 74),Z5053,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1558 96),Z5788,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2411 48),(R (R Z6616 u101 101) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3456,Z7308,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R (R Z7479 u118 118) u119 119),Z141⟩,⟨Z1044,Z5197,Z1044,Z1044⟩,⟨Z1859,Z6042,Z1859,Z1859⟩,⟨(R Z2865 u52 52),(R Z6810 u101 101),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z308,Z4764,(R Z7610 u101 101),Z308⟩,⟨(R u32 Z1206 32),Z5362,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u10 Z2140 10),(R Z6276 u118 118),(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨Z3101,(R Z6954 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4906,(R Z7801 u101 101),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5585,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2308,(R Z6430 u118 118),Z2308,Z2308⟩,⟨Z3322,Z7094,Z3322,Z3322⟩⟩,⟨⟨Z763,Z5070,Z763,Z763⟩,⟨(R u96 Z1603 96),Z5813,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2472 112),Z6644,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3517,Z7333,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z181,Z3859,Z7499,Z181⟩,⟨(R Z1091 u81 81),Z5236,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1946,(R Z6086 u119 119),Z1946,Z1946⟩,⟨Z2959,Z6841,Z2959,Z2959⟩⟩,⟨⟨Z341,Z4799,(R Z7644 u101 101),Z341⟩,⟨(R u96 Z1244 96),Z5453,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2179,Z6304,Z2179,Z2179⟩,⟨Z3150,(R Z6977 u118 118),Z3150,Z3150⟩⟩,⟨⟨(R Z617 u74 74),Z4961,(R Z7829 u119 119),(R Z617 u74 74)⟩,⟨(R u89 Z1497 89),Z5652,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2342 u101 101),(R Z6464 u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3372,(R Z7129 u101 101),Z3372,Z3372⟩⟩,⟨⟨Z883,Z5104,Z883,Z883⟩,⟨(R u96 Z1649 96),Z5859,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2508 113),Z6708,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3616,(R Z7374 u101 101),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3878,(R Z7545 u101 101),(R u65 Z232 65)⟩,⟨Z1122,Z5266,Z1122,Z1122⟩,⟨(R (R Z2027 u101 101) u119 119),Z6122,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z2994,(R Z6875 u118 118),Z2994,Z2994⟩⟩,⟨⟨Z380,Z4831,(R (R Z7678 u118 118) u119 119),Z380⟩,⟨(R u89 Z1335 89),Z5493,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u99 Z2229 99),Z6344,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3190,(R Z7017 u118 118),Z3190,Z3190⟩⟩,⟨⟨Z660,Z5015,Z660,Z660⟩,⟨(R u32 Z1520 32),Z5720,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2375 112),(R Z6540 u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3422,Z7157,Z3422,Z3422⟩⟩,⟨⟨(R Z934 u81 81),Z5138,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5946,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2673 116),(R Z6740 u101 101),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3663,Z7399,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3758,Z7432,(R u65 Z64 65)⟩,⟨(R u116 Z1019 116),Z5175,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1843 u35 35) u52 52),(R Z6013 u119 119),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u51 Z2794 51),(R Z6789 u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z290,Z4752,Z7577,Z290⟩,⟨Z1180,Z5305,Z1180,Z1180⟩,⟨(R (R Z2105 u9 9) u33 33),Z6238,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3047 u115 115),(R Z6927 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z529,Z4875,(R Z7760 u118 118),Z529⟩,⟨(R u89 Z1401 89),Z5558,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2279 112),Z6396,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7069,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z724,Z5058,Z724,Z724⟩,⟨(R u32 Z1574 32),Z5797,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2431 112),(R Z6624 u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3464,(R Z7316 u119 119),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z151,Z3827,(R Z7483 u119 119),Z151⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5211,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6050,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2921 113),Z6815,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z319,Z4769,Z7615,Z319⟩,⟨(R u32 Z1215 32),Z5386,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u10 Z2146 10),Z6284,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3115,Z6959,Z3115,Z3115⟩⟩,⟨⟨Z565,Z4912,(R (R Z7812 u101 101) u119 119),Z565⟩,⟨(R u96 Z1445 96),Z5610,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,(R Z6435 u119 119),Z2313,Z2313⟩,⟨Z3327,Z7100,Z3327,Z3327⟩⟩,⟨⟨Z773,Z5077,Z773,Z773⟩,⟨(R u96 Z1607 96),Z5819,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2476 112),Z6652,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3525,(R Z7339 u119 119),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z185,Z3863,(R Z7508 u119 119),Z185⟩,⟨Z1096,Z5248,Z1096,Z1096⟩,⟨(R (R Z1973 u101 101) u118 118),Z6094,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6847,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z348 u67 67),Z4805,Z7649,(R Z348 u67 67)⟩,⟨(R u89 Z1284 89),Z5464,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2186 u74 74),(R Z6320 u101 101),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3154,Z6981,Z3154,Z3154⟩⟩,⟨⟨Z628,Z4971,(R (R Z7843 u118 118) u119 119),Z628⟩,⟨Z1502,Z5676,Z1502,Z1502⟩,⟨(R Z2346 u101 101),(R Z6474 u118 118),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3384,Z7134,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5110,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5865,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6721,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3620,Z7380,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z261,Z3885,Z7551,Z261⟩,⟨Z1129,Z5272,Z1129,Z1129⟩,⟨(R u48 Z2039 48),(R Z6138 u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2998,(R Z6879 u119 119),Z2998,Z2998⟩⟩,⟨⟨Z405,Z4850,(R Z7683 u119 119),Z405⟩,⟨(R u89 Z1342 89),Z5503,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u99 Z2235 99),Z6353,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z3208 u118 118),(R (R Z7027 u118 118) u119 119),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z667 u73 73),Z5025,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1530 32),Z5727,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2385 112),(R Z6552 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3433,(R Z7167 u119 119),Z3433,Z3433⟩⟩,⟨⟨(R u51 Z946 51),Z5143,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1755,Z5956,Z1755,Z1755⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6745,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,⟨Z3670,(R Z7406 u118 118),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3762,Z7450,(R u65 Z71 65)⟩,⟨Z1027,Z5183,Z1027,Z1027⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6022,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u51 Z2804 51),Z6793,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z294,Z4756,(R Z7593 u119 119),Z294⟩,⟨Z1191,Z5309,Z1191,Z1191⟩,⟨Z2110,Z6248,Z2110,Z2110⟩,⟨Z3052,Z6934,Z3052,Z3052⟩⟩,⟨⟨(R Z534 u9 9),Z4884,(R Z7764 u119 119),(R Z534 u9 9)⟩,⟨Z1406,Z5564,Z1406,Z1406⟩,⟨(R u112 Z2286 112),Z6402,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7080,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z738,Z5062,Z738,Z738⟩,⟨(R u32 Z1578 32),Z5803,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2435 112),(R Z6634 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3491,Z7322,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z161,Z3831,Z7488,Z161⟩,⟨Z1076,Z5220,Z1076,Z1076⟩,⟨Z1925,Z6062,Z1925,Z1925⟩,⟨(R u113 Z2930 113),(R Z6821 u101 101),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z325,Z4776,(R Z7624 u118 118),Z325⟩,⟨(R u32 Z1221 32),Z5422,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u10 Z2154 10),Z6292,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3132,(R Z6966 u118 118),Z3132,Z3132⟩⟩,⟨⟨Z573,Z4926,(R Z7816 u101 101),Z573⟩,⟨(R u96 Z1456 96),Z5634,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2319,Z6444,Z2319,Z2319⟩,⟨Z3335,Z7105,Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5091,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1633 32),Z5837,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2480 112),(R Z6686 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3533,(R Z7357 u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3869,(R Z7527 u119 119),(R Z189 u67 67)⟩,⟨Z1102,Z5258,Z1102,Z1102⟩,⟨Z1977,Z6106,Z1977,Z1977⟩,⟨Z2984,(R Z6861 u101 101),Z2984,Z2984⟩⟩,⟨⟨Z353,Z4812,(R (R Z7662 u101 101) u118 118),Z353⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5477,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2193,(R Z6332 u118 118),Z2193,Z2193⟩,⟨Z3158,(R Z6997 u119 119),Z3158,Z3158⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4988,(R Z7849 u119 119),(R (R Z643 u5 5) u9 9)⟩,⟨Z1507,Z5692,Z1507,Z1507⟩,⟨(R u48 Z2350 48),(R Z6480 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,(R (R Z7147 u101 101) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z922,Z5118,Z922,Z922⟩,⟨(R u96 Z1657 96),Z5871,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2558 113),Z6728,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3637,(R Z7390 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4735,(R Z7560 u118 118),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1143 u118 118),Z5280,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u48 Z2047 48),(R Z6150 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3006,Z6891,Z3006,Z3006⟩⟩,⟨⟨(R u10 Z478 10),Z4857,Z7687,(R u10 Z478 10)⟩,⟨Z1380,Z5508,Z1380,Z1380⟩,⟨(R u48 Z2248 48),Z6364,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3225,(R Z7033 u119 119),Z3225,Z3225⟩⟩,⟨⟨(R u10 Z676 10),Z5031,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u32 Z1534 32),Z5743,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2402 48),Z6562,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3445,Z7172,Z3445,Z3445⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5147,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1760 u97 97),Z5967,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2725 113),Z6766,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3680,Z7411,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3811,(R Z7466 u101 101),(R u1 Z91 1)⟩,⟨(R u116 Z1031 116),Z5189,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u99 Z1853 99),Z6030,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2811 u53 53),Z6804,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z298,Z4760,(R Z7605 u101 101),Z298⟩,⟨(R Z1198 u119 119),Z5322,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6264 u101 101),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u116 Z3080 116),Z6947,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z545,Z4900,Z7768,Z545⟩,⟨(R u32 Z1424 32),Z5581,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2303,(R Z6418 u101 101),Z2303,Z2303⟩,⟨Z3317,(R Z7087 u101 101),Z3317,Z3317⟩⟩,⟨⟨Z747,Z5066,Z747,Z747⟩,⟨(R u96 Z1599 96),Z5809,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2461 48),(R Z6638 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3498,(R Z7328 u119 119),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3849,Z7494,(R Z165 u2 2)⟩,⟨Z1083,Z5230,Z1083,Z1083⟩,⟨Z1931,Z6074,Z1931,Z1931⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6826,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z334,Z4784,(R Z7629 u119 119),Z334⟩,⟨(R u96 Z1236 96),Z5430,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2167,Z6298,Z2167,Z2167⟩,⟨Z3141,Z6970,Z3141,Z3141⟩⟩,⟨⟨Z590,Z4942,(R Z7825 u118 118),Z590⟩,⟨Z1481,Z5638,Z1481,Z1481⟩,⟨Z2333,Z6454,Z2333,Z2333⟩,⟨Z3351,Z7111,Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5095,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),Z5849,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2484 112),(R Z6696 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3589,Z7361,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3873,(R Z7539 u101 101),(R u65 Z221 65)⟩,⟨Z1112,Z5262,Z1112,Z1112⟩,⟨Z1993,Z6114,Z1993,Z1993⟩,⟨Z2990,Z6866,Z2990,Z2990⟩⟩,⟨⟨Z374,Z4821,(R Z7668 u118 118),Z374⟩,⟨Z1307,Z5484,Z1307,Z1307⟩,⟨(R u99 Z2217 99),(R Z6336 u119 119),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3179,(R (R Z7012 u101 101) u119 119),Z3179,Z3179⟩⟩,⟨⟨Z652,Z5001,Z652,Z652⟩,⟨(R u89 Z1511 89),Z5704,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2361 48),Z6488,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3415,(R Z7153 u118 118),Z3415,Z3415⟩⟩,⟨⟨Z928,Z5127,Z928,Z928⟩,⟨(R (R Z1733 u33 33) u50 50),Z5895,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u116 Z2668 116),Z6734,(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3656,(R Z7394 u119 119),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z276,Z4740,Z7565,Z276⟩,⟨Z1160,Z5287,Z1160,Z1160⟩,⟨(R u112 Z2061 112),(R Z6155 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3018,(R Z6897 u119 119),Z3018,Z3018⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4862,(R Z7746 u101 101),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u89 Z1389 89),Z5531,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2255 48),Z6376,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3235,Z7055,Z3235,Z3235⟩⟩,⟨⟨Z695,Z5042,Z695,Z695⟩,⟨(R u96 Z1548 96),Z5749,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2406 48),(R Z6602 u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3451,(R Z7302 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z989,Z5158,Z989,Z989⟩,⟨(R u99 Z1796 99),Z5981,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2750,(R Z6774 u118 118),Z2750,Z2750⟩,⟨Z3703,(R Z7418 u118 118),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z7427,(R u65 Z20 65)⟩,⟨Z1016,Z5164,Z1016,Z1016⟩,⟨Z1818,Z6002,Z1818,Z1818⟩,⟨(R (R Z2759 u50 50) u53 53),Z6781,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z285,Z4746,(R Z7574 u119 119),Z285⟩,⟨Z1173,Z5298,Z1173,Z1173⟩,⟨(R u112 Z2074 112),Z6168,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3035,Z6922,Z3035,Z3035⟩⟩,⟨⟨Z520,Z4869,Z7752,Z520⟩,⟨(R u89 Z1398 89),Z5554,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2273 112),Z6392,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3261 u119 119),(R Z7064 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z720 u74 74),Z5054,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1559 96),Z5792,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2428 112),(R Z6618 u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3460,Z7310,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z146,Z3824,(R Z7480 u118 118),Z146⟩,⟨(R (R Z1063 u5 5) u17 17),Z5198,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u116 Z1860 116),Z6044,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2866 u52 52),Z6811,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z309,Z4766,(R Z7611 u101 101),Z309⟩,⟨(R u32 Z1209 32),Z5363,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2141,(R Z6278 u119 119),Z2141,Z2141⟩,⟨Z3105,(R Z6955 u119 119),Z3105,Z3105⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4908,(R (R (R Z7808 u101 101) u118 118) u119 119),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z5586,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2310,(R Z6432 u118 118),Z2310,Z2310⟩,⟨Z3323,Z7095,Z3323,Z3323⟩⟩,⟨⟨Z764,Z5071,Z764,Z764⟩,⟨(R u96 Z1604 96),Z5814,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2473 112),Z6646,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3521,(R Z7335 u101 101),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z182,Z3860,Z7500,Z182⟩,⟨(R Z1093 u81 81),Z5237,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1950,(R Z6088 u119 119),Z1950,Z1950⟩,⟨Z2962,(R Z6843 u118 118),Z2962,Z2962⟩⟩,⟨⟨Z342,Z4802,Z7645,Z342⟩,⟨(R u96 Z1245 96),Z5455,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2183,Z6310,Z2183,Z2183⟩,⟨Z3151,(R Z6978 u119 119),Z3151,Z3151⟩⟩,⟨⟨Z618,Z4964,Z7830,Z618⟩,⟨(R u89 Z1498 89),Z5658,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R Z2343 u101 101),Z6465,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3375,Z7130,Z3375,Z3375⟩⟩,⟨⟨Z894,Z5105,Z894,Z894⟩,⟨(R u96 Z1650 96),Z5860,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2515 113),Z6710,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3617,(R Z7375 u101 101),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3879,(R Z7547 u118 118),(R u65 Z237 65)⟩,⟨Z1124,Z5267,Z1124,Z1124⟩,⟨(R u48 Z2032 48),Z6124,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2995,(R Z6876 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z392,Z4839,(R Z7679 u118 118),Z392⟩,⟨(R u89 Z1337 89),Z5499,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u99 Z2230 99),Z6346,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3191,(R Z7018 u119 119),Z3191,Z3191⟩⟩,⟨⟨Z664,Z5016,Z664,Z664⟩,⟨(R u32 Z1521 32),Z5721,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2376 112),Z6542,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3424,(R (R Z7163 u118 118) u119 119),Z3424,Z3424⟩⟩,⟨⟨Z936,Z5139,Z936,Z936⟩,⟨Z1749,Z5950,Z1749,Z1749⟩,⟨(R u116 Z2674 116),Z6741,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3665,Z7401,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3759,(R Z7445 u101 101),(R u65 Z65 65)⟩,⟨(R u116 Z1022 116),Z5176,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1844 u52 52),(R Z6015 u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2795,Z6790,Z2795,Z2795⟩⟩,⟨⟨Z291,Z4753,(R Z7589 u101 101),Z291⟩,⟨Z1185,Z5306,Z1185,Z1185⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6242,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3049 u115 115),(R Z6928 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z530,Z4876,(R Z7761 u118 118),Z530⟩,⟨(R u89 Z1402 89),Z5561,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2280 112),Z6398,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7072,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z735,Z5059,Z735,Z735⟩,⟨(R u32 Z1575 32),Z5798,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2432 112),(R Z6626 u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3465,Z7318,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z158,Z3828,(R Z7484 u119 119),Z158⟩,⟨Z1070,Z5213,Z1070,Z1070⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6052,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2924 113),Z6816,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z320,Z4773,Z7616,Z320⟩,⟨(R u32 Z1216 32),Z5389,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2150,Z6286,Z2150,Z2150⟩,⟨Z3121,Z6961,Z3121,Z3121⟩⟩,⟨⟨(R u10 Z567 10),Z4916,(R (R Z7813 u101 101) u119 119),(R u10 Z567 10)⟩,⟨(R u96 Z1446 96),Z5618,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,(R Z6436 u119 119),Z2314,Z2314⟩,⟨Z3328,(R Z7102 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z774,Z5078,Z774,Z774⟩,⟨(R u32 Z1628 32),Z5832,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2477 112),(R (R Z6676 u118 118) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3527,Z7341,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z186,Z3864,Z7510,Z186⟩,⟨Z1098,Z5249,Z1098,Z1098⟩,⟨(R (R Z1974 u101 101) u118 118),Z6096,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6856 u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z349 u67 67),Z4806,Z7650,(R Z349 u67 67)⟩,⟨(R u89 Z1287 89),Z5473,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R Z2187 u74 74),Z6322,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3155,(R Z6993 u101 101),Z3155,Z3155⟩⟩,⟨⟨Z634,Z4981,(R (R Z7844 u118 118) u119 119),Z634⟩,⟨(R u89 Z1503 89),Z5678,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2347 u101 101),(R Z6476 u118 118),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3385,Z7135,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5114,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5868,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6723 u101 101),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3632,Z7381,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z262,Z3886,(R (R Z7557 u118 118) u119 119),Z262⟩,⟨Z1133,Z5275,Z1133,Z1133⟩,⟨(R u48 Z2041 48),Z6141,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2999,(R Z6880 u119 119),Z2999,Z2999⟩⟩,⟨⟨(R u10 Z471 10),Z4851,(R Z7684 u119 119),(R u10 Z471 10)⟩,⟨Z1348,Z5504,Z1348,Z1348⟩,⟨Z2238,Z6354,Z2238,Z2238⟩,⟨(R Z3210 u118 118),(R Z7028 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z669 u73 73),Z5026,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1531 32),Z5733,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2386 112),(R Z6554 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3434,(R Z7168 u119 119),Z3434,Z3434⟩⟩,⟨⟨(R u51 Z955 51),Z5144,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1756,Z5958,Z1756,Z1756⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6746,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,⟨Z3672,(R Z7407 u119 119),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3763,Z7451,(R Z87 u74 74)⟩,⟨(R u116 Z1028 116),Z5184,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u99 Z1848 99),Z6024,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u51 Z2805 51),Z6796,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z295,Z4757,Z7594,Z295⟩,⟨Z1195,Z5310,Z1195,Z1195⟩,⟨Z2115,Z6254,Z2115,Z2115⟩,⟨Z3075,(R Z6942 u119 119),Z3075,Z3075⟩⟩,⟨⟨(R Z536 u9 9),Z4896,(R Z7765 u119 119),(R Z536 u9 9)⟩,⟨Z1411,Z5565,Z1411,Z1411⟩,⟨(R u112 Z2287 112),Z6404,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7081,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z739,Z5063,Z739,Z739⟩,⟨(R u32 Z1580 32),Z5804,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2436 112),(R Z6635 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3493,(R Z7324 u101 101),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3832,Z7489,(R Z162 u2 2)⟩,⟨Z1077,Z5221,Z1077,Z1077⟩,⟨Z1927,Z6064,Z1927,Z1927⟩,⟨(R u113 Z2933 113),Z6822,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z326 u5 5),Z4779,(R Z7625 u118 118),(R Z326 u5 5)⟩,⟨(R u96 Z1229 96),Z5423,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u10 Z2156 10),Z6294,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3133,(R Z6967 u119 119),Z3133,Z3133⟩⟩,⟨⟨Z574,Z4927,(R Z7817 u101 101),Z574⟩,⟨(R u96 Z1457 96),Z5635,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2327,Z6446,Z2327,Z2327⟩,⟨Z3337,Z7106,Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5092,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z5843,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2481 112),(R Z6688 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3536,(R Z7358 u119 119),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3870,Z7528,(R Z190 u67 67)⟩,⟨Z1103,Z5259,Z1103,Z1103⟩,⟨Z1980,Z6108,Z1980,Z1980⟩,⟨Z2985,(R Z6862 u101 101),Z2985,Z2985⟩⟩,⟨⟨Z354,Z4816,(R (R Z7663 u101 101) u119 119),Z354⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5478,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2199,(R Z6333 u119 119),Z2199,Z2199⟩,⟨Z3163,Z7000,Z3163,Z3163⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4989,(R Z7850 u119 119),(R (R Z644 u5 5) u9 9)⟩,⟨Z1508,Z5693,Z1508,Z1508⟩,⟨(R u48 Z2351 48),Z6484,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3397,(R (R Z7148 u101 101) u119 119),Z3397,Z3397⟩⟩,⟨⟨Z923,Z5122,Z923,Z923⟩,⟨(R u96 Z1658 96),Z5872,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6729,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3639,(R Z7391 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4736,(R Z7561 u119 119),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1145 u118 118),Z5281,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u48 Z2048 48),(R Z6152 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3009,(R Z6893 u101 101),Z3009,Z3009⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4858,(R Z7741 u101 101),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R Z1381 u25 25),Z5511,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2249 48),(R Z6370 u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3226,Z7035,Z3226,Z3226⟩⟩,⟨⟨(R u10 Z677 10),Z5037,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1535 32),Z5744,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2403 48),Z6564,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3446,Z7294,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5148,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1761 u97 97),Z5970,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R (R Z2731 u101 101) u118 118) u119 119),Z6767,(R (R (R Z2731 u101 101) u118 118) u119 119),(R (R (R Z2731 u101 101) u118 118) u119 119)⟩,⟨Z3697,Z7413,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3813,(R Z7469 u118 118),(R u1 Z99 1)⟩,⟨(R u116 Z1034 116),Z5190,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6032,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2840,Z6805,Z2840,Z2840⟩⟩,⟨⟨Z299,Z4761,(R (R Z7607 u101 101) u118 118),Z299⟩,⟨(R Z1199 u119 119),Z5332,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6266,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u116 Z3086 116),Z6949,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z548,Z4901,(R (R Z7798 u101 101) u118 118),Z548⟩,⟨(R u32 Z1425 32),Z5582,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2304,(R Z6420 u101 101),Z2304,Z2304⟩,⟨Z3318,(R Z7090 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z748,Z5067,Z748,Z748⟩,⟨(R u96 Z1600 96),Z5810,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2466 48),(R Z6639 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3505,Z7329,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z178,Z3852,(R Z7496 u118 118),Z178⟩,⟨Z1088,Z5231,Z1088,Z1088⟩,⟨Z1932,Z6076,Z1932,Z1932⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6827,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z335,Z4785,Z7630,Z335⟩,⟨(R u96 Z1238 96),Z5434,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2168,Z6299,Z2168,Z2168⟩,⟨Z3145,Z6972,Z3145,Z3145⟩⟩,⟨⟨(R Z612 u74 74),Z4956,(R Z7826 u118 118),(R Z612 u74 74)⟩,⟨Z1486,Z5644,Z1486,Z1486⟩,⟨Z2334,Z6456,Z2334,Z2334⟩,⟨Z3352,(R Z7113 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5097,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),Z5852,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2485 112),(R Z6698 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3613,(R Z7370 u101 101),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3874,(R (R Z7541 u101 101) u118 118),(R u65 Z225 65)⟩,⟨Z1114,Z5263,Z1114,Z1114⟩,⟨(R Z2002 u35 35),Z6118,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2991,Z6867,Z2991,Z2991⟩⟩,⟨⟨Z377,Z4822,(R Z7669 u119 119),Z377⟩,⟨(R u10 Z1324 10),Z5486,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u99 Z2223 99),Z6338,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3181,(R Z7013 u101 101),Z3181,Z3181⟩⟩,⟨⟨Z653,Z5002,Z653,Z653⟩,⟨Z1512,Z5706,Z1512,Z1512⟩,⟨(R u48 Z2362 48),Z6490,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3417,(R Z7154 u119 119),Z3417,Z3417⟩⟩,⟨⟨(R Z931 u81 81),Z5128,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5907,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u116 Z2670 116),Z6735,(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3658,Z7395,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z277,Z4741,Z7566,Z277⟩,⟨Z1161,Z5288,Z1161,Z1161⟩,⟨(R u112 Z2064 112),(R Z6156 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u51 Z3019 51),Z6899,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z512,Z4863,(R Z7747 u101 101),Z512⟩,⟨(R u89 Z1390 89),Z5534,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2259 48),(R Z6382 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3236,Z7056,Z3236,Z3236⟩⟩,⟨⟨Z706,Z5050,Z706,Z706⟩,⟨(R u96 Z1549 96),Z5752,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2407 48),(R (R Z6610 u101 101) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3452,(R Z7303 u119 119),Z3452,Z3452⟩⟩,⟨⟨Z991,Z5159,Z991,Z991⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5982,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨Z2754,(R Z6775 u119 119),Z2754,Z2754⟩,⟨Z3704,(R Z7419 u119 119),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3738,(R Z7430 u119 119),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1017,Z5171,Z1017,Z1017⟩,⟨Z1833,(R Z6010 u118 118),Z1833,Z1833⟩,⟨(R u51 Z2792 51),Z6783,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z287,Z4750,Z7575,Z287⟩,⟨Z1175,Z5303,Z1175,Z1175⟩,⟨(R u112 Z2076 112),Z6234,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3044,(R Z6924 u101 101),Z3044,Z3044⟩⟩,⟨⟨Z521,Z4871,Z7753,Z521⟩,⟨(R u89 Z1399 89),Z5555,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2274 112),Z6394,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3262 u119 119),Z7066,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z721,Z5056,Z721,Z721⟩,⟨(R u96 Z1560 96),Z5793,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2429 112),(R Z6620 u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3462,(R Z7312 u101 101),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z147,Z3825,(R Z7481 u118 118),Z147⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5203,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1873,Z6046,Z1873,Z1873⟩,⟨(R u116 Z2885 116),(R Z6813 u118 118),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z310,Z4767,(R Z7613 u118 118),Z310⟩,⟨(R u32 Z1210 32),Z5368,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2144,(R Z6280 u119 119),Z2144,Z2144⟩,⟨Z3108,Z6957,Z3108,Z3108⟩⟩,⟨⟨(R Z563 u67 67),Z4910,(R (R Z7809 u101 101) u118 118),(R Z563 u67 67)⟩,⟨(R u96 Z1440 96),Z5597,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2311,(R Z6433 u119 119),Z2311,Z2311⟩,⟨Z3325,Z7097,Z3325,Z3325⟩⟩,⟨⟨Z765,Z5072,Z765,Z765⟩,⟨(R u96 Z1605 96),Z5815,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2474 112),Z6648,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3522,Z7336,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z183,Z3861,(R Z7504 u101 101),Z183⟩,⟨(R Z1094 u81 81),Z5240,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R (R Z1971 u101 101) u118 118),Z6090,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2965,(R Z6844 u119 119),Z2965,Z2965⟩⟩,⟨⟨Z346,Z4803,(R Z7647 u118 118),Z346⟩,⟨(R u96 Z1247 96),Z5459,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2184 u74 74),Z6312,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3152,Z6979,Z3152,Z3152⟩⟩,⟨⟨Z621,Z4965,Z7831,Z621⟩,⟨(R u89 Z1499 89),Z5671,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2344,Z6466,Z2344,Z2344⟩,⟨Z3378,(R Z7132 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5106,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5862,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6712,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3618,(R Z7378 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z244 u101 101),Z3880,(R Z7548 u119 119),(R Z244 u101 101)⟩,⟨Z1126,Z5270,Z1126,Z1126⟩,⟨(R u48 Z2035 48),Z6130,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2996,(R Z6877 u118 118),Z2996,Z2996⟩⟩,⟨⟨Z403,Z4848,(R Z7680 u118 118),Z403⟩,⟨(R u89 Z1338 89),Z5501,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u99 Z2232 99),Z6348,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3206 u118 118),Z7019,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z665 u73 73),Z5022,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1522 32),Z5723,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2377 112),Z6544,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3425,(R Z7164 u118 118),Z3425,Z3425⟩⟩,⟨⟨Z942,Z5141,Z942,Z942⟩,⟨Z1750,Z5951,Z1750,Z1750⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z6743 u118 118),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,⟨Z3666,(R Z7403 u101 101),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3760,Z7446,(R u65 Z67 65)⟩,⟨(R u116 Z1024 116),Z5177,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u99 Z1845 99),(R Z6016 u119 119),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2796,Z6791,Z2796,Z2796⟩⟩,⟨⟨Z292,Z4754,Z7590,Z292⟩,⟨Z1186,Z5307,Z1186,Z1186⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6245,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3050 u115 115),Z6930,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z531,Z4878,(R Z7762 u118 118),Z531⟩,⟨Z1403,Z5562,Z1403,Z1403⟩,⟨(R u112 Z2281 112),Z6400,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7078 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z736,Z5060,Z736,Z736⟩,⟨(R u32 Z1576 32),Z5799,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2433 112),(R Z6628 u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3467,Z7319,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z159,Z3829,(R Z7485 u119 119),Z159⟩,⟨Z1071,Z5217,Z1071,Z1071⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6054,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2927 113),Z6817,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z322 u5 5),Z4774,Z7617,(R Z322 u5 5)⟩,⟨(R u32 Z1218 32),Z5414,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u10 Z2151 10),Z6288,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6963 u101 101),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u10 Z568 10),Z4919,(R (R Z7814 u101 101) u119 119),(R u10 Z568 10)⟩,⟨(R u96 Z1450 96),Z5621,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2315,Z6440,Z2315,Z2315⟩,⟨Z3331,(R Z7103 u119 119),Z3331,Z3331⟩⟩,⟨⟨Z775,Z5083,Z775,Z775⟩,⟨(R u32 Z1629 32),Z5833,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2478 112),(R Z6680 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3528,(R Z7354 u101 101),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z187,Z3866,(R Z7523 u101 101),Z187⟩,⟨Z1100,Z5253,Z1100,Z1100⟩,⟨(R (R Z1975 u101 101) u118 118),Z6098,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z2978,(R (R Z6858 u101 101) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R Z351 u67 67),Z4808,Z7651,(R Z351 u67 67)⟩,⟨(R u89 Z1293 89),Z5474,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2188 u74 74),Z6324,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3156,Z6994,Z3156,Z3156⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4982,(R Z7846 u118 118),(R (R Z639 u5 5) u9 9)⟩,⟨(R u89 Z1504 89),Z5679,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2348,(R Z6477 u119 119),Z2348,Z2348⟩,⟨Z3393,Z7136,Z3393,Z3393⟩⟩,⟨⟨Z920,Z5116,Z920,Z920⟩,⟨(R u96 Z1655 96),Z5869,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2556 113),(R Z6726 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,(R (R Z7388 u118 118) u119 119),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z263,Z4733,(R Z7558 u118 118),Z263⟩,⟨Z1138,Z5277,Z1138,Z1138⟩,⟨(R u48 Z2044 48),Z6142,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z3004 51),Z6881,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u10 Z472 10),Z4852,Z7685,(R u10 Z472 10)⟩,⟨(R Z1359 u74 74),Z5505,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2243 48),Z6356,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3211,(R Z7029 u118 118),Z3211,Z3211⟩⟩,⟨⟨(R Z670 u73 73),Z5027,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1532 32),Z5735,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2387 112),(R Z6556 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3437,(R Z7169 u119 119),Z3437,Z3437⟩⟩,⟨⟨(R Z957 u17 17),Z5145,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1757,Z5965,Z1757,Z1757⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6747,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3675,Z7409,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3764,Z7452,(R u1 Z89 1)⟩,⟨Z1029,Z5185,Z1029,Z1029⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6026,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u51 Z2806 51),(R Z6798 u101 101),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z296,Z4758,Z7595,Z296⟩,⟨(R Z1196 u119 119),Z5312,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2121,Z6256,Z2121,Z2121⟩,⟨(R Z3077 u52 52),Z6943,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z538 u9 9),Z4897,Z7766,(R Z538 u9 9)⟩,⟨(R u32 Z1419 32),Z5578,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7082,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z740,Z5064,Z740,Z740⟩,⟨(R u32 Z1581 32),Z5805,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2456 48),(R Z6636 u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3495,Z7325,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3847,Z7491,(R Z163 u2 2)⟩,⟨Z1078,Z5224,Z1078,Z1078⟩,⟨Z1929,(R Z6070 u101 101),Z1929,Z1929⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6824 u118 118),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z329,Z4782,(R Z7626 u118 118),Z329⟩,⟨(R u96 Z1232 96),Z5427,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2157,Z6296,Z2157,Z2157⟩,⟨Z3139,Z6968,Z3139,Z3139⟩⟩,⟨⟨(R u10 Z579 10),Z4928,(R (R Z7823 u118 118) u119 119),(R u10 Z579 10)⟩,⟨(R u96 Z1458 96),Z5636,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2328,Z6448,Z2328,Z2328⟩,⟨Z3339,Z7108,Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5093,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z5845,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2482 112),(R Z6692 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3538,Z7359,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3871,Z7529,(R Z191 u67 67)⟩,⟨Z1104,Z5260,Z1104,Z1104⟩,⟨Z1981,Z6110,Z1981,Z1981⟩,⟨Z2988,(R Z6864 u118 118),Z2988,Z2988⟩⟩,⟨⟨Z356,Z4817,(R Z7664 u101 101),Z356⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5479,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2205,(R Z6334 u119 119),Z2205,Z2205⟩,⟨Z3175,(R Z7009 u101 101),Z3175,Z3175⟩⟩,⟨⟨Z647,Z4992,(R Z7851 u119 119),Z647⟩,⟨(R u89 Z1509 89),Z5701,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2352 48),Z6485,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3399,(R Z7149 u101 101),Z3399,Z3399⟩⟩,⟨⟨Z926,Z5124,Z926,Z926⟩,⟨Z1712,Z5874,Z1712,Z1712⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6730,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3641,(R Z7392 u119 119),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4737,(R Z7562 u119 119),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1147 u118 118),Z5283,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2050 48),(R Z6153 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z3016 51),Z6894,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4859,(R (R Z7743 u101 101) u118 118),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R Z1383 u25 25),Z5516,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2253 48),(R Z6372 u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3228,Z7036,Z3228,Z3228⟩⟩,⟨⟨(R u10 Z678 10),Z5039,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1546 96),Z5745,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2404 48),Z6566,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3447,Z7295,Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5152,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1762 u97 97),Z5974,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2748,Z6769,Z2748,Z2748⟩,⟨Z3699,(R Z7415 u101 101),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3816,(R Z7470 u119 119),(R u1 Z100 1)⟩,⟨Z1036,Z5192,Z1036,Z1036⟩,⟨(R u116 Z1856 116),Z6038,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2843,Z6806,Z2843,Z2843⟩⟩,⟨⟨Z300,Z4762,(R (R Z7608 u101 101) u119 119),Z300⟩,⟨(R Z1200 u119 119),Z5342,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2136,Z6268,Z2136,Z2136⟩,⟨(R u116 Z3087 116),(R Z6951 u101 101),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z557,Z4903,(R (R Z7799 u101 101) u119 119),Z557⟩,⟨(R u32 Z1426 32),Z5583,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2305,Z6422,Z2305,Z2305⟩,⟨Z3319,(R Z7091 u119 119),Z3319,Z3319⟩⟩,⟨⟨Z749,Z5068,Z749,Z749⟩,⟨(R u96 Z1601 96),Z5811,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2467 48),(R Z6640 u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3510,Z7330,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z179,Z3854,(R Z7497 u119 119),Z179⟩,⟨(R Z1089 u81 81),Z5233,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1934,(R Z6082 u118 118),Z1934,Z1934⟩,⟨Z2946,Z6828,Z2946,Z2946⟩⟩,⟨⟨Z336,Z4790,Z7631,Z336⟩,⟨(R u96 Z1241 96),Z5439,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2170,Z6300,Z2170,Z2170⟩,⟨Z3146,(R Z6974 u101 101),Z3146,Z3146⟩⟩,⟨⟨(R Z614 u74 74),Z4957,(R Z7827 u119 119),(R Z614 u74 74)⟩,⟨(R Z1488 u25 25),Z5646,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2337,(R Z6462 u101 101),Z2337,Z2337⟩,⟨Z3355,(R Z7114 u119 119),Z3355,Z3355⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5098,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),Z5857,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2487 112),(R Z6700 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3614,(R (R Z7372 u101 101) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3875,(R (R Z7542 u101 101) u119 119),(R u65 Z226 65)⟩,⟨Z1115,Z5264,Z1115,Z1115⟩,⟨(R u99 Z2010 99),Z6120,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2992,Z6868,Z2992,Z2992⟩⟩,⟨⟨Z378,Z4827,Z7670,Z378⟩,⟨Z1325,Z5487,Z1325,Z1325⟩,⟨(R u99 Z2224 99),Z6340,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3182,(R Z7014 u101 101),Z3182,Z3182⟩⟩,⟨⟨Z658,Z5007,Z658,Z658⟩,⟨Z1516,Z5707,Z1516,Z1516⟩,⟨(R u48 Z2363 48),Z6492,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3418,Z7155,Z3418,Z3418⟩⟩,⟨⟨(R Z932 u81 81),Z5133,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5923 u101 101),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2671 116),Z6736,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3660,Z7397,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z282,Z4742,Z7568,Z282⟩,⟨Z1164,Z5290,Z1164,Z1164⟩,⟨(R u112 Z2065 112),Z6158,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3022 u57 57),Z6917,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z517,Z4865,(R Z7749 u118 118),Z517⟩,⟨Z1394,Z5537,Z1394,Z1394⟩,⟨(R u48 Z2260 48),(R Z6384 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3249,Z7058,Z3249,Z3249⟩⟩,⟨⟨Z707,Z5051,Z707,Z707⟩,⟨(R u96 Z1556 96),Z5760,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),(R (R Z6612 u101 101) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3454,Z7305,Z3454,Z3454⟩⟩,⟨⟨Z992,Z5160,Z992,Z992⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5990,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6777,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3706,Z7420,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3756,Z7431,(R u65 Z62 65)⟩,⟨Z1018,Z5173,Z1018,Z1018⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z6012 u118 118),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u51 Z2793 51),Z6786,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z289,Z4751,Z7576,Z289⟩,⟨Z1177,Z5304,Z1177,Z1177⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨(R Z3046 u115 115),Z6925,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z522,Z4874,(R (R Z7759 u118 118) u119 119),Z522⟩,⟨(R u89 Z1400 89),Z5557,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2275 112),Z6395,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3264,Z7067,Z3264,Z3264⟩⟩,⟨⟨(R Z723 u74 74),Z5057,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1573 32),Z5794,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),(R Z6622 u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3463,(R Z7315 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z150,Z3826,(R Z7482 u118 118),Z150⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5208,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6048,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6814 u119 119),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z317,Z4768,(R Z7614 u119 119),Z317⟩,⟨(R u32 Z1212 32),Z5375,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u10 Z2145 10),Z6282,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3109,Z6958,Z3109,Z3109⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4911,(R (R Z7810 u101 101) u118 118),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z5603,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R Z6434 u119 119),Z2312,Z2312⟩,⟨Z3326,(R Z7099 u101 101),Z3326,Z3326⟩⟩,⟨⟨Z772,Z5073,Z772,Z772⟩,⟨(R u96 Z1606 96),Z5816,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2475 112),Z6650,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3524,(R Z7338 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z184,Z3862,Z7505,Z184⟩,⟨Z1095,Z5242,Z1095,Z1095⟩,⟨(R Z1972 u101 101),Z6092,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6846,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z347 u67 67),Z4804,(R Z7648 u119 119),(R Z347 u67 67)⟩,⟨(R u89 Z1281 89),Z5463,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2185 u74 74),(R Z6318 u101 101),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3153,Z6980,Z3153,Z3153⟩⟩,⟨⟨Z622,Z4969,Z7832,Z622⟩,⟨Z1500,Z5675,Z1500,Z1500⟩,⟨(R Z2345 u101 101),Z6468,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3380,(R Z7133 u119 119),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5107,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5864,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6718,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3619,(R Z7379 u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z247,Z3881,Z7550,Z247⟩,⟨Z1127,Z5271,Z1127,Z1127⟩,⟨(R u48 Z2038 48),Z6132,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2997,(R Z6878 u119 119),Z2997,Z2997⟩⟩,⟨⟨Z404,Z4849,(R Z7682 u119 119),Z404⟩,⟨(R u89 Z1340 89),Z5502,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u99 Z2233 99),Z6350,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3207,Z7020,Z3207,Z3207⟩⟩,⟨⟨(R Z666 u73 73),Z5024,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1523 32),Z5724,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2378 112),(R Z6550 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3427,(R Z7165 u118 118),Z3427,Z3427⟩⟩,⟨⟨(R u51 Z943 51),Z5142,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1753,Z5954,Z1753,Z1753⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z6744 u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,⟨Z3668,Z7404,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3761,(R Z7449 u119 119),(R u65 Z68 65)⟩,⟨(R u116 Z1025 116),Z5178,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u99 Z1846 99),Z6020,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2797,Z6792,Z2797,Z2797⟩⟩,⟨⟨Z293,Z4755,(R Z7592 u118 118),Z293⟩,⟨Z1188,Z5308,Z1188,Z1188⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6246,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3051 u115 115),Z6933,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z533 u9 9),Z4879,(R Z7763 u119 119),(R Z533 u9 9)⟩,⟨Z1404,Z5563,Z1404,Z1404⟩,⟨(R u112 Z2285 112),Z6401,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7079,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z737,Z5061,Z737,Z737⟩,⟨(R u32 Z1577 32),Z5800,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2434 112),(R Z6633 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,Z7320,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z160,Z3830,Z7486,Z160⟩,⟨Z1072,Z5218,Z1072,Z1072⟩,⟨Z1924,Z6056,Z1924,Z1924⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6819,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z323 u5 5),Z4775,(R (R Z7623 u118 118) u119 119),(R Z323 u5 5)⟩,⟨(R u32 Z1219 32),Z5417,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2153,Z6290,Z2153,Z2153⟩,⟨(R (R Z3131 u53 53) u57 57),Z6964,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u10 Z569 10),Z4922,(R Z7815 u101 101),(R u10 Z569 10)⟩,⟨(R u96 Z1452 96),Z5624,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2318,Z6442,Z2318,Z2318⟩,⟨Z3333,Z7104,Z3333,Z3333⟩⟩,⟨⟨Z777,Z5088,Z777,Z777⟩,⟨(R u32 Z1632 32),Z5836,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2479 112),(R Z6684 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3531,Z7355,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3868,(R Z7526 u118 118),(R Z188 u67 67)⟩,⟨Z1101,Z5257,Z1101,Z1101⟩,⟨(R Z1976 u118 118),Z6100,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2983,(R (R Z6859 u101 101) u119 119),Z2983,Z2983⟩⟩,⟨⟨(R Z352 u67 67),Z4811,(R Z7660 u101 101),(R Z352 u67 67)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5476,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2189,(R Z6330 u118 118),Z2189,Z2189⟩,⟨Z3157,(R Z6996 u118 118),Z3157,Z3157⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4984,(R Z7848 u118 118),(R (R Z640 u5 5) u9 9)⟩,⟨(R u89 Z1505 89),Z5688,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2349 48),(R Z6478 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,(R Z7145 u101 101),Z3394,Z3394⟩⟩,⟨⟨Z921,Z5117,Z921,Z921⟩,⟨(R u96 Z1656 96),Z5870,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2557 113),(R Z6727 u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3635,(R Z7389 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z267,Z4734,(R Z7559 u118 118),Z267⟩,⟨Z1142,Z5278,Z1142,Z1142⟩,⟨(R u48 Z2045 48),Z6143,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3005,Z6883,Z3005,Z3005⟩⟩,⟨⟨(R u10 Z475 10),Z4854,Z7686,(R u10 Z475 10)⟩,⟨Z1360,Z5506,Z1360,Z1360⟩,⟨(R u48 Z2247 48),Z6362,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3222,(R Z7032 u119 119),Z3222,Z3222⟩⟩,⟨⟨Z671,Z5028,Z671,Z671⟩,⟨(R u32 Z1533 32),Z5737,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2389 112),Z6560,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3443,Z7170,Z3443,Z3443⟩⟩,⟨⟨Z967,Z5146,Z967,Z967⟩,⟨(R Z1759 u97 97),Z5966,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u116 Z2680 116),Z6765,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3677,Z7410,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3810,(R (R Z7464 u101 101) u119 119),(R u1 Z90 1)⟩,⟨(R u116 Z1030 116),Z5186,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6028,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨Z2807,(R Z6802 u119 119),Z2807,Z2807⟩⟩,⟨⟨Z297,Z4759,Z7596,Z297⟩,⟨(R Z1197 u119 119),Z5318,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6262 u101 101),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z3078 u52 52),Z6946,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z544,Z4898,Z7767,Z544⟩,⟨(R u32 Z1420 32),Z5579,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2300,Z6412,Z2300,Z2300⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7085,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z746,Z5065,Z746,Z746⟩,⟨(R u32 Z1582 32),Z5807,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2457 48),(R Z6637 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3496,(R Z7327 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3848,(R Z7493 u101 101),(R Z164 u2 2)⟩,⟨Z1082,Z5227,Z1082,Z1082⟩,⟨Z1930,(R Z6072 u101 101),Z1930,Z1930⟩,⟨(R u113 Z2936 113),(R Z6825 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z330,Z4783,(R Z7627 u119 119),Z330⟩,⟨(R u96 Z1235 96),Z5429,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2164,Z6297,Z2164,Z2164⟩,⟨Z3140,Z6969,Z3140,Z3140⟩⟩,⟨⟨(R u10 Z580 10),Z4932,(R Z7824 u118 118),(R u10 Z580 10)⟩,⟨Z1466,Z5637,Z1466,Z1466⟩,⟨Z2331,Z6453,Z2331,Z2331⟩,⟨Z3341,(R Z7110 u101 101),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5094,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z5846,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2483 112),(R Z6694 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3572,Z7360,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3872,Z7530,(R Z192 u67 67)⟩,⟨Z1105,Z5261,Z1105,Z1105⟩,⟨Z1992,Z6112,Z1992,Z1992⟩,⟨Z2989,(R Z6865 u119 119),Z2989,Z2989⟩⟩,⟨⟨Z359,Z4818,(R Z7665 u101 101),Z359⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5480,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2208,(R Z6335 u119 119),Z2208,Z2208⟩,⟨Z3176,(R (R Z7011 u101 101) u118 118),Z3176,Z3176⟩⟩,⟨⟨Z648,Z4993,Z7852,Z648⟩,⟨(R u89 Z1510 89),Z5702,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2359 48),Z6486,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3412,(R Z7150 u101 101),Z3412,Z3412⟩⟩,⟨⟨Z927,Z5125,Z927,Z927⟩,⟨Z1723,Z5883,Z1723,Z1723⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6732,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3654,(R Z7393 u119 119),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4738,(R Z7563 u119 119),(R (R Z272 u2 2) u5 5)⟩,⟨Z1148,Z5284,Z1148,Z1148⟩,⟨(R u112 Z2058 112),(R Z6154 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z3017 51),(R Z6896 u118 118),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4861,(R (R Z7744 u101 101) u119 119),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u89 Z1388 89),Z5524,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2254 48),Z6374,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3234,Z7054,Z3234,Z3234⟩⟩,⟨⟨(R u10 Z689 10),Z5040,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u96 Z1547 96),Z5746,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),Z6568,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3449,Z7300,Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5157,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1763 u97 97),Z5978,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2749,(R Z6771 u101 101),Z2749,Z2749⟩,⟨Z3701,Z7416,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3817,Z7472,(R u1 Z102 1)⟩,⟨Z1042,Z5193,Z1042,Z1042⟩,⟨(R u116 Z1858 116),Z6040,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2844,Z6808,Z2844,Z2844⟩⟩,⟨⟨Z305,Z4763,(R Z7609 u101 101),Z305⟩,⟨(R u32 Z1203 32),Z5353,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2138,(R Z6274 u118 118),Z2138,Z2138⟩,⟨(R u116 Z3093 116),Z6952,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4904,(R Z7800 u101 101),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z5584,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2306,Z6424,Z2306,Z2306⟩,⟨Z3321,Z7093,Z3321,Z3321⟩⟩,⟨⟨Z761,Z5069,Z761,Z761⟩,⟨(R u96 Z1602 96),Z5812,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2471 48),Z6642,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3515,Z7331,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z180,Z3858,Z7498,Z180⟩,⟨(R Z1090 u81 81),Z5234,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1943,(R Z6084 u118 118),Z1943,Z1943⟩,⟨Z2958,(R Z6840 u101 101),Z2958,Z2958⟩⟩,⟨⟨Z340,Z4794,Z7632,Z340⟩,⟨(R u96 Z1242 96),Z5445,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2176,Z6302,Z2176,Z2176⟩,⟨Z3147,Z6975,Z3147,Z3147⟩⟩,⟨⟨Z616,Z4959,(R Z7828 u119 119),Z616⟩,⟨(R Z1489 u25 25),Z5649,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2340,(R Z6463 u101 101),Z2340,Z2340⟩,⟨Z3359,Z7116,Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5101,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z5858,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2507 113),Z6704,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,(R (R Z7373 u101 101) u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3877,(R Z7544 u101 101),(R u65 Z231 65)⟩,⟨Z1121,Z5265,Z1121,Z1121⟩,⟨(R u99 Z2021 99),Z6121,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2993,(R (R Z6874 u118 118) u119 119),Z2993,Z2993⟩⟩,⟨⟨Z379,Z4828,Z7671,Z379⟩,⟨(R u10 Z1327 10),Z5489,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u99 Z2226 99),Z6342,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3184,(R Z7015 u101 101),Z3184,Z3184⟩⟩,⟨⟨Z659,Z5014,Z659,Z659⟩,⟨Z1519,Z5712,Z1519,Z1519⟩,⟨(R u48 Z2364 48),(R Z6538 u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3420,Z7156,Z3420,Z3420⟩⟩,⟨⟨(R Z933 u81 81),Z5137,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z5934 u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2672 116),Z6738,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3661,Z7398,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z283,Z4743,Z7571,Z283⟩,⟨Z1165,Z5291,Z1165,Z1165⟩,⟨(R u112 Z2070 112),Z6160,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3031,Z6919,Z3031,Z3031⟩⟩,⟨⟨Z518,Z4866,(R Z7750 u119 119),Z518⟩,⟨Z1395,Z5551,Z1395,Z1395⟩,⟨(R u48 Z2261 48),(R Z6386 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3258 u119 119),(R Z7060 u101 101),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z717,Z5052,Z717,Z717⟩,⟨(R u96 Z1557 96),Z5785,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2410 48),(R (R Z6614 u101 101) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3455,Z7307,Z3455,Z3455⟩⟩,⟨⟨(R Z1014 u52 52),Z5161,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5992,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6778,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3708,Z7421,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36924 ok36924)
