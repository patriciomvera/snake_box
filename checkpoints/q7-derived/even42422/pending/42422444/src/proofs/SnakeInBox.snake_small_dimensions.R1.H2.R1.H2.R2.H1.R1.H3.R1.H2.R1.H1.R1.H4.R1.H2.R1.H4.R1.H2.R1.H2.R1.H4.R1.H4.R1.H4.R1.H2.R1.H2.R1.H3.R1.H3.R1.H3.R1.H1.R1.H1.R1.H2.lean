import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s10499 : Store4 := (node (node (node (node (node (lf 1188989885655154697) (lf 68727060930637) (lf 884786) (lf 1188989885655154697)) (node (lf 1319071) (lf 3244303) (lf 1319071) (lf 1319071)) (node (lf 65424633258023) (lf 3342709) (lf 65424633258023) (lf 65424633258023)) (node (lf 999913480378728590) (lf 9530425358) (lf 999913480378728590) (lf 999913480378728590))) (node (node (lf 1207006484530069517) (lf 68727329169461) (lf 966726) (lf 1207006484530069517)) (node (lf 161631833538599) (lf 3309863) (lf 161631833538599) (lf 161631833538599)) (node (lf 12685058205) (lf 2105382) (lf 12685058205) (lf 12685058205)) (node (lf 14899937495) (lf 137449289236506) (lf 14899937495) (lf 14899937495))) (node (node (lf 417819) (lf 114248065300118170422165562) (lf 417819) (lf 417819)) (node (lf 33538124898341) (lf 3342661) (lf 33538124898341) (lf 33538124898341)) (node (lf 117111747322053) (lf 84671790792716) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 573478) (lf 14832804045) (lf 14832804045))) (node (node (lf 6107160603) (lf 2105597) (lf 6107160603) (lf 6107160603)) (node (lf 32439284441139) (lf 3228003) (lf 32439284441139) (lf 32439284441139)) (node (lf 1486246156383649867) (lf 9396125708) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1777825) (lf 13556596778) (lf 1777825) (lf 1777825)))) (node (node (node (lf 92369178460297) (lf 13429788191944845393964) (lf 13153910852) (lf 92369178460297)) (node (lf 1351717) (lf 3473693) (lf 1351717) (lf 1351717)) (node (lf 12416622761) (lf 3424633) (lf 12416622761) (lf 12416622761)) (node (lf 14027432137) (lf 84665214222362) (lf 14027432137) (lf 14027432137))) (node (node (lf 112711552966797) (lf 138555110105268) (lf 137452510462026) (lf 112711552966797)) (node (lf 57727112241189) (lf 3244331) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228341791) (lf 78074452492296) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 11006427172) (lf 14564384981) (lf 14564384981))) (node (node (lf 14228553884) (lf 139654822838458) (lf 14228553884) (lf 14228553884)) (node (lf 59926403915789) (lf 3260743) (lf 59926403915789) (lf 59926403915789)) (node (lf 179225630408775) (lf 76969169731596) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070935) (lf 16375513126) (lf 14967070935) (lf 14967070935))) (node (node (lf 10478164998020239958042) (lf 3252619) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 3959873587) (lf 3178857) (lf 3959873587) (lf 3959873587)) (node (lf 1679437) (lf 90169483231246) (lf 1679437) (lf 1679437)) (node (lf 23757471850) (lf 966698) (lf 23757471850) (lf 23757471850)))) (node (node (node (lf 1171597) (lf 13577380161131920359472) (lf 134153572876356) (lf 1171597)) (node (lf 160532187676709) (lf 3195173) (lf 160532187676709) (lf 160532187676709)) (node (lf 67623924949035) (lf 3277179) (lf 67623924949035) (lf 67623924949035)) (node (lf 1744981) (lf 84669375070234) (lf 1744981) (lf 1744981))) (node (node (lf 1216014783430770703) (lf 13798732086666477846582) (lf 16778215528) (lf 1216014783430770703)) (node (lf 101166882300068) (lf 3473717) (lf 101166882300068) (lf 101166882300068)) (node (lf 2105535) (lf 74773770354696) (lf 2105535) (lf 2105535)) (node (lf 67626072629275) (lf 11006820388) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 1253401) (lf 139105067245757) (lf 1253401) (lf 1253401)) (node (lf 1433647) (lf 3244363) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 909804095509250060) (lf 44535120453701) (lf 44535120453701)) (node (lf 14966972575) (lf 409642) (lf 14966972575) (lf 14966972575))) (node (node (lf 10551960982613844549658) (lf 3482023) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1482805) (lf 3178861) (lf 1482805) (lf 1482805)) (node (lf 59928551661581) (lf 9529868302) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621361843598065704) (lf 13153894450) (lf 1621361843598065704) (lf 1621361843598065704)))) (node (node (node (lf 1663119) (lf 8255365235) (lf 13556596806) (lf 1663119)) (node (lf 12081004709) (lf 3326245) (lf 12081004709) (lf 12081004709)) (node (lf 4094074925) (lf 76969169657868) (lf 4094074925) (lf 4094074925)) (node (lf 134705007206597) (lf 10335617050) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 9346855575561) (lf 113643749955258445950812216) (lf 137455329034356) (lf 9346855575561)) (node (lf 1342130966965354539) (lf 3547567) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 2105521) (lf 78074720927756) (lf 2105521) (lf 2105521)) (node (lf 1126021967331803290) (lf 344102) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 1269787) (lf 1056893) (lf 1269787) (lf 1269787)) (node (lf 7583703081) (lf 3318163) (lf 7583703081) (lf 7583703081)) (node (lf 57729259986953) (lf 107761535320076) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827025) (lf 1126007667169984554) (lf 1827025) (lf 1827025))) (node (node (lf 270367) (lf 3293449) (lf 270367) (lf 270367)) (node (lf 16443154597) (lf 3457393) (lf 16443154597) (lf 16443154597)) (node (lf 114912724033677) (lf 111060204470286) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255266891) (lf 13556596786) (lf 8255266891) (lf 8255266891))))) (node (node (node (node (lf 1188989886728896521) (lf 62129722466349) (lf 16375513138) (lf 1188989886728896521)) (node (lf 1319069) (lf 3293455) (lf 1319069) (lf 1319069)) (node (lf 3825655849) (lf 3211639) (lf 3825655849) (lf 3825655849)) (node (lf 7583965261) (lf 137448483930126) (lf 7583965261) (lf 7583965261))) (node (node (lf 1207006484530167821) (lf 13724936103172250681428) (lf 16778215494) (lf 1207006484530167821)) (node (lf 1384489) (lf 3326247) (lf 1384489) (lf 1384489)) (node (lf 12684992669) (lf 344097) (lf 12684992669) (lf 12684992669)) (node (lf 8120901719) (lf 11006165028) (lf 8120901719) (lf 8120901719))) (node (node (lf 12080873624) (lf 139654890217690) (lf 12080873624) (lf 12080873624)) (node (lf 24741897609229) (lf 3162439) (lf 24741897609229) (lf 24741897609229)) (node (lf 13691846853) (lf 9224065668171392303116) (lf 13691846853) (lf 13691846853)) (node (lf 14832803997) (lf 13556596774) (lf 14832803997) (lf 14832803997))) (node (node (lf 50031738740763) (lf 2105593) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421747) (lf 3260771) (lf 3691421747) (lf 3691421747)) (node (lf 1486246157188956235) (lf 9396207628) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2105553) (lf 852010) (lf 2105553) (lf 2105553)))) (node (node (node (lf 109961364504713) (lf 139654084542638) (lf 111063828348996) (lf 109961364504713)) (node (lf 29140078370853) (lf 3522845) (lf 29140078370853) (lf 29140078370853)) (node (lf 12416524441) (lf 3187075) (lf 12416524441) (lf 12416524441)) (node (lf 14027432081) (lf 10335076378) (lf 14027432081) (lf 14027432081))) (node (node (lf 1171471) (lf 138554908508340) (lf 884840) (lf 1171471)) (node (lf 57727112241161) (lf 3309867) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228309039) (lf 84671522357256) (lf 4228309039) (lf 4228309039)) (node (lf 14564384969) (lf 111061680865316) (lf 14564384969) (lf 14564384969))) (node (node (lf 12215107736) (lf 2072701) (lf 12215107736) (lf 12215107736)) (node (lf 96768634421388) (lf 3293511) (lf 96768634421388) (lf 96768634421388)) (node (lf 179226167279687) (lf 9395585036) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070927) (lf 966694) (lf 14967070927) (lf 14967070927))) (node (node (lf 10537361549) (lf 3318163) (lf 10537361549) (lf 10537361549)) (node (lf 7717969971) (lf 3211625) (lf 7717969971) (lf 7717969971)) (node (lf 59928551710789) (lf 9529769998) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129453998121) (lf 16778215466) (lf 62129453998121) (lf 62129453998121)))) (node (node (node (lf 1269901) (lf 7986913395) (lf 13154304068) (lf 1269901)) (node (lf 1315079681447624741) (lf 3227941) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 67623924883483) (lf 3391869) (lf 67623924883483) (lf 67623924883483)) (node (lf 1531287651155116117) (lf 107762474844186) (lf 1531287651155116117) (lf 1531287651155116117))) (node (node (lf 11745239183) (lf 13798705064518622036022) (lf 966764) (lf 11745239183)) (node (lf 101166882300040) (lf 3350935) (lf 101166882300040) (lf 101166882300040)) (node (lf 1548473) (lf 74774709878792) (lf 1548473) (lf 1548473)) (node (lf 12765696389844770185242) (lf 137449960325156) (lf 12765696389844770185242) (lf 12765696389844770185242))) (node (node (lf 1261056277933719577) (lf 1153060609204125884) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 25841409253391) (lf 3293515) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166964805) (lf 9395650572) (lf 48933166964805) (lf 48933166964805)) (node (lf 106390194915959185433296928) (lf 137447141163050) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 14966579343) (lf 3547567) (lf 14966579343) (lf 14966579343)) (node (lf 33538661834789) (lf 3244397) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912724082885) (lf 78072305303566) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255283307) (lf 107759387836466) (lf 8255283307) (lf 8255283307)))) (node (node (node (lf 1663131) (lf 7986896947) (lf 111057922768966) (lf 1663131)) (node (lf 1324087980348211239) (lf 3162407) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 4094074909) (lf 76974471397388) (lf 4094074909) (lf 4094074909)) (node (lf 14832804037) (lf 10335649818) (lf 14832804037) (lf 14832804037))) (node (node (lf 82209907429036952849072136) (lf 140754200232120) (lf 16778215542) (lf 82209907429036952849072136)) (node (lf 1342130966965370923) (lf 3178821) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 178125984563269) (lf 639588119879991308) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241869909) (lf 7248101414) (lf 6241869909) (lf 6241869909))) (node (node (lf 3959660571) (lf 1056889) (lf 3959660571) (lf 3959660571)) (node (lf 7583703057) (lf 3539297) (lf 7583703057) (lf 7583703057)) (node (lf 114912455598217) (lf 9395814412) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105567) (lf 111055641034794) (lf 2105567) (lf 2105567))) (node (node (lf 270365) (lf 3178765) (lf 270365) (lf 270365)) (node (lf 1098981675520925860) (lf 3178869) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1695823) (lf 9530310670) (lf 1695823) (lf 1695823)) (node (lf 8255266859) (lf 111057922768946) (lf 8255266859) (lf 8255266859))))) (node (node (node (node (lf 1188989886728962057) (lf 13429788193594314407980) (lf 966706) (lf 1188989886728962057)) (node (lf 1319065) (lf 3457297) (lf 1319065) (lf 1319065)) (node (lf 8120639543) (lf 3252619) (lf 8120639543) (lf 8120639543)) (node (lf 7583965257) (lf 1125977980356329486) (lf 7583965257) (lf 7583965257))) (node (node (lf 13758505101) (lf 13724918087124272185396) (lf 13556842570) (lf 13758505101)) (node (lf 26940786663461) (lf 3162411) (lf 26940786663461) (lf 26940786663461)) (node (lf 16980091053) (lf 2105394) (lf 16980091053) (lf 16980091053)) (node (lf 5973385289) (lf 11006197796) (lf 5973385289) (lf 5973385289))) (node (node (lf 14228357272) (lf 139654890217658) (lf 14228357272) (lf 14228357272)) (node (lf 59926403964965) (lf 3211591) (lf 59926403964965) (lf 59926403964965)) (node (lf 14228717765) (lf 90169349013516) (lf 14228717765) (lf 14228717765)) (node (lf 14832738461) (lf 852006) (lf 14832738461) (lf 14832738461))) (node (node (lf 6107389979) (lf 2105585) (lf 6107389979) (lf 6107389979)) (node (lf 3959857203) (lf 3309923) (lf 3959857203) (lf 3959857203)) (node (lf 1486246157188972619) (lf 137448349712396) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 9445732885817342951584) (lf 884778) (lf 9445732885817342951584) (lf 9445732885817342951584)))) (node (node (node (lf 109962438312073) (lf 1974385) (lf 13154189380) (lf 109962438312073)) (node (lf 160531650773029) (lf 3522847) (lf 160531650773029) (lf 160531650773029)) (node (lf 1531963) (lf 3219847) (lf 1531963) (lf 1531963)) (node (lf 16174948553) (lf 10335109146) (lf 16174948553) (lf 16174948553))) (node (node (lf 43433863553039) (lf 1135043461982617780) (lf 16375513192) (lf 43433863553039)) (node (lf 57727112224777) (lf 3326251) (lf 57727112224777) (lf 57727112224777)) (node (lf 96718788214909369626001440) (lf 9127116808) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16711885013) (lf 11006705700) (lf 16711885013) (lf 16711885013))) (node (node (lf 14362591384) (lf 68727732084845) (lf 14362591384) (lf 14362591384)) (node (lf 103365905588364) (lf 3342663) (lf 103365905588364) (lf 103365905588364)) (node (lf 179226167328839) (lf 76972793610252) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967070879) (lf 107756703334442) (lf 14967070879) (lf 14967070879))) (node (node (lf 8117414157133615939724) (lf 3350935) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7718002739) (lf 3309929) (lf 7718002739) (lf 7718002739)) (node (lf 42336231399437) (lf 9529802766) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361844068098120) (lf 7248609322) (lf 1621361844068098120) (lf 1621361844068098120)))) (node (node (node (lf 1663117) (lf 8255348851) (lf 137452107808836) (lf 1663117)) (node (lf 11544101029) (lf 3260709) (lf 11544101029) (lf 11544101029)) (node (lf 137451571470490) (lf 3416479) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564368581) (lf 10335338522) (lf 14564368581) (lf 14564368581))) (node (node (lf 927837191354318991) (lf 2039929) (lf 16778215532) (lf 927837191354318991)) (node (lf 32438747504683) (lf 3440961) (lf 32438747504683) (lf 32438747504683)) (node (lf 1548465) (lf 9127215112) (lf 1548465) (lf 1548465)) (node (lf 138003676356811) (lf 3355787302) (lf 138003676356811) (lf 138003676356811))) (node (node (lf 1253513) (lf 2089087) (lf 1253513) (lf 1253513)) (node (lf 104465417232526) (lf 3539285) (lf 104465417232526) (lf 104465417232526)) (node (lf 57729259987013) (lf 76973062111244) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827037) (lf 13153894442) (lf 1827037) (lf 1827037))) (node (node (lf 14966841503) (lf 3178761) (lf 14966841503) (lf 14966841503)) (node (lf 64324987412517) (lf 3285391) (lf 64324987412517) (lf 64324987412517)) (node (lf 121509793849541) (lf 107761669537806) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742795) (lf 1126007667169984562) (lf 7315742795) (lf 7315742795)))) (node (node (node (lf 111061010333836) (lf 8255332403) (lf 852038) (lf 111061010333836)) (node (lf 161631296618535) (lf 3211559) (lf 161631296618535) (lf 161631296618535)) (node (lf 8389107765) (lf 17248239642) (lf 8389107765) (lf 8389107765)) (node (lf 16443416773) (lf 134150754304026) (lf 16443416773) (lf 16443416773))) (node (node (lf 114908697059465) (lf 2056315) (lf 114908697059465) (lf 114908697059465)) (node (lf 1417261) (lf 3195205) (lf 1417261) (lf 1417261)) (node (lf 178126521434181) (lf 9002650696090946486284) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241869901) (lf 409638) (lf 6241869901) (lf 6241869901))) (node (node (lf 50031738724379) (lf 1056881) (lf 50031738724379) (lf 50031738724379)) (node (lf 11879686313) (lf 3162467) (lf 11879686313) (lf 11879686313)) (node (lf 119310502109321) (lf 111060070252556) (lf 119310502109321) (lf 119310502109321)) (node (lf 1826977) (lf 573482) (lf 1826977) (lf 1826977))) (node (node (lf 270361) (lf 3293453) (lf 270361) (lf 270361)) (node (lf 1499191) (lf 3195253) (lf 1499191) (lf 1499191)) (node (lf 44535523139655) (lf 9530343438) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 1126010965704917042) (lf 7181262891) (lf 7181262891))))) (node (node (node (node (lf 110512261243017) (lf 13429734148749316948012) (lf 16778215474) (lf 110512261243017)) (node (lf 1319057) (lf 3473689) (lf 1319057) (lf 1319057)) (node (lf 8120639513) (lf 3277175) (lf 8120639513) (lf 8120639513)) (node (lf 7583965201) (lf 90170288537626) (lf 7583965201) (lf 7583965201))) (node (node (lf 13758603405) (lf 13724936101522781667380) (lf 13556875338) (lf 13758603405)) (node (lf 22542605918217) (lf 3195179) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228341815) (lf 630578717441228808) (lf 4228341815) (lf 4228341815)) (node (lf 8120901657) (lf 11006263332) (lf 8120901657) (lf 8120901657))) (node (node (lf 14228553880) (lf 138555311210682) (lf 14228553880) (lf 14228553880)) (node (lf 59926403964941) (lf 3227975) (lf 59926403964941) (lf 59926403964941)) (node (lf 14228750533) (lf 9395552268) (lf 14228750533) (lf 14228750533)) (node (lf 6376087583) (lf 884774) (lf 6376087583) (lf 6376087583))) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (node (lf 7717953587) (lf 3342691) (lf 7717953587) (lf 7717953587)) (node (lf 119860593524939) (lf 84671925010446) (lf 119860593524939) (lf 119860593524939)) (node (lf 942187) (lf 16375513130) (lf 942187) (lf 942187)))) (node (node (node (lf 900812294652559497) (lf 13577380161132188794928) (lf 13154222148) (lf 900812294652559497)) (node (lf 160532187643941) (lf 3178789) (lf 160532187643941) (lf 160532187643941)) (node (lf 32439015923739) (lf 3244411) (lf 32439015923739) (lf 32439015923739)) (node (lf 14027399313) (lf 10335174682) (lf 14027399313) (lf 14027399313))) (node (node (lf 1215997190170869775) (lf 66528440148023) (lf 966760) (lf 1215997190170869775)) (node (lf 97318121808009) (lf 3326259) (lf 97318121808009) (lf 97318121808009)) (node (lf 1564861) (lf 9127149576) (lf 1564861) (lf 1564861)) (node (lf 1794139) (lf 11006738468) (lf 1794139) (lf 1794139))) (node (node (lf 14362787992) (lf 114852675792889672658288700) (lf 14362787992) (lf 14362787992)) (node (lf 103365704188044) (lf 3195211) (lf 103365704188044) (lf 103365704188044)) (node (lf 1646665) (lf 882782497342373900) (lf 1646665) (lf 1646665)) (node (lf 14967038111) (lf 111055640870954) (lf 14967038111) (lf 14967038111))) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (node (lf 11289920815357227335731) (lf 3342697) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 59928551710733) (lf 909805195020877838) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621357445551554600) (lf 909834881834975282) (lf 1621357445551554600) (lf 1621357445551554600)))) (node (node (node (lf 1269903) (lf 7852679219) (lf 1126007667170312260) (lf 1269903)) (node (lf 12080971941) (lf 3309861) (lf 12080971941) (lf 12080971941)) (node (lf 137451705688218) (lf 8043618180232095678508) (lf 137451705688218) (lf 137451705688218)) (node (lf 16443449557) (lf 111061009776666) (lf 16443449557) (lf 16443449557))) (node (node (lf 1187857) (lf 66528440393833) (lf 16375529588) (lf 1187857)) (node (lf 1342130966160048171) (lf 3522881) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1515697) (lf 639588116256112652) (lf 1515697) (lf 1515697)) (node (lf 1126020867820175514) (lf 111055640805414) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 1777817) (lf 17114816735) (lf 1777817) (lf 1777817)) (node (lf 7583703087) (lf 3539291) (lf 7583703087) (lf 7583703087)) (node (lf 40136939708425) (lf 1125976880844259340) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827033) (lf 107759387836458) (lf 1827033) (lf 1827033))) (node (node (lf 8191210140627843104910) (lf 3211529) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11363716799950966136882) (lf 3408241) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 112713566560397) (lf 9530032142) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742763) (lf 573490) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 1155085) (lf 66528305913909) (lf 884806) (lf 1155085)) (node (lf 161631833489447) (lf 3227943) (lf 161631833489447) (lf 161631833489447)) (node (lf 16980091067) (lf 1318950) (lf 16980091067) (lf 16980091067)) (node (lf 1761367) (lf 10335731738) (lf 1761367) (lf 1761367))) (node (node (lf 7674638256168252850316) (lf 68727731871803) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 26941055131685) (lf 3293509) (lf 26941055131685) (lf 26941055131685)) (node (lf 178126521466949) (lf 693631311784656908) (lf 178126521466949) (lf 178126521466949)) (node (lf 6241869853) (lf 13153894438) (lf 6241869853) (lf 6241869853))) (node (node (lf 3959676955) (lf 2105599) (lf 3959676955) (lf 3959676955)) (node (lf 11879686289) (lf 3195235) (lf 11879686289) (lf 11879686289)) (node (lf 118761216090248) (lf 9396092940) (lf 118761216090248) (lf 118761216090248)) (node (lf 1810649) (lf 7248330794) (lf 1810649) (lf 1810649))) (node (node (lf 270353) (lf 3211535) (lf 270353) (lf 270353)) (node (lf 31339772796967) (lf 3277173) (lf 31339772796967) (lf 31339772796967)) (node (lf 43435743043599) (lf 134149948997646) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930667) (lf 852018) (lf 68727060930667) (lf 68727060930667))))))
set_option maxRecDepth 524288 in
private def p10499 : Prog := (q (q (ReplayFast.packedGroup 6 0x2860c280e90141036e06d820e831f07cc0c7428983ee0b9a06cc1e701b101260c8804884b30324046418f849a085409640cf847607f42274087801200340c780868197032c09a80ce8393072406a81ab03520512117c16d027507060e080d483cb05540f7814905960bb2097c185058a052c117809e822f02ac0f88259013d035606a81e4822b0454097811684e30a6404740d981b20242108c271051108260b68210825b04b410442af85060a5a14ec19d028902ee08880ba852702a404e428181520234231809c84b30a8c1774233842608ca111c223017109260618452848b0abc04e423982aa0c540a441d380da048402341cb81a6072a02ec16300ba008a08ec0c708d9026e080809e80c7018c04d811d0395026e04d807f057e0f141df816b02620f0204dc11d0472031c220807f088a0b4416580bb03a6026c1a3801106d5074e0e98395021e0fda11cc11d0611083605e831d0129072e18e8095017a0c220d7c44100fe0b44165809a823b0834220807f088a0b4413182bf035e072c122823901a6047412c8473049109a60088374848b1034122829d02fe0dea12cc155049300441ac424580220d7a08ec37b023a0dd211cc07f057e0efc08e83c4841b0834220844505a2098c0d7823908820b4403f82cb01360914008834100820d4a122c367048701041b84239888211141688263035e072e1e080d3039508860bf8160841b110422282d104c606bc0f680d3040f005c102c013067107b6009834683a7004c1ad41cb86ee00441ad41998322112a08fc2490486047c0e9411d82aa11ca04dc17f013503661348292813708e40a440638882098c1688445013606bc1a2809b01b20ea422084450502004c008838706d2034c0bf845108d2018c0184071838e01c206cc3a3013708f4062809b02d6110403f844305a2098c15f845502c60824103813b027e024404681bb023a088406c412d85e2110a04dc12d01360efa096c09b018a110422280b701a202e40868443048e11540a6826104c60b441e2831f0642096409681690286051c0a7815b02ba06440f683c90332079412b8249048a072c125820b041a081212cc3c504b20cb2159c0a7011904b6062812c855f07ac05b42a981a6028214ec16b0421093e15d847281b30364127831305ed0a3e02a800c851b11040698445016d06be063816f025b04b40d7816284bb034c05b412d81720824086812c844b08dc1124259818a02b4046422388b60232100c0c702de08220f6c237044608040f6423982c2053c0b48142836701ac0244079835e04b2038c07900e101ee12e81b280d301ec034407d84b608e2029c07d00a5093e12c824e841f0974107428b85720a2a13ec2b3055d09e616c827c84ef0b6413c427385ea0bfa131c30505e5098618682ea84a70c3413b424786160bea0f4c30b05d101fe17281e8807701fc01d4087810e0a32041c08704e500fe043803e80db020c036423b83fa058a06cc25d01b1074e13082528247098c11d4077810201da014c123005104b61258246816b04b40e982db056d026e04d840107fe0e9c05480c508a5026e080828f075e10ac23b809b016a039416b409b8152026a147c101051e0aa40f482df061a0a7423c810f070e0284069801706d10aa61d6828f818a07a417082dd060a0c2c154828f01720394048447b8152027a23cc10108ef07a416f82e100820c34182829d0552027c23480a906d2005c1c3447588ea10ec10e840488eb086c10c840688e705ac09d4471858a0a42229c2b50119110e16e81e8827b04f40a44315862a04ea14fc29f01410a0e16c8282846708dc119430785ea0c1a188c2f506210c760518456861f10fc23442e7818a02e2171c16b08a50b5e04882b583d20ad4147426583f206c40b2425f88860c3a049c0a90125078e17181e883b7116404f418185ce07a20a6c2df03d104e60cf814c8263055409d40d58262035400b831c8263006c18e40d583c6076c0c0826504be04e409880d504150a3606f803e84e7063c01f41b381ae083a038c071036609cc1464285822602e2137c26f025909c6138828484e709cc16b4303861a0c0a027c055009d11be0ce8146842307a4108816085f309c417c413d827a0c5622682c286270c54189446d887e02e221ec463013d0afe16c82be857707a415d82b586160b7214dc003053609d6185827484df09bc15a430983d210f405b42db84e60b6a137c26f061100a604181c5005201b2227c44f0171115e0f4845701390b1e0188281058d0a7e018829f05030c14140446b860a0c3a178c30b05e1112607c809885970b64165426984d21122234c0d30175119e04e8465811e118e22a829a855b0154022426d84da0ab2230c1fd02ca113c05d42a384da0a8a13fc30d04fd11460bf81f5064b11440f442d1860a0b4218ec31d00820c9214cc26d053105de0bb814688bf031422ec09108b71154152409b813611660f48457853a0c3416f445586160a3a13dc30b04f5114e0fa826b84d6058a108c21105a1114617282d302c9113e15582d385b20b4a135c2d303d209ac172444d86160aea133c2a704ce0a7404e444b82d604fa162c30d0589112615480b8888f07a421e80ba888b0c14154444384d2110617081e8887f07a421ec2a904230c1417041eb854e0616186829c81b3061406c81eb0421) (q (ReplayFast.packedGroup 6 0x1041c540af85621002056c3eb049a0f9a053c0a7086a07ec1f240a783e607dc1f5409f815607ba04ec0410719023e02083a08107094411440818152034c22b407783f60c3a03ac459055101ce0ce804680df05640558261025d019e056808e80a707dc16a405181920aca025c4710119012622c847a808b034c133825c808709ec2268023027e019c024403f818a02da01ec0a701520cc201bc0a9034500d60358042806705fc0a4402f83e608540414029818602da012c1f9056d003e10d8217086d003608580b28017000c14980e708c9000e054814d0886061422a8281013d000602080530726000c0008145028e06240068029001500360a3805700520112005c04500aa057a000c0010082014c1c9832b072a05640ce839d073e045c1c5400180820e540208053072606741ce8217033600d4000814102b602bc0058367001a05ec0bf839702ce07240e681dc801b053c163814900de0b240ee83070101002e039801903ba0e5c1c682d701010006020800300a60e4c02a81430016003c0c58025007e0064019839700020e32001c0350082014c1c98387072a012c028829d028a0e740c8821701ea000c19580550019000e0ac80ad011e0a4414a845504c209cc22181ef044e07fc001400d807a0774006800b06ce01bc0518037011e0abc0174051809601041c38395006a014c1c9814f00a203440ea81d903ae057c0ee806f03a201cc03a8367058e05fc1cb801500ee050404e40d18082014c1c9838700a2034401a839f01c606440ce80af073a056c0dc832b060202b413840e3828e01140c481c501aa057419582ff0715034602080e280a3053c02080530726014402b805502be0cac0c48277028e03d406840e381e203d402380d1833a0e72025c041070e0e5401a819f0096053c0a582cd05460a4c1c540818356067c0ea81d902be0e7c02a820301fa08cc1ce819d028e0114026c02703a5012e0cf8041072a014c1c98143053a05141ce8191042e03d40268081039e0e7c0dc82fd058a0c0c0a5823302b203f41958055009501360b98179072e0d041cd81f5053500d60208035072900a601481c50132009c098403580820e34020817106ce00d400c8396806b0344020817106ce0b0c000c1fd05da01040298393029a110c16282530606091c0a4814b02f6067c01a800100aa056c0ae81dd00e602bc06a8147038a0112000c03500820cac00080730082014c1c98011009a02bc0af81df00ae0272026c04100a60e4c0c4818d028e082c0c8819d04aa0e741cf82370372038c11840358082014c1c98143053a05141ce8191007a0cac0008073015e05e41cd8341023a03941724001806a013401b8051000100f602a81dd001601cc01e80ae85db01040298393029e056414e814506560e7402a821700160e3401e80af00e6012c0ee80fd033e0e7c00c8233072e0b5e18381fd03c505c6020838d01a60e2a098c12100d9014e0208053026200641b3413180820e540b88131057a06141c5838d008209041cf41718082014c00a834102e20e6a029c041072e01041cd804100a60b0e10d839e80a701040298394856301041cd428781fa0bb2140c0e3011d045e0808116834710f4047411d83ee047209bc0c308d9041e0fa83e481f704d409b80fa81b70a04213405383ea05ac12f4003815a05640478291058a094c130814b000a000c0f781f10346041c02980db05f20a1a14dc0c905ad02760e98044805b02740168002850307dc1f0407782ce006c0e680768473031c0db821f847e02e2101c1cf009507ae0578144821f07ac1ab810f068507ae0898111067d07961a280c506950786061809083bb01540264109826604240e141a9874204441c74081810206a2057c081015d072604081c881ab020406a41ad842a06b20d0c16d0475065e053808e823303140964085823211a201cc09d00720a6a040c1e103ba020404281a1009906560b780c7031d02de0fe80b6822f08dc08b418384ba04660f582a8820b034c14040f781a6027206fc057032e0112057c19503360352007c0af001e037c04a407b8152055411c81e50406052409e818305860b3422a81e90546023c0f8809f013a0464082821f01c603dc15882f900f5080e11c820303c9021e02a80868387010c02381c300d90bfe053846685f70d9c1bc81b107050bde1c383b303620eaa0e0c0410769058e0b68162835305140a181a903810bd607c8096850b07ec14242f380360e22177c1fd03ee106a092c0dd024a0332120c101055106b60f98240824706b409142ed8146027a175c2eb07c207e41f542eb83f607f4214426f84360f2a03ec26f00f9033e08980ce841f03d4107424581f2112404b80bd01460912174c21b07610b9e1f4821907d5084e202821308050b960dc839e85ab031405b428b85160b52170c1f7079d0b6e06382dc84bf0b6c221408384be0902004c0090106003216fc17102610b1e163814885bb07dc05c42db889a04c216cc217043a10e2160c21707790aee1ff821d08610ae60ab814884ef02b4047800504ee0a5a120c24d0481093e0fa8157049d0ade0d8826a85130b0409f416583fa0592107c111041d089608880b8841f031422e8288840307f40e5406383ea018a0dcc213044906de0fa820082c307f40b0412f825e07c20c3c1b903aa06da06dc18701b5) (ReplayFast.packedGroup 6 0x23c017403f805e013423a80af033a05dc00c80df04da0a6403681f7018a027c01f80490126035c0708336815f006406f826d053201b40fb80c5002a027c01f8093067a03d419b409f815e028419d404d809a0f9402682eb05ce01fc169844308aa00bc1f583dd07c60f840548259069600441b68013020a0e32026c02f05d6023c06280cb033a0a74237814f02d2032415d80a9013e013410e83f906e2005c09780c7019d01360268382819303142218181023211540f4826d0496032421881290849032e06280eb088601b422a80cb007e012404980d701c201641b840cb88620ffc107842c819302a404981f101e208d411640af870a04441b9408f8856100406c843480a30cc41f680510699011e1f2804700320034075837d014e072a023c047002e02ba023c3e505d6109c098837c805f0ebc016c02d008e00340178019001a03ac1c1836d06e20444020811d040a0d9a039c11105b50036003800c80df0fe4037831101c500be17580eb011e00bc00b801100e5023e1c18407002e023a039c44108d601bc039838d06960f840b7802480e71104222811100820b6c1a0406f87a2100c1fc838f0226031c0d6402f81d60db41b8838306fe044408e802f040e0bea023c12d00320ecc09683a5002e004402382f7030e032c0648113022a0c5a016c02b025a04dc016806f00e607cc1f5407385ce05340c283d107d2026c0518095002a021a037c13705ce0bac09c83e0805b00ac096813705ce029c0a682c504a606141f183dd005a01bc197402d805a0cca006c44905ea01cc06e800c810b04ec0a181470336021209dc17502e602140f54139835e0f7209bc475026b034c0fb820d051904c6069824501d60802022c0bd0146011206cc1fb01b101ce07c8072825b04b41b4407581a601d2096c12d074601f402783aa825b0e9c1d183b300ee0e92090c17f0649045e0ac81168217042c0fd81f7082d042e1eb81f307b1036e0c882ac80cb019406d40fd81fa0b841fd4109880207dc1e8410781860d42082c17f04c902de0fd821d016d03f60fa840081f701041ca40ed8036000206bc0c50262037a058c0b101ae0f3a075c2d9080e085420140e987fe097c1f8404d802e0132016c159015600b40a440e7802e0ce206cc21d0005028606180b880cb07f4083406180820ef2004c06100ca028400440d783fa07ec1fe40bb83fa07e41ec40b7822204da058c1fd03f20f4a050c10b021101d60fd80ba800f001c17a400b8112002a038c1f90471013e00583a70752002c1d2800b047a0ec40808041008e005c05883688017002c027805d8082005c023400180820002027c00b07a2013c02cc01106a5013e03e83f907fe02a40058017008e0174200403f8152092201bc14d0142111a007c00f0425002e05b807d0016013c1b6400b816e01f402c823d007e002c03880fa801700fc00580b7006e04041f4403780fa0f841f1847b006e0a8407a82cb006604b41f3403f816e016402383dd00fa00fc217807500260d8a01fc21b083207f4040841c801700fc03e80b70016013e1bc804f00a7086c1c0404f83fa000c1bd404b818603b407380d8807f0db4005c0b700fa016411e804b01f601c4005804b00fa02dc07d8409016e016411e807100b2011c069841f00a600fc15580f1057e06640d9404b87aa002c02c804700960f740bf80d701e206cc0c8813d02ae013a06bc0d7009f013c19740d781fa0ae2027c06b055a0644027816b07c9012e03e83e0801702dc03e8059009603a406b81fd01a60d7c054800a81af034c03a802905560a9413c82bf05a6115406b840c81d30d7403a842480e305fc03881fd01a603ac074844681f70414213404b80fa0f841ea83dd00960f8a079c21b07d1013e09f8289027a0af4151814f058a04e41478287009d035e061816d03420244011813f027606ec07a80f300d206941458192816f0dc41ff83d1016e1002058c17f00e100fe22f803e80f701f41fc404b815205fc0aa807b009600ca032c0b10011018609a80fb0385017e069806504fe00c402f806108c101960fe82a7059e0194234409d83ea048202cc24300b202740208401016e0ffa04ec09d07a10196032816480fb01f406b801b070d01f600c801500f90416062814080fb006c03e810506820d9c03a8398828307dc0c180eb0519041603e838c81bf07dc0c040d780820e9c03ec015003201f2036c0c500d9014e0698052816f02a404fc1f7016d01f602083ff06a60dc41e8807581860412033c0010721015e10d810100e9013614e819d004e051c0c4815f03be015c02680de800b02a40ac8067000a027c0f881a701ae01f2098c26d05b900060008398825f0e8410e838e825b053c14e412983f201fc169823b018a087c096412182d60882077c2e3025a08fc236408b811603ba023c39900020e3a003c0f9053a001c039402780aa06740a382ad008e04840134051856a014207ec471032d038e0fa81e2810b0574042406d83ee0a32013c1c5004e01b206ac11108d901de088807680fb096c07a80f300f901de10e807681a3031406183548117022c0ed40c783620e3a02ec16f018e07d40468297044609e4169805c819303241b080c3075d032606381e4816f0314022408582b60352038c1fd01a60aa4042829f054204a4169816502c206f403840b3877a))) (q (ReplayFast.packedGroup 6 0x60008005800a001c00a8013001e00bc00683c9077a0b04015804106d6005c1c5400f8036003c0024015800a001c1df8005003a001c00a826f0779005600383c3000e008400a82d1057e007c1a38019045d007e009800700220dac04e83c6803b001c00e800700c1003e00380b2800b0e8c00180270009000e00183a5000e0ee2001c00100160f44173800307c500061dc83bd0002003c025834680030ef40168001003e07b2016c347078e00a406f4013878200b41d483dd000a002c009835b016e108a009c3f7002603ea019c00507a100a614c826d03c20394014400984320022018c077000900960128004805f001c1e1402d800e0f02007c0130165001600780048057003c0d74029801e0282012c00f00ad000e00780028047003c0c04021801e110200ec01b071500661df83c102aa0f1200ac07f001f0194007800700f9003e007801503820bca00ac3b703ea0eea004c1fb00120604080811104da09f40458224801f07dc1e3400983f600161fb8005001e008c0048019002a1104222835306e2030c12e40198032002601283f900120dc4040801d00cd00260098009051a0084083400986de002419b4025802200ac00b80d108861154046802501520e42012c441088a002c2368285021e00241fe4023801e002c23a4021829a0614220844500fe0b4c14182cb01a60a340bf81210066088423482a901ee00a406080bf006206f40e3815302a2049c081831b063202d200ec17f00bd003e00383a68013110c22a8441088a01fc169827901860924104816d0042008c0b180a105660244052817d0076016c0df811b042201a2002c00507e1001e0048475000e00741e88043001d00760038019003a001c01e8009014e034c01b401d800e010400d838c800f001c004801d08920bac05e8005004a0fe41f88407080205ac0774025800e002400e8449005a0bac05e8041030209b405c80130351001e1f0800507aa007401683e502d600241f580f9004a0e3401a8055000e0f72016c00905d600b4002802f06a60fc40b680e907ed00be00e800905d6112405e803901aa00ba01cc00905d600b400e8449017a03e4002834b00720f52017c00905d600b400e8449017a03e4002841500720d92016c01d089202f400483e105d60fe406a8428803b0074022802f0802004c037401d803a00b401780410402004c0088366805b007402281fb005e00440164045805e002401fc4070082004c1d0401d803a0f9c1f0803f005e00241f280ad02d60f941f0800905d60014221818f004a091c05e838d013201ac07883dd044e036c003403f80120faa00ec03f003a00bc0028009017600140e58268807f0014205403982da00e2017c03f005e00240588181088609b417883d107f2101c1a9816d04d601c4200403f807e0d6c01f83dd008a010400b8394808b00241758045087e01cc03a837c808b072c1c1403f807e00bc00482eb03960104022804701ce0d02023c041039605b412f837b002e0e62022c00905d61104222842906ba01cc213403f805e0024175834b07c205b412f83e2805f00142088009000a00bc1e683f3069e0fd40ca83ee805f00141ac800507aa103c00280090216060413680730829003e00c8370801300240f3803f001e03e402283d1005e00441b84045801e00fc07c800903ce03cc017801100a500fe007844905ea03e406e80cd024a04cc04181230455003e0078009807e0064004837107a2010e08481ca807f00241fc83d101fa0fdc002800907e20ffc0aa820100fe0dc415f822f00b100e60218442805f025c0228098805b0f840e58378801300241ee8421083e01041ca801b00c61062004c00901da0192004c05d007205340c28009005a00bc120803d8082006c1b3402d888611341f283e305be00541a54009800a1104168802d00120f8201cc00507aa03b400284130816018c2074007800e0f82017c381026a10ca016c06503960df41bc80630701007600283d480130f541b6809d07c9001e1ea83e5049e0cba002c0050016001c1d4801d005a0024002804f00f500b600480050016009e02e812c8013002400880090032009a004c00700120f740fb841e804f001c01683dd000e001420c835b004e107a016c2ef07be07d41ed400987ba072c1bb4007800a002c003800905d20e9a004c01d000f001c00880050012001c1a9840107a20424013801907f1009e0c0826d05b60434220826302de09ac03c81b680130174003c005001604b4006800f000e004c002800b025a00340048371000e006c002800b025a0034004802704020f42013c005001604b407e81cb079d0026002800b025a00241b6837b005a0de40fe8027070204040ed80a3010e0252016c01b000d0026003801b005a001c00d8008805b0014005812d00ca072a004c0650011001e002800b025a001c00ec00d001d001e002800b025a001c0008371003a072c1e8401d802a03f2003c005003a002c096800700020f441b883ff01a60cd41a980ab02b200e2003c085036a07540038257023d009e1948381022e0dfa004c1af07c100160028089005a011a002c03f07ca00fc173802f009a0f7402480a706460014004801b004d002600c801b00aa0022002c1810546110c0f4845504ea00f4028845703b609640958349064e026c07f800480930054026403f807e) (q (ReplayFast.packedGroup 1 0xd8a005c00b001a0d92009c00b000600040098031004a10ea009c00b000a0004001838300120e02007c00b08e9003601f800b8002002c00240078066) (ReplayFast.packedGroup 0 0x78007000a00040018013004600a400580090022))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10499 : (runProg 5 (evenMask 217) (s10499,get4 s10499 0) p10499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h85 h89 h105 h115 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s10499 := ⟨⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z2748,(R (R (R (R Z7713 u41 41) u89 89) u105 105) u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R u112 (R u96 Z813 96) 112),Z3385,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1375,Z3849,Z1375,Z1375⟩,⟨(R Z2025 u99 99),(R (R (R Z7156 u41 41) u105 105) u123 123),(R Z2025 u99 99),(R Z2025 u99 99)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z2965,(R (R (R (R Z7780 u41 41) u99 99) u105 105) u123 123),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z3505,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1557 96),(R (R (R Z6424 u41 41) u83 83) u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R (R Z2236 u99 99) u105 105) u123 123),(R (R Z7473 u41 41) u105 105),(R (R (R Z2236 u99 99) u105 105) u123 123),(R (R (R Z2236 u99 99) u105 105) u123 123)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3130,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1100,Z3641,Z1100,Z1100⟩,⟨Z1749,(R (R Z6939 u41 41) u105 105),Z1749,Z1749⟩,⟨(R u112 Z2385 112),(R (R (R (R Z7598 u41 41) u83 83) u99 99) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u9 Z631 9),(R u112 (R u96 Z3306 96) 112),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1255,Z3769,Z1255,Z1255⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7017 u41 41) u105 105) u118 118),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2483 112),(R (R (R Z7660 u41 41) u85 85) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z2759 u50 50),(R (R (R Z7734 u41 41) u99 99) u105 105),(R (R Z188 u66 66) u67 67)⟩,⟨Z883,Z3455,Z883,Z883⟩,⟨(R u96 Z1450 96),Z3860,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2067 112),(R (R Z7411 u83 83) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩,⟨⟨Z293,(R (R Z2994 u114 114) u121 121),(R (R Z7802 u41 41) u105 105),Z293⟩,⟨Z993,Z3521,Z993,Z993⟩,⟨(R u32 Z1575 32),(R (R Z6741 u41 41) u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z7532 u41 41) u99 99) u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z3157 u117 117) u121 121),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1114,Z3647,Z1114,Z1114⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6971 u85 85) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),(R (R (R Z7615 u41 41) u83 83) u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z694 u10 10),Z3322,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u9 Z1266 9),Z3793,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z1924,(R (R Z7088 u41 41) u105 105),Z1924,Z1924⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R (R Z7671 u41 41) u85 85) u105 105) u123 123),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z2865 u55 55),(R (R Z7751 u41 41) u105 105),(R u69 (R u65 Z221 65) 69)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3489,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1484,Z3870,Z1484,Z1484⟩,⟨Z2136,(R (R Z7438 u89 89) u116 116),Z2136,Z2136⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z3021 u51 51),(R (R (R Z7822 u41 41) u105 105) u116 116),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1037 u83 83) u116 116),Z3568,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u96 Z1647 96),(R (R Z6823 u85 85) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2315,(R (R (R Z7550 u41 41) u105 105) u123 123),Z2315,Z2315⟩⟩,⟨⟨Z565,Z3191,Z565,Z565⟩,⟨Z1148,Z3665,Z1148,Z1148⟩,⟨Z1819,(R Z6984 u89 89),Z1819,Z1819⟩,⟨(R u112 Z2436 112),(R (R (R (R Z7636 u41 41) u85 85) u89 89) u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z747 u11 11),Z3335,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1307,Z3810,Z1307,Z1307⟩,⟨Z1943,(R (R (R Z7121 u41 41) u89 89) u105 105),Z1943,Z1943⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7690 u41 41) u89 89) u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u49 Z2904 49),(R (R (R Z7769 u41 41) u99 99) u105 105),(R u69 (R u65 Z233 65) 69)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z3496,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1530 32),(R Z6057 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2179,(R (R (R Z7468 u41 41) u105 105) u116 116),Z2179,Z2179⟩⟩,⟨⟨Z354,Z3075,(R (R Z7831 u41 41) u105 105),Z354⟩,⟨(R (R Z1067 u5 5) u17 17),Z3620,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u96 Z1656 96),(R (R Z6894 u41 41) u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2347 u105 105),(R (R (R (R Z7571 u41 41) u83 83) u85 85) u105 105),(R Z2347 u105 105),(R Z2347 u105 105)⟩⟩,⟨⟨Z618,(R u48 (R u32 Z3280 32) 48),Z618,Z618⟩,⟨(R u32 Z1219 32),Z3756,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1828,(R (R Z6994 u41 41) u105 105),Z1828,Z1828⟩,⟨(R u112 Z2474 112),(R Z7651 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3357,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u74 Z1353 74),Z3829,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z1963,(R (R Z7145 u41 41) u105 105),Z1963,Z1963⟩,⟨(R u49 Z2698 49),(R (R (R Z7705 u41 41) u89 89) u105 105),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z2750,(R (R (R Z7715 u41 41) u89 89) u105 105),(R (R Z164 u2 2) u3 3)⟩,⟨(R u112 (R u96 Z819 96) 112),Z3388,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1418 32),Z3852,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2044 48),(R (R Z7157 u41 41) u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R Z2967 u50 50),(R (R (R Z7781 u41 41) u99 99) u105 105),(R (R Z272 u2 2) u5 5)⟩,⟨Z989,Z3506,Z989,Z989⟩,⟨(R u96 Z1559 96),(R (R (R Z6465 u41 41) u85 85) u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z7494 u41 41) u83 83) u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z3152 u117 117) u121 121),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1101,Z3642,Z1101,Z1101⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6945,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2387 112),(R (R (R Z7605 u41 41) u83 83) u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z634,(R u112 (R u96 Z3309 96) 112),Z634,Z634⟩,⟨(R u9 Z1257 9),Z3771,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z7020 u41 41) u105 105) u123 123),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2484 112),(R (R (R (R Z7667 u41 41) u85 85) u105 105) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u119 (R Z2837 u117 117) 119),(R (R Z7741 u41 41) u105 105),(R (R Z189 u66 66) u67 67)⟩,⟨Z894,Z3458,Z894,Z894⟩,⟨(R u96 Z1456 96),Z3866,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2071 112),(R (R (R Z7416 u41 41) u83 83) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩⟩,⟨⟨Z300,(R (R Z2997 u114 114) u121 121),(R (R (R (R Z7818 u41 41) u105 105) u116 116) u118 118),Z300⟩,⟨Z999,Z3524,Z999,Z999⟩,⟨(R u32 Z1577 32),(R (R Z6786 u41 41) u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2273 112),(R (R Z7539 u41 41) u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3158,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R Z1144 u85 85) u118 118),Z3649,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z6975 u41 41) u85 85) u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),(R (R (R (R Z7616 u41 41) u83 83) u105 105) u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u74 Z702 74),Z3326,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u9 Z1270 9),Z3794,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z1930,(R (R (R Z7100 u41 41) u83 83) u105 105),Z1930,Z1930⟩,⟨Z2647,(R (R (R Z7672 u41 41) u85 85) u105 105),Z2647,Z2647⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u49 Z2895 49),(R (R (R Z7752 u41 41) u105 105) u123 123),(R u69 (R u65 Z225 65) 69)⟩,⟨(R (R Z909 u2 2) u50 50),Z3491,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1486,Z3874,Z1486,Z1486⟩,⟨(R (R Z2159 u10 10) u41 41),(R (R Z7446 u41 41) u105 105),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩⟩,⟨⟨(R u69 Z329 69),(R Z3023 u51 51),(R (R (R (R Z7825 u41 41) u105 105) u118 118) u123 123),(R u69 Z329 69)⟩,⟨(R (R Z1040 u83 83) u116 116),Z3613,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u96 Z1648 96),(R (R Z6827 u85 85) u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2318 u41 41),(R (R Z7551 u41 41) u105 105),(R Z2318 u41 41),(R Z2318 u41 41)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R Z3210 u118 118),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1160,Z3668,Z1160,Z1160⟩,⟨Z1820,(R (R (R Z6985 u41 41) u89 89) u105 105),Z1820,Z1820⟩,⟨(R u48 Z2471 48),(R (R Z7642 u85 85) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u75 Z768 75),Z3339,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1312,Z3813,Z1312,Z1312⟩,⟨Z1951,(R (R Z7122 u89 89) u116 116),Z1951,Z1951⟩,⟨(R u49 Z2686 49),(R (R Z7692 u89 89) u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u49 Z2908 49),(R (R Z7771 u99 99) u118 118),(R u69 (R u65 Z238 65) 69)⟩,⟨(R (R Z958 u17 17) u51 51),Z3498,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u32 Z1531 32),(R Z6059 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u74 Z2180 74),(R (R (R Z7469 u41 41) u105 105) u118 118),(R u74 Z2180 74),(R u74 Z2180 74)⟩⟩,⟨⟨Z378,(R (R Z3103 u116 116) u123 123),(R (R (R Z7832 u41 41) u105 105) u123 123),Z378⟩,⟨(R (R Z1068 u5 5) u17 17),Z3632,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6895 u116 116),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2349 48),(R (R (R Z7573 u83 83) u85 85) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u9 Z624 9),(R u48 (R u32 Z3283 32) 48),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1221 32),Z3764,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1857,(R (R (R Z7002 u41 41) u99 99) u105 105),Z1857,Z1857⟩,⟨(R u112 Z2475 112),(R (R Z7652 u85 85) u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3372,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1355 u89 89),Z3842,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z1977,(R (R (R Z7152 u41 41) u105 105) u116 116),Z1977,Z1977⟩,⟨(R u49 Z2699 49),(R (R Z7707 u89 89) u118 118),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z2756 u50 50),(R (R (R (R Z7716 u41 41) u89 89) u105 105) u123 123),(R (R Z165 u2 2) u3 3)⟩,⟨(R u112 (R u96 Z822 96) 112),Z3395,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1420 32),Z3854,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2047 48),(R Z7162 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩⟩,⟨⟨(R u69 Z277 69),(R Z2970 u50 50),(R (R (R Z7797 u41 41) u105 105) u116 116),(R u69 Z277 69)⟩,⟨Z990,Z3517,Z990,Z990⟩,⟨(R u96 Z1560 96),(R (R (R Z6508 u41 41) u89 89) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z7505 u41 41) u85 85) u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R Z3153 u117 117) u121 121),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1102,Z3644,Z1102,Z1102⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z6952 u41 41) u105 105),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2389 112),(R (R (R (R Z7612 u41 41) u83 83) u105 105) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R u9 Z637 9),(R u112 (R u96 Z3310 96) 112),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u9 Z1260 9),Z3773,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7021 u41 41) u105 105),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u112 Z2487 112),(R (R (R (R Z7668 u41 41) u85 85) u105 105) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z2840,(R (R (R Z7748 u41 41) u105 105) u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3467,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1466,Z3868,Z1466,Z1466⟩,⟨(R u112 Z2073 112),(R (R (R Z7427 u41 41) u85 85) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩⟩,⟨⟨Z310,(R Z2998 u114 114),(R (R (R Z7820 u41 41) u105 105) u116 116),Z310⟩,⟨Z1005,Z3525,Z1005,Z1005⟩,⟨(R u32 Z1642 32),(R (R (R Z6811 u41 41) u83 83) u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z7546 u41 41) u105 105) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3163,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R Z1145 u85 85) u118 118),Z3651,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6976 u85 85) u116 116),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),(R (R Z7633 u85 85) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z721,Z3328,Z721,Z721⟩,⟨(R u9 Z1273 9),Z3799,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z1931,(R (R (R Z7111 u41 41) u85 85) u105 105),Z1931,Z1931⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7673 u85 85) u116 116) u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u49 Z2898 49),(R (R Z7753 u41 41) u105 105),(R u69 (R u65 Z227 65) 69)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z3493,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1517 u85 85) u89 89),Z3875,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u74 Z2177 74),(R (R (R Z7454 u41 41) u99 99) u105 105),(R u74 Z2177 74),(R u74 Z2177 74)⟩⟩,⟨⟨(R Z351 u67 67),Z3052,(R (R (R Z7826 u41 41) u105 105) u118 118),(R Z351 u67 67)⟩,⟨Z1044,Z3616,Z1044,Z1044⟩,⟨(R u96 Z1649 96),(R (R (R Z6832 u41 41) u89 89) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2335,(R (R (R Z7567 u83 83) u85 85) u89 89),Z2335,Z2335⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3211,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R (R Z1195 u83 83) u85 85),Z3715,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1821,(R (R Z6987 u89 89) u118 118),Z1821,Z1821⟩,⟨(R u112 Z2472 112),(R (R (R Z7645 u41 41) u85 85) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u75 Z769 75),Z3351,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1316,Z3823,Z1316,Z1316⟩,⟨Z1955,(R (R Z7130 u41 41) u105 105),Z1955,Z1955⟩,⟨(R u49 Z2687 49),(R Z7696 u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),(R u49 Z2911 49),(R (R (R (R Z7776 u41 41) u99 99) u105 105) u116 116),(R (R u69 Z244 69) u85 85)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z3500,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1532 32),(R (R Z6324 u41 41) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u74 Z2182 74),(R (R Z7471 u41 41) u105 105),(R u74 Z2182 74),(R u74 Z2182 74)⟩⟩,⟨⟨Z386,Z3105,Z386,Z386⟩,⟨Z1095,Z3633,Z1095,Z1095⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6898,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2350 48),(R (R (R (R Z7581 u41 41) u83 83) u89 89) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z628,(R u48 (R u32 Z3284 32) 48),Z628,Z628⟩,⟨(R u96 Z1238 96),Z3765,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1859,(R (R Z7009 u41 41) u105 105),Z1859,Z1859⟩,⟨(R u112 Z2476 112),(R (R (R (R Z7653 u41 41) u85 85) u99 99) u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3378,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1360,Z3843,Z1360,Z1360⟩,⟨Z1978,(R (R (R Z7153 u41 41) u105 105) u118 118),Z1978,Z1978⟩,⟨(R u49 Z2700 49),(R Z7711 u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z2757 u50 50),(R (R (R Z7717 u41 41) u89 89) u105 105),Z187⟩,⟨(R u112 (R u96 Z823 96) 112),Z3436,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1432 32),Z3855,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2050 48),(R (R Z7404 u41 41) u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩,⟨⟨(R u69 Z282 69),(R Z2971 u50 50),(R (R (R Z7798 u41 41) u105 105) u118 118),(R u69 Z282 69)⟩,⟨Z992,Z3519,Z992,Z992⟩,⟨(R u32 Z1573 32),(R Z6719 u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z7515 u41 41) u89 89) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R Z3156 u117 117) u121 121),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1105,Z3645,Z1105,Z1105⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z6964 u41 41) u83 83) u105 105),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2405 48),(R (R (R (R Z7613 u41 41) u83 83) u105 105) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z671,Z3320,Z671,Z671⟩,⟨(R u9 Z1264 9),Z3774,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7075 u41 41) u105 105),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u49 Z2499 49),(R (R (R Z7670 u41 41) u85 85) u105 105),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z2864 u55 55),(R (R (R Z7749 u41 41) u105 105) u118 118),(R Z193 u66 66)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3488,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1483,Z3869,Z1483,Z1483⟩,⟨(R u112 Z2074 112),(R (R (R Z7437 u41 41) u89 89) u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3009,(R (R (R (R Z7821 u41 41) u105 105) u116 116) u123 123),(R (R Z321 u3 3) u5 5)⟩,⟨Z1027,Z3561,Z1027,Z1027⟩,⟨(R u96 Z1643 96),(R (R (R Z6822 u41 41) u85 85) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2295,(R (R (R Z7547 u41 41) u105 105) u118 118),Z2295,Z2295⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3181,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R Z1146 u85 85) u118 118),Z3663,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1818,(R Z6982 u89 89),Z1818,Z1818⟩,⟨(R u112 Z2434 112),(R (R Z7635 u85 85) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z724,Z3333,Z724,Z724⟩,⟨(R Z1276 u17 17),Z3800,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z1934,(R Z7120 u89 89),Z1934,Z1934⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7689 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u49 Z2902 49),(R Z7762 u118 118),(R u69 (R u65 Z231 65) 69)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z3495,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5459,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u74 Z2178 74),(R (R Z7461 u41 41) u105 105),(R u74 Z2178 74),(R u74 Z2178 74)⟩⟩,⟨⟨Z353,Z3054,(R (R (R Z7830 u41 41) u105 105) u123 123),Z353⟩,⟨(R (R Z1065 u5 5) u17 17),Z3619,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u96 Z1652 96),(R Z6890 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2346 u105 105),(R (R Z7570 u83 83) u85 85),(R Z2346 u105 105),(R Z2346 u105 105)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),(R u119 Z3251 119),(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1210 32),Z3741,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1822,(R Z6991 u89 89),Z1822,Z1822⟩,⟨(R u112 Z2473 112),(R (R Z7647 u85 85) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z774,Z3352,Z774,Z774⟩,⟨(R Z1330 u10 10),Z3827,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z1957,(R (R (R Z7138 u41 41) u99 99) u105 105),Z1957,Z1957⟩,⟨(R u49 Z2688 49),(R (R (R (R Z7698 u41 41) u89 89) u99 99) u105 105),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨Z247,Z2962,(R (R (R (R Z7777 u41 41) u99 99) u105 105) u118 118),Z247⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3501,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1549 96),(R (R (R Z6422 u41 41) u83 83) u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2189,(R (R (R Z7472 u41 41) u105 105) u123 123),Z2189,Z2189⟩⟩,⟨⟨Z403,Z3115,Z403,Z403⟩,⟨Z1096,Z3639,Z1096,Z1096⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6935 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2352 48),(R (R (R Z7590 u41 41) u83 83) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R u9 Z630 9),(R u112 (R u96 Z3300 96) 112),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1241 96),Z3767,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R (R Z7016 u41 41) u105 105) u116 116),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u112 Z2477 112),(R (R (R Z7655 u85 85) u99 99) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3384,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1362,Z3847,Z1362,Z1362⟩,⟨Z1990,(R (R Z7155 u41 41) u105 105),Z1990,Z1990⟩,⟨Z2736,(R (R (R (R Z7712 u41 41) u89 89) u105 105) u116 116),Z2736,Z2736⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10499 ok10499)
