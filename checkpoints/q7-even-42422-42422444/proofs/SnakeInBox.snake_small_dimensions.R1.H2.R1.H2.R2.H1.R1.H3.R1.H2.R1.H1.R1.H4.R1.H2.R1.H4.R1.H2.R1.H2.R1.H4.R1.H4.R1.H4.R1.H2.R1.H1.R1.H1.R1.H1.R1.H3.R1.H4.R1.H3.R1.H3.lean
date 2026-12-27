import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s23580 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 7895990173451506008088) (lf 1138823) (lf 1138823)) (node (lf 95669055742090) (lf 9372026965513663807564) (lf 95669055742090) (lf 95669055742090)) (node (lf 8191291231262545068174) (lf 891790796242714638) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727732019293)) (node (node (lf 112161729937546) (lf 6862945485923151052828) (lf 112161729937546) (lf 112161729937546)) (node (lf 33538661720085) (lf 1157516373229092878) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973286937) (lf 93466273333268) (lf 5973286937) (lf 5973286937)) (lf 3522847)) (node (node (lf 84628054252200188107194376) (lf 8043699237328807100446) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 141297579933722) (lf 12685107357) (lf 12685107357)) (node (lf 14967038159) (lf 909811792090791962) (lf 14967038159) (lf 14967038159)) (lf 3490145)) (node (node (lf 8191210140627843104910) (lf 7600959373956556062766) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113812943986823) (lf 141300801159242) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091565) (lf 909818392381833254) (lf 139104396091565) (lf 139104396091565)) (lf 6346436645261274316816))) (node (node (node (lf 13355835527) (lf 8043600154838469885976) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884139) (lf 9372026971011221946454) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027399313) (lf 693636807732150292) (lf 14027399313) (lf 14027399313)) (lf 140754602934462)) (node (node (lf 7600842271574581174410) (lf 8043618171436002656284) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639127) (lf 93469293232148) (lf 12416639127) (lf 12416639127)) (node (lf 67626341195803) (lf 111056177938452) (lf 67626341195803) (lf 67626341195803)) (lf 3391789)) (node (node (lf 87421711769747) (lf 7379508369780556333096) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228243487) (lf 765703206922960934) (lf 4228243487) (lf 4228243487)) (node (lf 1827033) (lf 765702102109732900) (lf 1827033) (lf 1827033)) (lf 3375473)) (node (node (lf 11544101029) (lf 8043744286519220420662) (lf 11544101029) (lf 11544101029)) (node (lf 128106595147913) (lf 17247944820) (lf 128106595147913) (lf 128106595147913)) (node (lf 17047339182) (lf 1062942977796227114) (lf 17047339182) (lf 17047339182)) (lf 5829873772398985314328))) (node (node (node (lf 92919001325703) (lf 9298059816646293913624) (lf 92919001325703) (lf 92919001325703)) (node (lf 96218744414351) (lf 17247535137) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762089264516544363790356) (lf 891797393312530452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3449251)) (node (node (lf 1946361877) (lf 9372080982320913285148) (lf 1946361877) (lf 1946361877)) (node (lf 16711622839) (lf 17247977492) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 8188248084) (lf 6241869909) (lf 6241869909)) (lf 3293509)) (node (node (lf 8043618172539944263818) (lf 8043681228427855724584) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 516145) (lf 141298653347882) (lf 516145) (lf 516145)) (node (lf 66528037642281) (lf 891802893958037540) (lf 66528037642281) (lf 66528037642281)) (lf 3449251)) (node (node (lf 100067236438150) (lf 8043735281518988918842) (lf 100067236438150) (lf 100067236438150)) (node (lf 120410416439435) (lf 693629113969360904) (lf 120410416439435) (lf 120410416439435)) (node (lf 1675405039931916340) (lf 129749620506692) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 7822131139562495524888))) (node (node (node (lf 10403045515) (lf 9372062965723380514840) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 88519813513224) (lf 11879702673) (lf 11879702673)) (node (lf 65427317907527) (lf 90167872618516) (lf 65427317907527) (lf 65427317907527)) (lf 3277079)) (node (node (lf 100615985488019) (lf 7896026205547059920926) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325083) (lf 747686059164614682) (lf 12819325083) (lf 12819325083)) (node (lf 14832738461) (lf 909809593067536406) (lf 14832738461) (lf 14832738461)) (lf 3408207)) (node (node (lf 34636696870927) (lf 9372062974519473537064) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105529) (lf 17247944772) (lf 2105529) (lf 2105529)) (node (lf 7315742763) (lf 1062939679798427684) (lf 7315742763) (lf 7315742763)) (lf 3539325)) (node (node (lf 128104447385737) (lf 9150503904843137646664) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 765686711631298568) (lf 1695823) (lf 1695823)) (lf 1153058409375531192) (lf 7895963151853741735960)))) (node (node (node (node (lf 172041) (lf 9371729699350954491928) (lf 172041) (lf 172041)) (node (lf 59926672416811) (lf 9150666037728258162766) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965261) (lf 78073513017358) (lf 7583965261) (lf 7583965261)) (lf 114852675792889672658288700)) (node (node (lf 25840603766799) (lf 8043555121041219354652) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 1157552657113350158) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885015) (lf 111055641018388) (lf 16711885015) (lf 16711885015)) (lf 3227943)) (node (node (lf 972878685320454294) (lf 8043735266125826129950) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091061) (lf 90170758561828) (lf 16980091061) (lf 16980091061)) (node (lf 14966972575) (lf 84670314741786) (lf 14966972575) (lf 14966972575)) (lf 3195235)) (node (node (lf 270365) (lf 9371864822732938641460) (lf 270365) (lf 270365)) (node (lf 113263121064070) (lf 17247928402) (lf 113263121064070) (lf 113263121064070)) (node (lf 138554573168812) (lf 891806189405896746) (lf 138554573168812) (lf 138554573168812)) (lf 9371765723749927010320))) (node (node (node (lf 7305658333200028598407) (lf 7379535382582227583000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992677) (lf 9298239996915272777818) (lf 12684992677) (lf 12684992677)) (node (lf 1522266157846528083) (lf 82467935666196) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1056889)) (node (node (lf 26939175854089) (lf 9371783744745506291740) (lf 26939175854089) (lf 26939175854089)) (node (lf 855785096552431766) (lf 8657600532) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 67626072629275) (lf 111058593857556) (lf 67626072629275) (lf 67626072629275)) (lf 3522861)) (node (node (lf 102814874558611) (lf 9150404808059149271080) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 1157533967026012198) (lf 12819325103) (lf 12819325103)) (node (lf 1810649) (lf 765702104525652004) (lf 1810649) (lf 1810649)) (lf 3482023)) (node (node (lf 1324087980348211239) (lf 9150666024534118629430) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1044953874296258696) (lf 675614712372822024) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13577380161131920359472) (lf 1062942978467528746) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 7379400274593406222360))) (node (node (node (lf 110511187435657) (lf 7896134288639582126104) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226791) (lf 10805583994) (lf 12819226791) (lf 12819226791)) (node (lf 14765719765) (lf 84670180179988) (lf 14765719765) (lf 14765719765)) (lf 3383707)) (node (node (lf 5704687637) (lf 6715371534432717832222) (lf 5704687637) (lf 5704687637)) (node (lf 12416524441) (lf 1157518572789252118) (lf 12416524441) (lf 12416524441)) (node (lf 6241820749) (lf 7305649325995941199894) (lf 6241820749) (lf 6241820749)) (lf 3342663)) (node (node (lf 33537051025429) (lf 9371864816135868874792) (lf 33537051025429) (lf 33537051025429)) (node (lf 466993) (lf 141298653642794) (lf 466993) (lf 466993)) (node (lf 1621361843598065704) (lf 8560199067492894195748) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3187075)) (node (node (lf 57727112241161) (lf 8855419042361449857082) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 738665111182671880) (lf 1679437) (lf 1679437)) (node (lf 66528440148023) (lf 129750291808324) (lf 66528440148023) (lf 66528440148023)) (lf 9150296712871999160344))) (node (node (node (lf 13624369291) (lf 6420178592157042720796) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 88519813791752) (lf 16174686377) (lf 16174686377)) (node (lf 122060287959238) (lf 891803990382395412) (lf 122060287959238) (lf 122060287959238)) (lf 3490073)) (node (node (lf 6715326495144419672198) (lf 7527109338470707314718) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094124085) (lf 141297579491354) (lf 4094124085) (lf 4094124085)) (node (lf 6376087631) (lf 82471291486230) (lf 6376087631) (lf 6376087631)) (lf 3293523)) (node (node (lf 52228882882575) (lf 8043618180232095678508) (lf 52228882882575) (lf 52228882882575)) (node (lf 9445588753034933305504) (lf 1157552660871446598) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1941613) (lf 90168141725732) (lf 1941613) (lf 1941613)) (lf 3473791)) (node (node (lf 8560081976655523119240) (lf 9150512912042392404040) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 52232104534031) (lf 1044909887320522760) (lf 52232104534031) (lf 52232104534031)) (lf 69827377979451) (lf 9371702677753190219800)))) (node (node (node (node (lf 565269) (lf 7896017195049270280216) (lf 565269) (lf 565269)) (node (lf 11068532865974057410602) (lf 9372026969911710318676) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7583965201) (lf 747675608032788494) (lf 7583965201) (lf 7583965201)) (lf 1153060608667254972)) (node (node (lf 1215997190170869775) (lf 6862999529118679597084) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1499191) (lf 141296774627342) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 7785185300) (lf 14564368537) (lf 14564368537)) (lf 3424553)) (node (node (lf 32437673631771) (lf 8855419026968287068190) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 909817295487451172) (lf 1564735) (lf 1564735)) (node (lf 1056863) (lf 7453232293481722200100) (lf 1056863) (lf 1056863)) (lf 3342691)) (node (node (lf 1319069) (lf 8043618185729653817398) (lf 1319069) (lf 1319069)) (node (lf 57729259987013) (lf 141302814376040) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114734799) (lf 93466273546282) (lf 17114734799) (lf 17114734799)) (lf 7600959357463881646096))) (node (node (node (lf 4899086345) (lf 9371783742546483036184) (lf 4899086345) (lf 4899086345)) (node (lf 1433647) (lf 9372081016405773746266) (lf 1433647) (lf 1433647)) (node (lf 64327403610195) (lf 1062931982679457812) (lf 64327403610195) (lf 64327403610195)) (lf 2105593)) (node (node (lf 10035389090458612408334) (lf 8043708243428550230044) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639543) (lf 141300800765972) (lf 8120639543) (lf 8120639543)) (node (lf 122610245001371) (lf 7785299988) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 102815008776339) (lf 8855274917277769089064) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819292319) (lf 141298385190950) (lf 12819292319) (lf 12819292319)) (node (lf 2105561) (lf 90165456961572) (lf 2105561) (lf 2105561)) (lf 3228021)) (node (node (lf 100617059377319) (lf 9372062982216054931510) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 74771354255368) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145137) (lf 108859570569284) (lf 16175145137) (lf 16175145137)) (lf 6346391613663047041048))) (node (node (node (lf 900803498022609030) (lf 9371873814539030609944) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288719377) (lf 725164211529007112) (lf 3288719377) (lf 3288719377)) (node (lf 14765719765) (lf 765702099425329172) (lf 14765719765) (lf 14765719765)) (lf 3375377)) (node (node (lf 47832447000599) (lf 6862963501421172195358) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576050203) (lf 1044923634303172630) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 738672810179985430) (lf 6241755165) (lf 6241755165)) (lf 3244363)) (node (node (lf 10478164998020239958042) (lf 9150548923247225389096) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564849) (lf 141300800766020) (lf 1564849) (lf 1564849)) (node (lf 136904835670185) (lf 909817292870205476) (lf 136904835670185) (lf 136904835670185)) (lf 3277179)) (node (node (lf 97318121824421) (lf 9150666026733141884986) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249124504285802504266) (lf 6272640657369000624136) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1684412239320891446) (lf 8188248132) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 6420223625954293252120))) (node (node (node (lf 13758603403) (lf 7600770212876601507868) (lf 13758603403) (lf 13758603403)) (node (lf 1499317) (lf 88519813840904) (lf 1499317) (lf 1499317)) (node (lf 999917878962077846) (lf 1062940778772611092) (lf 999917878962077846) (lf 999917878962077846)) (lf 3277083)) (node (node (lf 7896026205551489900678) (lf 8043618172535514284062) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094074925) (lf 1157536165243994138) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 7305649328194964455450) (lf 6376054815) (lf 6376054815)) (lf 3359063)) (node (node (lf 86441664369572614550798350) (lf 8855419034664868462636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5704884293) (lf 141300532691014) (lf 5704884293) (lf 5704884293)) (node (lf 68726792233005) (lf 891803990382641190) (lf 68726792233005) (lf 68726792233005)) (lf 8043465042451602014224)) (node (node (lf 1400875) (lf 9371909869724328706120) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 74774978527240) (lf 114912858300615) (lf 114912858300615)) (lf 69827243630683) (lf 7895981166252251250712)))) (node (node (node (node (lf 11208302727) (lf 7527091320773662916632) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577771) (lf 9298140915524447191126) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027432137) (lf 1062927584633323534) (lf 14027432137) (lf 14027432137)) (lf 69827243728959)) (node (node (lf 113811198697607) (lf 7379535384781250838556) (lf 113811198697607) (lf 113811198697607)) (node (lf 34638307581975) (lf 90170758299668) (lf 34638307581975) (lf 34638307581975)) (node (lf 9150562459341049888920) (lf 108857154650132) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3244331)) (node (node (lf 1270046982769180699) (lf 9298239963929923944478) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341883) (lf 1157554857613033508) (lf 8523341883) (lf 8523341883)) (node (lf 1056857) (lf 747687706284572708) (lf 1056857) (lf 1056857)) (lf 3244397)) (node (node (lf 3020234789) (lf 9371846809433940754486) (lf 3020234789) (lf 3020234789)) (node (lf 57729259970569) (lf 141303082827884) (lf 57729259970569) (lf 57729259970569)) (node (lf 17047617742) (lf 891806192895574058) (lf 17047617742) (lf 17047617742)) (lf 8043744265628499492880))) (node (node (node (lf 40134926082057) (lf 7896107267041817853976) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524477583) (lf 9372081032898448162936) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135158293) (lf 738675003700232212) (lf 64327135158293) (lf 64327135158293)) (lf 3252619)) (node (node (lf 7674638256168252850312) (lf 9150566931048665137180) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 129753177489428) (lf 8120639513) (lf 8120639513)) (node (lf 999920078253801626) (lf 129750157590548) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506497)) (node (node (lf 120409073868947) (lf 7527172394363048755240) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325151) (lf 141298653233194) (lf 17114325151) (lf 17114325151)) (node (lf 9445732885817342951584) (lf 90168141316132) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3277175)) (node (node (lf 819750800968704134) (lf 9150485882748046737466) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1486246156383649867) (lf 74774575480840) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 66528305913909) (lf 111058459639876) (lf 66528305913909) (lf 66528305913909)) (lf 6862900447727854010392))) (node (node (node (lf 1171595) (lf 9371909843336049639448) (lf 1171595) (lf 1171595)) (node (lf 7583703081) (lf 88519813398536) (lf 7583703081) (lf 7583703081)) (node (lf 52232641470487) (lf 90165456699412) (lf 52232641470487) (lf 52232641470487)) (lf 3490065)) (node (node (lf 1252047979033067543) (lf 7895990176750040891422) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 11585104751533025091626) (lf 141297311465494) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14832853149) (lf 747680009703178262) (lf 14832853149) (lf 14832853149)) (lf 3375437)) (node (node (lf 990895282853224602) (lf 9371927866530652176424) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548449) (lf 129753177489476) (lf 1548449) (lf 1548449)) (node (lf 136355079848104) (lf 90167872995364) (lf 136355079848104) (lf 136355079848104)) (lf 3416479)) (node (node (lf 97318121824393) (lf 9372062984415078187066) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906480331) (lf 765686708007419912) (lf 15906480331) (lf 15906480331)) (lf 113643749955258445145505848) (lf 7379454317788934766616))) (node (node (node (lf 13758734481) (lf 8855148809891132719132) (lf 13758734481) (lf 13758734481)) (node (lf 1499283) (lf 725164211931660302) (lf 1499283) (lf 1499283)) (node (lf 8120901719) (lf 891806189405683732) (lf 8120901719) (lf 8120901719)) (lf 3473693)) (node (node (lf 48929945346057) (lf 9371783745845017919518) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107757) (lf 88521021751322) (lf 8389107757) (lf 8389107757)) (node (lf 14967070935) (lf 738675009471676442) (lf 14967070935) (lf 14967070935)) (lf 3375457)) (node (node (lf 122608365592731) (lf 8043591159733843034158) (lf 122608365592731) (lf 122608365592731)) (node (lf 179225630408775) (lf 1044946175029739594) (lf 179225630408775) (lf 179225630408775)) (node (lf 110016824881924623630434348) (lf 91267384508454) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 6862900443329807499280)) (node (node (lf 1342130966965370923) (lf 9372062992111659581512) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 113813078204559) (lf 675618010907705358) (lf 113813078204559) (lf 113813078204559)) (lf 13946306041455445885018) (lf 7379481339386699038744))))) (node (node (node (node (node (lf 1204359) (lf 8043564126041450856472) (lf 1204359) (lf 1204359)) (node (lf 102266125508746) (lf 9298276018015710412876) (lf 102266125508746) (lf 102266125508746)) (node (lf 5436465229) (lf 909805195020632078) (lf 5436465229) (lf 5436465229)) (lf 68727732019261)) (node (node (lf 112161730035850) (lf 7379454319987958022172) (lf 112161730035850) (lf 112161730035850)) (node (lf 64324987297813) (lf 88520216051726) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901657) (lf 93466407550996) (lf 8120901657) (lf 8120901657)) (lf 3195173)) (node (node (lf 101715094462601) (lf 9371864810638310735902) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091067) (lf 747687708901818404) (lf 16980091067) (lf 16980091067)) (node (lf 17114587351) (lf 84667898822682) (lf 17114587351) (lf 17114587351)) (lf 3514795)) (node (node (lf 8191210140627843072142) (lf 9371765743541136310324) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 118210990497927) (lf 141302814277714) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057627309) (lf 91267250405414) (lf 132507057627309) (lf 132507057627309)) (lf 7379481334988652527632))) (node (node (node (lf 11208417415) (lf 9150404799263056248856) (lf 11208417415) (lf 11208417415)) (node (lf 15906218155) (lf 9298276023513268551766) (lf 15906218155) (lf 15906218155)) (node (lf 16174948497) (lf 738672804676943892) (lf 16174948497) (lf 16174948497)) (lf 2105473)) (node (node (lf 7600842271574581174406) (lf 8855274910680699322396) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 101717107859607) (lf 141298653020180) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694859) (lf 1044946171204288532) (lf 67626072694859) (lf 67626072694859)) (lf 3440941)) (node (node (lf 87421711769739) (lf 7379517376979811090472) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341871) (lf 1157518573862993958) (lf 8523341871) (lf 8523341871)) (node (lf 1827025) (lf 8560054952304818077732) (lf 1827025) (lf 1827025)) (lf 3408241)) (node (node (lf 12080971941) (lf 8855401025763917086774) (lf 12080971941) (lf 12080971941)) (node (lf 1044953874766045382) (lf 17247977588) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1974385) (lf 93466273660970) (lf 1974385) (lf 1974385)) (lf 6198808653873847435288))) (node (node (node (lf 110511187370119) (lf 9371846792941266337816) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745452199) (lf 141300800765985) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 909811792090447892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3482023)) (node (node (lf 29139004497941) (lf 6346436652957855711262) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 725164212468531222) (lf 12416622761) (lf 12416622761)) (node (lf 6241869901) (lf 693636810550755350) (lf 6241869901) (lf 6241869901)) (lf 3211591)) (node (node (lf 8043618171440365453450) (lf 9150485872852442087464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 499769) (lf 1157552658992398378) (lf 499769) (lf 499769)) (node (lf 62129453998121) (lf 891802894092255268) (lf 62129453998121) (lf 62129453998121)) (lf 3473785)) (node (node (lf 1384489) (lf 8043744288718243676218) (lf 1384489) (lf 1384489)) (node (lf 113263389532298) (lf 6125057697579801018376) (lf 113263389532298) (lf 113263389532298)) (node (lf 1675407238955171892) (lf 7785300036) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 7895918115857467949080))) (node (node (node (lf 11476787339) (lf 9372080980121890029592) (lf 11476787339) (lf 11476787339)) (node (lf 16174686383) (lf 141296371646472) (lf 16174686383) (lf 16174686383)) (node (lf 65427317907479) (lf 90168141053972) (lf 65427317907479) (lf 65427317907479)) (lf 3408153)) (node (node (lf 118208171532435) (lf 8043600158137004769310) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550758555) (lf 1157516374034399258) (lf 12550758555) (lf 12550758555)) (node (lf 16980353181) (lf 1044917583901917206) (lf 16980353181) (lf 16980353181)) (lf 3195219)) (node (node (lf 52228882915343) (lf 9372080988917983051816) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 17247977540) (lf 1450145) (lf 1450145)) (node (lf 8255266891) (lf 1062939679932645412) (lf 8255266891) (lf 8255266891)) (lf 3359103)) (node (node (lf 128105521160329) (lf 9298077857433082495048) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523106831) (lf 891787497708224520) (lf 44535523106831) (lf 44535523106831)) (lf 1153058409375531192) (lf 8043537104443686584344)))) (node (node (node (node (lf 303113) (lf 6715425574329711493144) (lf 303113) (lf 303113)) (node (lf 59926403964965) (lf 9372026966613175435342) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448785) (lf 675618013994729486) (lf 5436448785) (lf 5436448785)) (lf 114852675792889672121417788)) (node (node (lf 43432789811215) (lf 9297933718055750565916) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622757) (lf 141296774578190) (lf 12416622757) (lf 12416622757)) (node (lf 14564384921) (lf 5503483924) (lf 14564384921) (lf 14564384921)) (lf 3260711)) (node (node (lf 7969822190145161576584) (lf 8043744273325080887326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12684992669) (lf 141298250580004) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 84670583177242) (lf 17114587295) (lf 17114587295)) (lf 3228003)) (node (node (lf 270361) (lf 9298122882434240004148) (lf 270361) (lf 270361)) (node (lf 117661167575174) (lf 17247944786) (lf 117661167575174) (lf 117661167575174)) (node (lf 131957301805228) (lf 909820588183814186) (lf 131957301805228) (lf 131957301805228)) (lf 8043618164838932889616))) (node (node (node (lf 1122313) (lf 7600896311467144855576) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 9372026973210245202010) (lf 15906218149) (lf 15906218149)) (node (lf 185823237144659) (lf 891795194289242132) (lf 185823237144659) (lf 185823237144659)) (lf 1056881)) (node (node (lf 44531361898505) (lf 8043681221830785957916) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 17247535124) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961290) (lf 111058862293012) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3391797)) (node (node (lf 120407060603027) (lf 9371765736944066543656) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 141298384912422) (lf 12819325087) (lf 12819325087)) (node (lf 2105565) (lf 765702104794087460) (lf 2105565) (lf 2105565)) (lf 3506545)) (node (node (lf 161631296618535) (lf 9298239977124063477814) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560262142083443769480) (lf 738665108095533064) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 111225898279994892218925104) (lf 909835981346619460) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 7600761203478323494936))) (node (node (node (lf 110512261177481) (lf 8043708241229526974488) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745419407) (lf 1157503178686709768) (lf 11745419407) (lf 11745419407)) (node (lf 14765719765) (lf 84670314397716) (lf 14765719765) (lf 14765719765)) (lf 3211535)) (node (node (lf 1237015) (lf 6862945487022662680606) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 88520752922646) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 7453223278585886048278) (lf 8389369941) (lf 8389369941)) (lf 3490121)) (node (node (lf 51129237069845) (lf 8855364989270316662824) (lf 51129237069845) (lf 51129237069845)) (node (lf 96718788214909369626001440) (lf 141298653675562) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 136905372803273) (lf 8707773020082839044132) (lf 136905372803273) (lf 136905372803273)) (lf 3195259)) (node (node (lf 57727112224777) (lf 9150566947541339553850) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 8707601867903835865096) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826975031351) (lf 129750560243780) (lf 69826975031351) (lf 69826975031351)) (lf 9297870665461944008728))) (node (node (node (lf 13624500363) (lf 6862900449926877265948) (lf 13624500363) (lf 13624500363)) (node (lf 16174686353) (lf 141296371925000) (lf 16174686353) (lf 16174686353)) (node (lf 999917878962077846) (lf 909818389160312852) (lf 999917878962077846) (lf 999917878962077846)) (lf 3522841)) (node (node (lf 7895918115861830975622) (lf 7600896314765679738910) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124077) (lf 891801247240732698) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 82471559921686) (lf 8523604059) (lf 8523604059)) (lf 3342675)) (node (node (lf 52231030431767) (lf 7527172396562072010796) (lf 52231030431767) (lf 52231030431767)) (node (lf 46734412161093) (lf 1062958374515998790) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727060930637) (lf 765703200681836582) (lf 68727060930637) (lf 68727060930637)) (lf 3506559)) (node (node (lf 8560118005452542083208) (lf 8043744296414825070664) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 52232104501263) (lf 1062924286098440200) (lf 52232104501263) (lf 52232104501263)) (lf 68727732002907) (lf 6420241640352802766872)))) (node (node (node (node (lf 565285) (lf 9371756720948718764056) (lf 565285) (lf 565285)) (node (lf 11068532865974057410596) (lf 9372062998708729348180) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14027448525) (lf 765690006542303246) (lf 14027448525) (lf 14027448525)) (lf 1153060608667254972)) (node (node (lf 1216014783430770703) (lf 6863008536317934354460) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 31339772698647) (lf 88520752545812) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885001) (lf 7919403028) (lf 16711885001) (lf 16711885001)) (lf 3522857)) (node (node (lf 50029859676187) (lf 9150566932148176764958) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 90165456699425) (lf 4228341815) (lf 4228341815)) (node (lf 761937) (lf 747687703600218148) (lf 761937) (lf 761937)) (lf 3211625)) (node (node (lf 1319065) (lf 7896107283534492270646) (lf 1319065) (lf 1319065)) (node (lf 40136939708425) (lf 141302814392424) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114734767) (lf 93466407764010) (lf 17114734767) (lf 17114734767)) (lf 9150485859658302554128))) (node (node (node (lf 22541666230281) (lf 7527172385566955733016) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841409253391) (lf 9298276037806919712880) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045651) (lf 82471156891668) (lf 64327672045651) (lf 64327672045651)) (lf 2105585)) (node (node (lf 82209907429036952849072136) (lf 8043735265026314502172) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 10805198868) (lf 8120639541) (lf 8120639541)) (node (lf 122060556427466) (lf 8187953172) (lf 122060556427466) (lf 122060556427466)) (lf 3375425)) (node (node (lf 120407194820755) (lf 9150422822457658785832) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325175) (lf 141298385207334) (lf 17114325175) (lf 17114325175)) (node (lf 1777825) (lf 1062939679261229092) (lf 1777825) (lf 1777825)) (lf 3277173)) (node (node (lf 96218610196615) (lf 9372080996614564446262) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979639883) (lf 891787497707831304) (lf 58829979639883) (lf 58829979639883)) (node (lf 9445818463007429755056) (lf 108859839004740) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 6420178589958019465240))) (node (node (node (lf 900812294115631238) (lf 7896161310237346398232) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3288702993) (lf 738678858701897736) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 90164517175316) (lf 1761367) (lf 1761367)) (lf 3408145)) (node (node (lf 47832447049751) (lf 8043555122140730982430) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450027) (lf 1157552657650221078) (lf 67624193450027) (lf 67624193450027)) (node (lf 8389369885) (lf 738672810448420886) (lf 8389369885) (lf 8389369885)) (lf 3260747)) (node (node (lf 10478164998020239958036) (lf 8855419032465845207080) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564833) (lf 10805198916) (lf 1564833) (lf 1564833)) (node (lf 136355549880520) (lf 1044925280483426340) (lf 136355549880520) (lf 136355549880520)) (lf 3342715)) (node (node (lf 101716168335525) (lf 9298239979323086733370) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285802504260) (lf 747672309497905160) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 2039929) (lf 909835984567877702) (lf 2039929) (lf 2039929)) (lf 6641584554839210524696))) (node (node (node (lf 13758734475) (lf 7822131141761518780444) (lf 13758734475) (lf 13758734475)) (node (lf 1482899) (lf 141296371974152) (lf 1482899) (lf 1482899)) (node (lf 122060220711062) (lf 91267250044948) (lf 122060220711062) (lf 122060220711062)) (lf 3375389)) (node (node (lf 7896026205551422750854) (lf 8855274911780210950174) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 141297579606042) (lf 4094074909) (lf 4094074909)) (node (lf 8523604047) (lf 7453223280784909303834) (lf 8523604047) (lf 8523604047)) (lf 3359067)) (node (node (lf 86441664369572614550765582) (lf 9372026947921477763116) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463857270853) (lf 141300532723782) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 13429788193594314408012) (lf 909818389160558630) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 5829873768000938803216)) (node (node (lf 1342104577880981547) (lf 8855419050058031251528) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027448523) (lf 8707773004689676255240) (lf 14027448523) (lf 14027448523)) (lf 69827243630651) (lf 6641611576436974796824)))) (node (node (node (node (lf 13355786375) (lf 7600878297068635340824) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059301) (lf 9371927891819419615318) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174948557) (lf 78073110757390) (lf 16174948557) (lf 16174948557)) (lf 115457138711704186634616894)) (node (node (lf 6420178585566483398790) (lf 7527109337371195686940) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65425170161703) (lf 141298250317844) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794139) (lf 108859436351508) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 1270064574955225115) (lf 9372026940224896368670) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228309039) (lf 141298250973220) (lf 4228309039) (lf 4228309039)) (node (lf 1056849) (lf 765702101170208804) (lf 1056849) (lf 1056849)) (lf 3309933)) (node (node (lf 1315079681447624741) (lf 9371864823832450269238) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 99135754527527676485877768) (lf 129753177604204) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17047617710) (lf 909820588720734250) (lf 17047617710) (lf 17047617710)) (lf 9298140877041540218896))) (node (node (node (lf 84122371432583) (lf 8043681219631762702360) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879702695) (lf 88519813898248) (lf 11879702695) (lf 11879702695)) (node (lf 64327672045637) (lf 747682203089190932) (lf 64327672045637) (lf 64327672045637)) (lf 3285391)) (node (node (lf 10403111059) (lf 9298140883638609985564) (lf 10403111059) (lf 10403111059)) (node (lf 12416639157) (lf 141303082745876) (lf 12416639157) (lf 12416639157)) (node (lf 120960977551514) (lf 129750291808276) (lf 120960977551514) (lf 120960977551514)) (lf 3522881)) (node (node (lf 6862900449933387776138) (lf 7600959370658021179432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371806279240076607646) (lf 1157533967294447658) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2900074) (lf 7453376408669798318116) (lf 2900074) (lf 2900074)) (lf 3342711)) (node (node (lf 100067236446375) (lf 8043699252721969889338) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486246157188956235) (lf 74774709698568) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 68727329169461) (lf 111058593857604) (lf 68727329169461) (lf 68727329169461)) (lf 7379409281792660979736))) (node (node (node (lf 1269899) (lf 9298140881439586730008) (lf 1269899) (lf 1269899)) (node (lf 7583703057) (lf 141296371531784) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003847) (lf 1044925280483049492) (lf 65426781003847) (lf 65426781003847)) (lf 3522833)) (node (node (lf 1252047979033116695) (lf 8043564129339985739806) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 11585104751533025091610) (lf 88520753365014) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16980353237) (lf 765694404588814358) (lf 16980353237) (lf 16980353237)) (lf 3457357)) (node (node (lf 1302559) (lf 9298239969427482083368) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 141303082745924) (lf 2105533) (lf 2105533)) (node (lf 1117024664621220008) (lf 90168141430820) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3441021)) (node (node (lf 128104447402121) (lf 9372080998813587701818) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906513101) (lf 7453250292487068925960) (lf 15906513101) (lf 15906513101)) (lf 113643749955257345633878072) (lf 7527028270378879615000))) (node (node (node (lf 13758734493) (lf 9150296715071022415900) (lf 13758734493) (lf 13758734493)) (node (lf 1532051) (lf 1157509776159227918) (lf 1532051) (lf 1532051)) (node (lf 8120901717) (lf 909820588183601172) (lf 8120901717) (lf 8120901717)) (lf 3490077)) (node (node (lf 84626873552489231146975240) (lf 7600959365160463040542) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107741) (lf 141297579884570) (lf 8389107741) (lf 8389107741)) (node (lf 14967070927) (lf 6272640667264605274138) (lf 14967070927) (lf 14967070927)) (lf 3408225)) (node (node (lf 7010483411371519295630) (lf 8043618181331607306286) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 179226167279687) (lf 1157554860163170378) (lf 179226167279687) (lf 179226167279687)) (node (lf 13429788191944845393964) (lf 91267652943910) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 7379409277394614468624)) (node (node (lf 102816082665643) (lf 9372081006510169096264) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 738668406630416398) (lf 14966972619) (lf 14966972619)) (lf 13946297033705294348346) (lf 7527055291976643887128))))) (node (node (node (node (node (lf 1204363) (lf 9150368770466037219352) (lf 1204363) (lf 1204363)) (node (lf 102266259726474) (lf 9372062994310682837068) (lf 102266259726474) (lf 102266259726474)) (node (lf 5436465169) (lf 78070828662798) (lf 5436465169) (lf 5436465169)) (lf 68727329366109)) (node (node (lf 112161730035856) (lf 8043537106642709839900) (lf 112161730035856) (lf 112161730035856)) (node (lf 11363464596172608667668) (lf 1157533965415399438) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14564384981) (lf 93466675986452) (lf 14564384981) (lf 14564384981)) (lf 3162407)) (node (node (lf 828750302635278472) (lf 8043708244528061857822) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058221) (lf 1157516374705487908) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 1044919782925172762) (lf 14967038111) (lf 14967038111)) (lf 3539297)) (node (node (lf 1318945) (lf 8043618184630142189620) (lf 1318945) (lf 1318945)) (node (lf 118211393151111) (lf 129753177489490) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104127393965) (lf 91267653058598) (lf 139104127393965) (lf 139104127393965)) (lf 7895990169053459496976))) (node (node (node (lf 13355901063) (lf 9297978751853001097240) (lf 13355901063) (lf 13355901063)) (node (lf 11879686309) (lf 9372081014206750490710) (lf 11879686309) (lf 11879686309)) (node (lf 50033618231379) (lf 747680004065902612) (lf 50033618231379) (lf 50033618231379)) (lf 1056895)) (node (node (lf 7600842271574514024582) (lf 9150422815860589019164) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292327) (lf 4563673108) (lf 12819292327) (lf 12819292327)) (node (lf 50033349713947) (lf 1062960569982205972) (lf 50033349713947) (lf 50033349713947)) (lf 3457325)) (node (node (lf 102815008792731) (lf 7896026211044618059816) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 91270270189606) (lf 8523341855) (lf 8523341855)) (node (lf 2105567) (lf 8707628904894762926116) (lf 2105567) (lf 2105567)) (lf 3441009)) (node (node (lf 12081004709) (lf 9150548930943806783542) (lf 12081004709) (lf 12081004709)) (node (lf 972891882211819656) (lf 17247977590) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13577380161132188991536) (lf 93466676314154) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 6420169582758764707864))) (node (node (node (lf 110512261111943) (lf 9371864807339775852568) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226795) (lf 141303082745889) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400518164) (lf 84667898478612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3514795)) (node (node (lf 46731190542357) (lf 6420223629252828135454) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 1157509776696098838) (lf 12416622745) (lf 12416622745)) (node (lf 8389369947) (lf 7453178242589612261398) (lf 8389369947) (lf 8389369947)) (lf 3260743)) (node (node (lf 8043618172539877081226) (lf 9298059825442386935848) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 499761) (lf 1157554858015686698) (lf 499761) (lf 499761)) (node (lf 66527500509225) (lf 891802894360690724) (lf 66527500509225) (lf 66527500509225)) (lf 3506553)) (node (node (lf 22542605918217) (lf 9298122885732774887482) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860459298954) (lf 738665110243147784) (lf 119860459298954) (lf 119860459298954)) (node (lf 69827109511255) (lf 7919517764) (lf 69827109511255) (lf 69827109511255)) (lf 8043492068447412797464))) (node (node (node (lf 13624270987) (lf 6198817663272125448220) (lf 13624270987) (lf 13624270987)) (node (lf 11879686313) (lf 1157552656710696968) (lf 11879686313) (lf 11879686313)) (node (lf 65426780905495) (lf 765703198936973332) (lf 65426780905495) (lf 65426780905495)) (lf 3424537)) (node (node (lf 118209782210711) (lf 9371765731446508404766) (lf 118209782210711) (lf 118209782210711)) (node (lf 855787295844155546) (lf 765700457674129434) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1826911) (lf 1062931982679834646) (lf 1826911) (lf 1826911)) (lf 3227987)) (node (node (lf 52231030431771) (lf 9150404810258172526636) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105521) (lf 1157536168196784198) (lf 2105521) (lf 2105521)) (node (lf 8255266859) (lf 1062939680201080868) (lf 8255266859) (lf 8255266859)) (lf 3383707)) (node (node (lf 6789194545579406164104) (lf 9371864833728054919240) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 52232104534087) (lf 909801896486141960) (lf 52232104534087) (lf 52232104534087)) (lf 69827377979499) (lf 9150341748868272947224)))) (node (node (node (node (lf 565257) (lf 7379508360984463310872) (lf 565257) (lf 565257)) (node (lf 59927477723179) (lf 9372081009808703979598) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965257) (lf 693632412504244238) (lf 7583965257) (lf 7583965257)) (lf 114852675792886373586534460)) (node (node (lf 43433863553039) (lf 6862972507520915324956) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 141296774594574) (lf 12685058213) (lf 12685058213)) (node (lf 14564368585) (lf 127550328700948) (lf 14564368585) (lf 14564368585)) (lf 3309863)) (node (node (lf 972878685320454280) (lf 9298122870339612098590) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091053) (lf 891802896977936420) (lf 16980091053) (lf 16980091053)) (node (lf 778333) (lf 747687702660694052) (lf 778333) (lf 778333)) (lf 3260771)) (node (node (lf 270353) (lf 9372026952319524274228) (lf 270353) (lf 270353)) (node (lf 117661570228358) (lf 17247977554) (lf 117661570228358) (lf 117661570228358)) (node (lf 138554371571884) (lf 93463991844906) (lf 138554371571884) (lf 138554371571884)) (lf 9297996761853464100880))) (node (node (node (lf 1677860873) (lf 7896044216647034552344) (lf 1677860873) (lf 1677860873)) (node (lf 15906349229) (lf 9298276025712291807322) (lf 15906349229) (lf 15906349229)) (node (lf 185823505580115) (lf 909809593067159572) (lf 185823505580115) (lf 185823505580115)) (lf 2105599)) (node (node (lf 10035244966473436872712) (lf 8043699236229295472668) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 3825655861) (lf 108862456250388) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608357357961242) (lf 127550328815636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424565)) (node (node (lf 102814874558603) (lf 7379535391378320605224) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325179) (lf 1157552658723962918) (lf 17114325179) (lf 17114325179)) (node (lf 1810593) (lf 891802890871013412) (lf 1810593) (lf 1810593)) (lf 3539313)) (node (node (lf 161631833489447) (lf 9372026953419035902006) (lf 161631833489447) (lf 161631833489447)) (node (lf 1044953874766045320) (lf 747672307484491784) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16175177961) (lf 108857154650180) (lf 16175177961) (lf 16175177961)) (lf 8043483061248158040088))) (node (node (node (lf 110512261243017) (lf 9150512885654113337368) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226767) (lf 88519813005320) (lf 12819226767) (lf 12819226767)) (node (lf 1769685) (lf 84670582833172) (lf 1769685) (lf 1769685)) (lf 3244303)) (node (node (lf 30238650343447) (lf 7379454321087469649950) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 1157533965952270358) (lf 16711622809) (lf 16711622809)) (node (lf 6241820701) (lf 738672807764066326) (lf 6241820701) (lf 6241820701)) (lf 3539273)) (node (node (lf 10478020867438799962132) (lf 9150512894450206359592) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564861) (lf 108862456250436) (lf 1564861) (lf 1564861)) (node (lf 136905372803241) (lf 909817292467552292) (lf 136905372803241) (lf 136905372803241)) (lf 3219847)) (node (node (lf 89464347826477860678582280) (lf 9298140900131284402234) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59929625469003) (lf 738665113598590984) (lf 59929625469003) (lf 59929625469003)) (node (lf 1684415537923154006) (lf 7919796292) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 9371657641756916432920))) (node (node (node (lf 11611021451) (lf 7379409283991684235292) (lf 11611021451) (lf 11611021451)) (node (lf 12550856885) (lf 88519813808136) (lf 12550856885) (lf 12550856885)) (node (lf 122060287959190) (lf 91264968343572) (lf 122060287959190) (lf 122060287959190)) (lf 3195163)) (node (node (lf 7896026205551489900690) (lf 7822257243650597011486) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094124061) (lf 1157533966220705818) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 909809596288811030) (lf 6376087583) (lf 6376087583)) (lf 3391829)) (node (node (lf 86441664234464075638292494) (lf 9150503889449974857772) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 5167980613) (lf 1157554859894734918) (lf 5167980613) (lf 5167980613)) (node (lf 68727060930605) (lf 8707628905994274553894) (lf 68727060930605) (lf 68727060930605)) (lf 3539327)) (node (node (lf 8560118009301034123400) (lf 8855401035659521736776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12322848423588720623686) (lf 74774575874056) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 68727732002875) (lf 7379472332187444281368)))) (node (node (node (node (lf 9597689991) (lf 6863008534118911098904) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 9372081013107238862932) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448521) (lf 891790796243107854) (lf 14027448521) (lf 14027448521)) (lf 2089087)) (node (node (lf 96216999387271) (lf 8043600157037493141532) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508519) (lf 141297310679060) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564270233) (lf 8187838484) (lf 14564270233) (lf 14564270233)) (lf 3162411)) (node (node (lf 50031738724379) (lf 9298140884738121613342) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 90170758676516) (lf 4228341807) (lf 4228341807)) (node (lf 1056861) (lf 8707610890496253411364) (lf 1056861) (lf 1056861)) (lf 3309929)) (node (node (lf 1319057) (lf 8855337975369133785142) (lf 1319057) (lf 1319057)) (node (lf 57729259986953) (lf 141302814425192) (lf 57729259986953) (lf 57729259986953)) (node (lf 16174932143) (lf 93466676199466) (lf 16174932143) (lf 16174932143)) (lf 9371864802941729341456))) (node (node (node (lf 40133852274697) (lf 7600959361861928157208) (lf 40133852274697) (lf 40133852274697)) (node (lf 34637770711055) (lf 9372063014101892137072) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327135158341) (lf 82471291109396) (lf 64327135158341) (lf 64327135158341)) (lf 3187075)) (node (node (lf 10035389090458612408328) (lf 8043744272225569259548) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 3825541145) (lf 17247649812) (lf 3825541145) (lf 3825541145)) (node (lf 999920078253801626) (lf 127551268519956) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408193)) (node (node (lf 102815008776331) (lf 9297996775047603634216) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819226783) (lf 141298385240102) (lf 12819226783) (lf 12819226783)) (node (lf 2105553) (lf 90167738662948) (lf 2105553) (lf 2105553)) (lf 3211639)) (node (node (lf 100616656707719) (lf 8043681238323460374586) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519692063703115) (lf 909801896485748744) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 68727597867093) (lf 111056177938500) (lf 68727597867093) (lf 68727597867093)) (lf 6641539518842936737816))) (node (node (node (lf 900812294652502150) (lf 8043744270026546003992) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7583703085) (lf 1157515273314795528) (lf 7583703085) (lf 7583703085)) (node (lf 48934106587159) (lf 891802890870751252) (lf 48934106587159) (lf 48934106587159)) (lf 3440913)) (node (node (lf 1252030385236410391) (lf 6862972508620426952734) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 67624193450011) (lf 1157554856673509398) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853197) (lf 747680006079299606) (lf 14832853197) (lf 14832853197)) (lf 3293515)) (node (node (lf 12684861595) (lf 9150566937645734903848) (lf 12684861595) (lf 12684861595)) (node (lf 2105535) (lf 17247649860) (lf 2105535) (lf 2105535)) (node (lf 136355549880488) (lf 1062939679261343780) (lf 136355549880488) (lf 136355549880488)) (lf 3375485)) (node (node (lf 92919941079177) (lf 9372026955618059157562) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432139) (lf 7453232278088559411208) (lf 14027432139) (lf 14027432139)) (node (lf 66528440393833) (lf 111058862358602) (lf 66528440393833) (lf 66528440393833)) (lf 6715371531134182948888))) (node (node (node (lf 11611119761) (lf 7895918118056491204636) (lf 11611119761) (lf 11611119761)) (node (lf 12550856851) (lf 88520215658510) (lf 12550856851) (lf 12550856851)) (node (lf 1777753) (lf 91267652698132) (lf 1777753) (lf 1777753)) (lf 3391773)) (node (node (lf 1253401) (lf 9150422816960100646942) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 1157552657918656538) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 738675006787321882) (lf 6375989279) (lf 6375989279)) (lf 3391835)) (node (node (lf 87421577519247) (lf 9298276000423524368428) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 111061479604298) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314407980) (lf 91264968589350) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 6862891436130552741904)) (node (node (lf 1342130966160048171) (lf 9298239987019668127816) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 122609439695047) (lf 909801899707416584) (lf 122609439695047) (lf 122609439695047)) (lf 69827243499579) (lf 6715398552731947221016)))) (node (node (node (node (lf 10134610055) (lf 7822239225953552613400) (lf 10134610055) (lf 10134610055)) (node (lf 11611234469) (lf 9150666042126304673878) (lf 11611234469) (lf 11611234469)) (node (lf 14027432081) (lf 78073244975118) (lf 14027432081) (lf 14027432081)) (lf 14093889002893577273406)) (node (node (lf 7600770206283894702214) (lf 7600896313666168111132) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 65425170161687) (lf 91270269943828) (lf 65425170161687) (lf 65425170161687)) (node (lf 67626341195851) (lf 108859570569236) (lf 67626341195851) (lf 67626341195851)) (lf 3326251)) (node (node (lf 1270064576834273307) (lf 9372080983420424912926) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228309023) (lf 90170758971428) (lf 4228309023) (lf 4228309023)) (node (lf 106390194915959185433296928) (lf 7305676355290286866468) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342701)) (node (node (lf 99517413531813) (lf 7896161326730020814902) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485861384) (lf 141303082860652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16107815086) (lf 909820591136653354) (lf 16107815086) (lf 16107815086)) (lf 9372026932528314974224))) (node (node (node (lf 92918464454791) (lf 8855337958876459368472) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702671) (lf 88520216551438) (lf 11879702671) (lf 11879702671)) (node (lf 51132995510293) (lf 765696601867108372) (lf 51132995510293) (lf 51132995510293)) (lf 3350935)) (node (node (lf 1237139) (lf 9371927859933582409756) (lf 1237139) (lf 1237139)) (node (lf 12416639145) (lf 17247928340) (lf 12416639145) (lf 12416639145)) (node (lf 122060489179290) (lf 129750560243732) (lf 122060489179290) (lf 122060489179290)) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 7822320299542938452008) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516157) (lf 1157536166317735978) (lf 516157) (lf 516157)) (node (lf 1908841) (lf 891802891676336164) (lf 1908841) (lf 1908841)) (lf 3408249)) (node (node (lf 95668787273862) (lf 9371864826031473524794) (lf 95668787273862) (lf 95668787273862)) (node (lf 1486246157188972619) (lf 74774978134024) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1675407239156768852) (lf 111058862293060) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 7526983234382605828120))) (node (node (node (lf 1400971) (lf 9298239960631389061144) (lf 1400971) (lf 1400971)) (node (lf 11879702701) (lf 891801246032773128) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 1062939679260966932) (lf 47834326425623) (lf 47834326425623)) (lf 3211543)) (node (node (lf 118207768879251) (lf 8043591150937750011934) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107371) (lf 141297311498262) (lf 12685107371) (lf 12685107371)) (node (lf 14832803997) (lf 7453250300183650320406) (lf 14832803997) (lf 14832803997)) (lf 3490125)) (node (node (lf 17044242358287) (lf 9372026945722454507560) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 17247928388) (lf 1515697) (lf 1515697)) (node (lf 8255283307) (lf 8707908128071660404772) (lf 8255283307) (lf 8255283307)) (lf 3473789)) (node (node (lf 97318121808009) (lf 7822338331533634011208) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906611405) (lf 8707628889501600137224) (lf 15906611405) (lf 15906611405)) (lf 140754200363192) (lf 7600815246673852039192))) (node (node (node (lf 94568470151306) (lf 9297870667660967264284) (lf 94568470151306) (lf 94568470151306)) (node (lf 102266796671122) (lf 738678859104550926) (lf 102266796671122) (lf 102266796671122)) (node (lf 5973385241) (lf 93463991631892) (lf 5973385241) (lf 5973385241)) (lf 3359007)) (node (node (lf 84628054252200188107210772) (lf 8043681222930297585694) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 141297579900954) (lf 12685107381) (lf 12685107381)) (node (lf 17114587355) (lf 747682205102555162) (lf 17114587355) (lf 17114587355)) (lf 3440993)) (node (node (lf 8191075032088930599054) (lf 9297996778346138517550) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 179226167328839) (lf 141300801110090) (lf 179226167328839) (lf 179226167328839)) (node (lf 13429788193594314162220) (lf 891803993872318502) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 7895918111459421437968)) (node (node (lf 96218878664843) (lf 9371900864724097204300) (lf 96218878664843) (lf 96218878664843)) (node (lf 13893197967) (lf 747675606019375118) (lf 13893197967) (lf 13893197967)) (lf 13946306040904549089338) (lf 7600842268271616311320))))) (node (node (node (node (node (lf 9799024774) (lf 9297942723055982067736) (lf 9799024774) (lf 9799024774)) (node (lf 1417261) (lf 9372081008709192351820) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 78073110364174) (lf 5436448841) (lf 5436448841)) (lf 68727329366077)) (node (node (lf 1171471) (lf 6862963500321660567580) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136868) (lf 141296774299662) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564384969) (lf 108856349327380) (lf 14564384969) (lf 14564384969)) (lf 3211559)) (node (node (lf 972865490711134344) (lf 7896161313535881281566) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685058205) (lf 765702107411333156) (lf 12685058205) (lf 12685058205)) (node (lf 17114587343) (lf 84670180524058) (lf 17114587343) (lf 17114587343)) (lf 3162467)) (node (node (lf 270367) (lf 7527172400960118521908) (lf 270367) (lf 270367)) (node (lf 117661570236615) (lf 141303082745938) (lf 117661570236615) (lf 117661570236615)) (node (lf 138554573168844) (lf 1062940779712708646) (lf 138554573168844) (lf 138554573168844)) (lf 7896026197850478526480))) (node (node (node (lf 13356032135) (lf 9371765728147973521432) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 9150666044325327929434) (lf 130304007577765) (lf 130304007577765)) (node (lf 1522266157846528083) (lf 765694402843820052) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1056893)) (node (node (lf 1187857) (lf 9297996768450533867548) (lf 1187857) (lf 1187857)) (node (lf 12282290327) (lf 10805084180) (lf 12282290327) (lf 12282290327)) (node (lf 67626072694811) (lf 111058459639828) (lf 67626072694811) (lf 67626072694811)) (lf 3506477)) (node (node (lf 120407194837147) (lf 8855256902879259574312) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 141298384797734) (lf 12819325111) (lf 12819325111)) (node (lf 1826977) (lf 765702104391434276) (lf 1826977) (lf 1826977)) (lf 3457393)) (node (node (lf 1368103) (lf 9298122883533751631926) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747592) (lf 639585918440816648) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13577380161132188794928) (lf 1044928579958013994) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 6862891440528599253016))) (node (node (node (lf 92919001391241) (lf 7822347312344609701912) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745452175) (lf 10805583988) (lf 11745452175) (lf 11745452175)) (node (lf 14765719765) (lf 1062934181702746132) (lf 14765719765) (lf 14765719765)) (lf 3547567)) (node (node (lf 46732801155093) (lf 6641584558137745408030) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 1157515274254319638) (lf 16711622837) (lf 16711622837)) (node (lf 6241869853) (lf 738672806824542230) (lf 6241869853) (lf 6241869853)) (lf 3293511)) (node (node (lf 1286173) (lf 9371846801737359360040) (lf 1286173) (lf 1286173)) (node (lf 1056829) (lf 141298653626410) (lf 1056829) (lf 1056829)) (node (lf 1621357445551554600) (lf 909817290185850916) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3539321)) (node (node (lf 57727112241189) (lf 9371909862027747311674) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860593516682) (lf 7453223270889304653832) (lf 119860593516682) (lf 119860593516682)) (node (lf 69827109511223) (lf 8187953220) (lf 69827109511223) (lf 69827109511223)) (lf 8855148807692109463576))) (node (node (node (lf 11476885643) (lf 6346391615862070296604) (lf 11476885643) (lf 11476885643)) (node (lf 11879653521) (lf 1157554855733985288) (lf 11879653521) (lf 11879653521)) (node (lf 103367511432038939215151174) (lf 91264028819476) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3473689)) (node (node (lf 118209782145159) (lf 7379535385880762466334) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548349) (lf 88521021358106) (lf 1548349) (lf 1548349)) (node (lf 6376087639) (lf 82471157268502) (lf 6376087639) (lf 6376087639)) (lf 3277139)) (node (node (lf 34636696838159) (lf 9371765739143089799212) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105505) (lf 141300532396102) (lf 2105505) (lf 2105505)) (node (lf 7181262891) (lf 90168141709348) (lf 7181262891) (lf 7181262891)) (lf 3441023)) (node (node (lf 8560118009301034123428) (lf 8855365006862502707272) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 43435743043599) (lf 74772294172680) (lf 43435743043599) (lf 43435743043599)) (lf 69827377979483) (lf 9297915701458217795608)))) (node (node (node (node (lf 303125) (lf 7600869289869380583448) (lf 303125) (lf 303125)) (node (lf 11068316686594672508964) (lf 9150548947436481200212) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5436416017) (lf 738668408778031118) (lf 5436416017) (lf 5436416017)) (lf 140754468700348)) (node (node (lf 43433863667727) (lf 8043564128240474112028) (lf 43433863667727) (lf 43433863667727)) (node (lf 103366442524836) (lf 88520216494094) (lf 103366442524836) (lf 103366442524836)) (node (lf 16711885013) (lf 129749620391956) (lf 16711885013) (lf 16711885013)) (lf 3326247)) (node (node (lf 1269787) (lf 9371909846634584522782) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 1157533966891794468) (lf 16980091037) (lf 16980091037)) (node (lf 778321) (lf 7305658340891777351716) (lf 778321) (lf 778321)) (lf 3309923)) (node (node (lf 1319071) (lf 9372080995515052818484) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 1157554862176436328) (lf 1646665) (lf 1646665)) (node (lf 1135039063399170220) (lf 1062942977796112426) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 9371783738148436525072))) (node (node (node (lf 2751602697) (lf 8043618169236979400728) (lf 2751602697) (lf 2751602697)) (node (lf 8707709976289488486564) (lf 9372063002007264231514) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 185823505596499) (lf 82468875190292) (lf 185823505596499) (lf 185823505596499)) (lf 2105597)) (node (node (lf 10035389081661512728584) (lf 9371864809538799108124) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 3825655833) (lf 111061479538708) (lf 3825655833) (lf 3825655833)) (node (lf 121510733373595) (lf 129749620506644) (lf 121510733373595) (lf 121510733373595)) (lf 3359035)) (node (node (lf 120407060603019) (lf 8043618178033072422952) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819292335) (lf 1157554857747251238) (lf 12819292335) (lf 12819292335)) (node (lf 1777873) (lf 909817289648930852) (lf 1777873) (lf 1777873)) (lf 3178869)) (node (node (lf 161631833538599) (lf 9298276005921082507318) (lf 161631833538599) (lf 161631833538599)) (node (lf 1663051) (lf 765686706262409224) (lf 1663051) (lf 1663051)) (node (lf 16175177905) (lf 108859436351556) (lf 16175177905) (lf 16175177905)) (lf 6198817661073102192664))) (node (node (node (lf 756688309946753158) (lf 9298086838244058185752) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7010555477762724118670) (lf 141296371138568) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1802453) (lf 747687700647411732) (lf 1802453) (lf 1802453)) (lf 3293455)) (node (node (lf 47830836387863) (lf 8043537107742221467678) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 141297311170582) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 8707601875600417259542) (lf 8389369933) (lf 8389369933)) (lf 3195211)) (node (node (lf 10478164982626875818004) (lf 8855401018067335692328) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564857) (lf 141300532297796) (lf 1564857) (lf 1564857)) (node (lf 132506789159081) (lf 909817292601770020) (lf 132506789159081) (lf 132506789159081)) (lf 3244411)) (node (node (lf 89464347826477860678565896) (lf 9371927876426256826426) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12249052440094493458500) (lf 738665113867026440) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1684415537923153974) (lf 8188231748) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 6346436649659320827928))) (node (node (node (lf 11611119755) (lf 7526983236581629083676) (lf 11611119755) (lf 11611119755)) (node (lf 12282405011) (lf 141296371941384) (lf 12282405011) (lf 12282405011)) (node (lf 118761685827734) (lf 1044926379994693652) (lf 118761685827734) (lf 118761685827734)) (lf 3244315)) (node (node (lf 7896026202252887867526) (lf 7896044219945569435678) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107771) (lf 909815645750247450) (lf 8389107771) (lf 8389107771)) (node (lf 8523604055) (lf 738675005847797786) (lf 8523604055) (lf 8523604055)) (lf 3424597)) (node (node (lf 86441664369572614550798358) (lf 9371864818334892130348) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5704851525) (lf 141300532674630) (lf 5704851525) (lf 5704851525)) (node (lf 62129722466349) (lf 765703204305715238) (lf 62129722466349) (lf 62129722466349)) (lf 7895891089861657165840)) (node (node (lf 8560118009301034107016) (lf 9150548940839411433544) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12322848423588720590862) (lf 74774710091784) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 68727731871803) (lf 7600833261072361553944)))) (node (node (node (node (lf 10134560903) (lf 7379517368183718068248) (lf 10134560903) (lf 10134560903)) (node (lf 11879686315) (lf 8855419057754612645974) (lf 11879686315) (lf 11879686315)) (node (lf 16174948559) (lf 78070829056014) (lf 16174948559) (lf 16174948559)) (lf 69827243728991)) (node (node (lf 113809185431687) (lf 9371765730346996776988) (lf 113809185431687) (lf 113809185431687)) (node (lf 65424767508503) (lf 88521021014036) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711884953) (lf 909835981346619412) (lf 16711884953) (lf 16711884953)) (lf 3195179)) (node (node (lf 50031738740763) (lf 9371927861033094037534) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 1157552658589745188) (lf 4228341791) (lf 4228341791)) (node (lf 729169) (lf 747687705881919524) (lf 729169) (lf 729169)) (lf 3178861)) (node (node (lf 1351717) (lf 9150485880549023481910) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 141303082811500) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114456239) (lf 7453376411968333201450) (lf 17114456239) (lf 17114456239)) (lf 8043735258429244735504))) (node (node (node (lf 40134926016521) (lf 7822320290746845429784) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702699) (lf 9372081028500401651824) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 82471559544852) (lf 46734814781461) (lf 46734814781461)) (lf 3219847)) (node (node (lf 9731956873) (lf 8855419025868775440412) (lf 9731956873) (lf 9731956873)) (node (lf 8120639529) (lf 141302814277652) (lf 8120639529) (lf 8120639529)) (node (lf 122060556427418) (lf 127551536955412) (lf 122060556427418) (lf 122060556427418)) (lf 3473729)) (node (node (lf 120409073901723) (lf 9371783751342576058408) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325167) (lf 93469293445162) (lf 17114325167) (lf 17114325167)) (node (lf 1712289) (lf 90167872880676) (lf 1712289) (lf 1712289)) (lf 3252619)) (node (node (lf 100617059360903) (lf 8855337977568157040698) (lf 100617059360903) (lf 100617059360903)) (node (lf 1486237360290627659) (lf 74772293779464) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727597867061) (lf 1044946171204288580) (lf 68727597867061) (lf 68727597867061)) (lf 6715326495137909162008))) (node (node (node (lf 900812294652559497) (lf 9150548914451132366872) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288670225) (lf 1157516372826439688) (lf 3288670225) (lf 3288670225)) (node (lf 48934106488855) (lf 909817289648668692) (lf 48934106488855) (lf 48934106488855)) (lf 3457297)) (node (node (lf 1252047977422454807) (lf 7379481342685233922078) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 67623924883483) (lf 141297311449110) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980353243) (lf 747680007018823702) (lf 16980353243) (lf 16980353243)) (lf 3342667)) (node (node (lf 14832345243) (lf 9298140890235679752232) (lf 14832345243) (lf 14832345243)) (node (lf 1548473) (lf 141302814277700) (lf 1548473) (lf 1548473)) (node (lf 131957033337000) (lf 90167738777636) (lf 131957033337000) (lf 131957033337000)) (lf 3391869)) (node (node (lf 128104447402149) (lf 9298276008120105762874) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832738507) (lf 747672313121783816) (lf 14832738507) (lf 14832738507)) (node (lf 113643749955258445950812216) (lf 129750560243794) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 6862945483724127797272))) (node (node (node (lf 13758603409) (lf 8043492070646436053020) (lf 13758603409) (lf 13758603409)) (node (lf 1532087) (lf 1157507577135939598) (lf 1532087) (lf 1532087)) (node (lf 5973401685) (lf 93463052107796) (lf 5973401685) (lf 5973401685)) (lf 3440925)) (node (node (lf 13745439023113) (lf 9297996769550045495326) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 1062938033081122842) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 738675009203240986) (lf 8523603999) (lf 8523603999)) (lf 3318163)) (node (node (lf 105014032031887) (lf 9372080991117006307372) (lf 105014032031887) (lf 105014032031887)) (node (lf 1468220762757857351) (lf 141300800831562) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 13429734148749316948012) (lf 91267250290726) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 8043483056850111528976)) (node (node (lf 1342130966965354539) (lf 9372026963314640552008) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 13893198023) (lf 1062924287038291976) (lf 13893198023) (lf 13893198023)) (lf 67627146502203) (lf 6862972505321892069400)))) (node (node (node (node (lf 11208351879) (lf 7896026202248525037592) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 9298239994716249522262) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948553) (lf 78073513410574) (lf 16174948553) (lf 16174948553)) (lf 14093889002893308837950)) (node (node (lf 7600842263877932630150) (lf 7822257242551085383708) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633159703) (lf 141298384551956) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 108859839004692) (lf 52232909840411) (lf 52232909840411)) (lf 3375405)) (node (node (lf 1270064576834289691) (lf 6420241649148895789096) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341879) (lf 90170759004196) (lf 8523341879) (lf 8523341879)) (node (lf 1827037) (lf 7453250307880231714852) (lf 1827037) (lf 1827037)) (lf 3285391)) (node (node (lf 98967590600869) (lf 9371900852629469298742) (lf 98967590600869) (lf 98967590600869)) (node (lf 128107668906183) (lf 8658010228) (lf 128107668906183) (lf 128107668906183)) (node (lf 139654084542638) (lf 909820591405088810) (lf 139654084542638) (lf 139654084542638)) (lf 9372080975723843518480))) (node (node (node (lf 110510650499207) (lf 9150485864056349065240) (lf 110510650499207) (lf 110510650499207)) (node (lf 105015105904807) (lf 88521021857818) (lf 105015105904807) (lf 105015105904807)) (node (lf 64327135043605) (lf 84666958954516) (lf 64327135043605) (lf 64327135043605)) (lf 3416479)) (node (node (lf 1269907) (lf 9372026939125384740892) (lf 1269907) (lf 1269907)) (node (lf 12416639129) (lf 17247944724) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 8188231700) (lf 1810525) (lf 1810525)) (lf 3178821)) (node (node (lf 8043618172539944263826) (lf 7896107275837910876200) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 516153) (lf 93469293559850) (lf 516153) (lf 516153)) (node (lf 66528037642313) (lf 8707755005684329529380) (lf 66528037642313) (lf 66528037642313)) (lf 3424633)) (node (node (lf 100066833784966) (lf 8043708259921224646714) (lf 100066833784966) (lf 100066833784966)) (node (lf 120410416455883) (lf 675614715459846152) (lf 120410416455883) (lf 120410416455883)) (node (lf 1675407239156768820) (lf 127550328815684) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 7600770210677578252312))) (node (node (node (lf 1663115) (lf 9372026936926361485336) (lf 1663115) (lf 1663115)) (node (lf 11879702697) (lf 1157533965012746248) (lf 11879702697) (lf 11879702697)) (node (lf 65426781003799) (lf 90167738400788) (lf 65426781003799) (lf 65426781003799)) (lf 3227927)) (node (node (lf 118209782161559) (lf 6863008537417445982238) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325099) (lf 738678859909857306) (lf 12819325099) (lf 12819325099)) (node (lf 16980353229) (lf 891795194289618966) (lf 16980353229) (lf 16980353229)) (lf 3359055)) (node (node (lf 34636696870935) (lf 9298275998224501112872) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 10805493828) (lf 1515681) (lf 1515681)) (node (lf 7315742795) (lf 1044925281691566116) (lf 7315742795) (lf 7315742795)) (lf 3506557)) (node (node (lf 101716168319113) (lf 8855355999663247949896) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062970472298815690) (lf 765686711228645384) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 140754200232120) (lf 7822176175558769311768))) (node (node (node (lf 112160656195722) (lf 9371657643955939688476) (lf 112160656195722) (lf 112160656195722)) (node (lf 1482805) (lf 1157515273717448718) (lf 1482805) (lf 1482805)) (node (lf 8120901705) (lf 1062942977795899412) (lf 8120901705) (lf 8120901705)) (lf 3490079)) (node (node (lf 84628054252200188107210760) (lf 9150485867354883948574) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 88521021800474) (lf 12685107373) (lf 12685107373)) (node (lf 14967070879) (lf 765696603612069914) (lf 14967070879) (lf 14967070879)) (lf 3473761)) (node (node (lf 8191210140627843104918) (lf 9371783754641110941742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118211393167559) (lf 141300801126474) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104396091597) (lf 8707773021182350671910) (lf 139104396091597) (lf 139104396091597)) (lf 8043492064049366286352)) (node (node (lf 102266259734699) (lf 8855419052257054507084) (lf 102266259734699) (lf 102266259734699)) (node (lf 13893165199) (lf 78069889138702) (lf 13893165199) (lf 13893165199)) (lf 68727732084845) (lf 7822203197156533583896))))))
set_option maxRecDepth 524288 in
private def p23580 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c6298e4b034a09941148dac9c03043c1728dad0f72074416b8c649b5b043c23382e505ae1ee2309c5690832184c2d987c70ada1f2a11fc23f040904160658104964715442f14b2181961d2a4a2c2f312891bd620c848d0dea319a551c153051219dc3a086ac8e2f0b2434446e1821e021c0c7817b021e1b8408a8716953f0bb415582c505920afc46388c9128b0c4c498c9330509212e182826506d11d2e0c981048e2f0d4c043817d066a148427f8509076e200c046884a8deb075c1d646f1831e05ea370c353010e05f419583350a4214241db868b905602343fb4689919a1a1624a81068ce3232c16487b88cc30f9c1bc463b8cf60d2c32286b88c6b2a7454f83688c27137c309461f8fce0fb44a2457d96422c8c1b4457991ae0fb43d945198012315a233caa115460da222cc009001a32521f6c193092a042a1dbc19302150a661f38dac85271b44372423588ba389c1bd41f385f6396a0d4c02f005a057414c81f3028e02a40c680a7035208d404684670af20edc00485630dea0ef417686cf0da618dc31d865d0ea2035c06a82931262396c32485f90ec61894277861e876f00b40a3818d014e00341f683b70792146403f445588b2115428e43ed80121b3c36986370c76197433883ec8af3002400684a5095215e402e8c768af3029c005807d0a2208746ad45118012003463b4467828e0024006800b1c0201f463b821d1a6d0fb608f80d505da0b6449883b38eca1aba14cc29f0dc106a60f9814702ba00b401780ab031a029c004800d00161d2c2638299068e06a40d586890d1618e431d864d0cc2024c06b84e907660fb472741a9805e0574730874b005e00b40ae81a9053e07cc0a380a70012003400584671c9e12a4288851980ba3652288c07d1b2a08741118d6288cf00bc23387170c6a398a233c29905f61d2c0058009031a02a40f9802f005a05740d48e5308ce0ec42bd4467801600240c680a9005e00b40d48e53053e051c0538e4d00ba017c6ce42998e96131c0058009031a02a40f9802f005a05740d48e5305320a4c0a380ab014e003472d893102a6192433a86790de218fc32186b50db6380c315846703561a1434486350c721c5c32680931ca20ecc2be8e4e88cf00bc0ae8e610c561464288802f005a05740d4829f0156029c004800d0016394473186350e2e15e472784671c8a035a233c3e7094a119a731c685035539461d883ce8e97063405481f3005e00b40ae81a9014e39443a58e618126193431c86890355394614c81470012003400581ab0d0e18dc336811f05da24c432486af05b215742b18e4f9c0201f403f8e51043a088c6994e0180ba017c63d474b805e05743a582ed1c9d1d2e0f9802f02ba393c004818d015200bc01681a9126219243b186af05260a6472d82d903520a6414f8e5f0bf238043a54e5f8c4a13cc30f4e4f9c9e047a72ec6250c3d24c633986b31261396e31384d30696054c35a8e598eb219d272bc62b0b5239561a587270e521ada729c2f7041e1a84352863f0c861ad433c89319262380a728cd8f04560f6468f46f5823e19c431d86d307791b8606a86610c761a2c0d646df8eb21c8a255c6e508af1cdc3a743ed8aba115c1f686df0dc2192431f86f90dea147422a84aa88af117422b84ab0a3a1bcc3b286f89c9b393403f4e4f9c0219b2726c3c90af5392e02e821d00f9380e149829906952e7e3b286de83e705740f982d7005e00b411981a9053e002466047318e921c5a28ac2331c0607d20f9c515005e08cc70181f28a2b00bc016815d046606a414c8293053e051c054818d014e0024005820705ee24cc142851502a619d433c863f0c861ad4352834b0426189c314862b0ac202145cf83c90ae61c6431c87310b7d14560ae802d005e08cc0d4829305320bdc005818d015214541a586b50c7e1a8410985611c93384c0d54e478e1214ea722c6610c761a2c0d549338d561ab431f86410d6a19dc1a589318a2a054a0d4c1a901aa24b6345871f0cc117de2538e2a8bd718bc31685eb0bda17cc2fb8a308be318cc3188933125a14fc49845eb8c5e18b42f889cf0bd6276a2f8c5f10bca2732719ce3306f1390e37b86c69c8308cc0fc4e3f802a027271ec007002a07b271dc3e11c0d38b631986311c5918f631e869c9bf337e41bc4e398c7a1a3a71bc68f06fa1b2631e86c88c971d343254e358c6618c42a98555071e070c1bc81ab1c671b1c37b868c9c6318cc31885430a8a26a2717ce2506f938b62a18545143938ae22d8e2986fa389e2178e258d861d3437146d18e6e1b42711c44b133d388621a8e189c2f18cc3178e169c3f114c2174e1d802e001a70dc6f70dd11c36386853a9c3314ec216870d8e1a1b9e38f86e69c2f087c2c44e1587b2161a709c53b0d0e1d343844e11818e2af2707c70d0a7538362af8e049bc337843684e0b807e02e2704c0b7002a016404f4dff80b237fa703cdfd07791b5637b86d49c0b37f41dd4e038d2e380631b8687035537fe01080069bfb379c3684dfb852206ba6fccdeb0d9d37de14f81ac9beb02f400e80069be7016400a80069be301640034def8a760df46f6c7091bd71d343614de98a76378c0fc46998e6e1a626f3c6390e171c2c29d4de58a76378e34c8de18e6e1c2a6efc6971bbb1d343434ddb8c6618b4121859a9bb3103412c85430b51) (q (ReplayFast.packedGroup 6 0xb4054818d010e00247398e710a12110c0be4e7186720cd4198832b06aa0c447384e738f52210c41482ed029a19cc32486af05b617d42f4883b1082135c3074443817e029c015805b10b6110a738c18d118a2514463868b0dc21894176814d0cea18fc35a834b056239b4737c493164539b6426808d1009393e1bf846a8cbb19744214443888601fa590c3bf00fd216e1c080068c2707040f641558882063c0658031005a00bc05480870012003400586f10306147c290852509fe1414284850b0c260484091812502aa216c3f487e30fae17d464a485b860e0da412f894504e2097c34588c7060e23145918933109733042fa85e90c1e216a0aac18d02aa1f4c3f487dd0fae001c312808d09de1f443ea81b7055105560aa86250e2e2c8c4214155831a055412f86f50d1613bc4628007036a0aa20aac15506d1184e0658087031e060c285850509fe149428f84e508820354016802f01560634004861310961e8c3f487e30fc21894263814f0ce619d4324863f0de61bec22a84ad0bea179c3eb87e705fa183a425c6130196021c0c781830a4a1bc4053884b10c3016c03e461388820354016802f0156002430947178c4a18a443046ef800a01f2336c6470e0918de12781d7071a0eaa309c0cb010e063c0c1850b0a0a13fc292851f09ca063430987d30f461fa43f187e105e6053431284c70ce619d4324863f0de61bec22a84ad0bea179c3eb87e70606183a309c087031e060c27f85250de2029c30980bf0c6d1976312863b902e203427788288c6f016c0a14613831e04d403e826505fe0da2220c18f0196021c0158441069e060c29081068baf190439f45bb829e147433a87590df511060c78104853b130422041a98c76053208cc7590d4103560658031005a00bc05480ab031a021c004800d0016043c0ae81a901aa0d3c1ab835f0de20a743d087af05860af416587b50f6e1f2431484ef023219b431b865d01ae056425fc4bf09b213743e287c10883139c22044ef8626184a1a3c1fb0366093a14ec35f019600ac38b417b8c520a24355863f0d6a1cf41a5829d0bad03560d4815d021e00c4016802f015202ac004800d001600ac590817b0f421ebc3dd819101aa0d341a88355068e056426e84e109c61f043de87cb18a606743d882f90992399c3e3841f0a9e16cc2b48e4e888710641e7c3a70a9e166a1a3c0d5069a0574016802b001a00240c680ab0152043c0d48b2102f61e840c887b502b212fc26c84dd09c2138c3e287c10f7a1f2c1a386270b7613bc2f786090eb61d7432086430dde1b6c22184a5079d110623b84250a3a1104376c6fb0eb21bb2277c3110f720464193832d0cda1edc3e68637055a189432e834b01ae1ae423b84ef0e031914380851c9cd30ca473487b8868f132406a831102f600ac0c680ab005a05740d48b21068e0ba43dc8119064e0cb433687b70f9a18dc32e80d708ee13bc2e58e6b8a3a1be432487631cb939a6188832f066e1edc3e68e518c4a184a06ac15d005a00ac005800d015602a4017810f03522c840bd87a103221ebc06a830702b213842718e030f7a1f2c3d882f91ca1399e264856f1c9d399629084009cb70e0401446a38c5e18c431987cb0f921f1c26582f90b6a11ec2b6844504261bbc3a086a29c070c1c132819d1c050356015800b001a00240c680ab015200bc016810f02ba06a4590817b0f5e1e843da80d51cb6398e1858e61834a314a72dc19102b20da427084e304ca1ef43e587b105ea3942729c475090e124c24687c30f921f0415985b90996118a728c4cf0ae2393e10983d30d4e1b7638186dc9c9b0d2c72e8e458d66389e3b2876281ab002400586230c5a18bc31887cd0f961f2417a85b705660a24355863f0d6a0d2c18c831f023203543368e018e9a19726d6c6230c5a18bc31887cd0f961f241918a9f85ea0acc337c5b70cdd05ee015802d021e06a459080cb010e063c0bd817d066a0d3428f850902b21b824a2c7f9011a20d2499c5c70b96215a464cd5b094a3542309c2e9055a0d2c3098284918f20240468850918b1fd4046881a8f5707b401383aa8deb1fcc046880e8dc31e9404687aa8cdf0a241a586138d561d6435a44638c521114376863f0df61cf428e84630bad06a60ae810f019600b401780a9031a021c004800b03520aac1a783570de2184c3d782c3057a1ed43db82f3128a19c417281f1050a1ab4499864106361a8c3d9820f03f61ec2309c357069e0aac16282c9057e2a7c46588c9118e0b9417981f1050a1ab4499864106361a8c462820f03f6230a26dc4930bc1116608f86e503e71cdc33741a9805600b406586e102ba00c4005800d001202ac0178459164206a40548dad069a07cc14780a7031a057406586e116421ebc3dd835506a20d340a3819d010a1ec437a82f70f8213340a986750cf218fc32187230d4a083c10982d70f720cb43e686130c4a14f42a785a90f8d07ce015800b00120634054802d005e1ebc01887bb06aa0d441a683110f6a0bcc70081ef0aa21f2415981f312660a243e585b90c1e136c3e04e01805a1ed41798311028e02a40c680a7001200340058e4b18ee0b5c3dc83270f6e0ab44984dad805600b4370802f028e029c004800d001636b47008c529c072c2c58483689c031ebc0a38e4b051a38026d6c02d005e1ebc0538009001a) (ReplayFast.packedGroup 6 0x1ee404983010c9a0da431c862f0cbe1f2c06b82f50b6e11e40bd44e5856618a40c884ef0f720c041b4862d0c5e1f343e5831f0b8e0bd40ab8e5e86170644318855106d207bc18581a483d71ed40c880cb031a021c0a6857903d611d429484870926123472987c30f921f043e58629056616e414e830f08c61f140ac84c9025604bc32e87bc83d71ed46d6841503220c6c3e181eb097e1f2431484e4897f10542a883ac83d70c6c3e187b50f6e07ac3e4862909de1ee425f8613860210540c88159025204b442d83a483d710542a883ab0702184c0e08265034a07aa2d9c07b0f79139627284bf0a711396159862909ca13ec28387c50f9a171419185b30ce61ee40f4c2e90bea07a2339c19106020c9c1b445b386460acc31482650f6212461788e4c863710541bf83a4820b064408242c5865e06a60d882a88283048c06a8031005a00bc054818d0012050415581a906361f644668883058a0b340b389210922250a18dc2ab05860b24165880d0f761ea42d9883e83530504155812301aa032c016802f01520634004802b063619cc3d787a30112059c04587d10fba19dc0d482f30fa60aec3ea80d30fc21ab624386858a02393a33bc6250b2e1fa2339c35f0b77032c342431b82820aac09180d5005a02a4004800d00160b0c15e82c905960c6c05380870b76392c62945bb86ba0d3c12781d318a50c6e0c6814f0b76022418d87a10f6a12443e445bb8f661e943f988050b67059c248c2f30c5206a20a1c08d01161eca0a0c12301aa032c018802d005e02ac0c68009005605040a187d9119a220c1db816908ea124424b893d1286133431485ba8287050409180d5019600b401780a700560fb43d780890116050c3e842db86520da20a1c00d001200ac06583ed0f5e1f7461f841500b601fc0a1835306aa0ca4197813f0faa13ec26a80d30a72121c3f0414390c2097402d86770b6505060918031005a029c043814305b605043dd80890ff202fc12f805b10c2001c09d834786520d1a0a0c2db0246050402d82e10b6702fc09d431189f614e20a6c311069905060a682db014e0024005814104ca21820a0c5b310c104fe0a08005027d16ce0ce83050ce5107e319841f0b65115627d841506aa0d4c26a83bf0a7210041cf84548d1718cc2d9414d85b602fc0a646778012003433b4311811a022c2bc414d82860b6c09180d5005a02a4004814d06220ca402d813a8623016c0538087027a04ec1968311082a216c27d8b2108010c461888625118d05360a182db0246035401680a700120034005814d00b6097c09d807d0cef0bfc5558aa706d1053602d814d027919ce54d8a9906d1053604380a700fe053432ec41910b613ec142c3bf080105360c686e10dea0bcc0a686770c821ab414282b31cda18c47374637866e0ca4197865c869b1efc04487fc86230c440c686e10dea0d34179814d092619d4736863f056612b635a834a891f14ec6f181f488ab09240f644418d3a1b241bc43cf81a6206a1a6c3550622063437086f505e6053433a863f0d6a0d2c1598b231cd90b6e06a8009001a30fa0aac2330355053e3db80890fe9050e065802b0e95049e093808d0116235a093c8fb01122602091c0d5019600c4016802f015202ac0c6808700120034005802b031e110409382ab069e1bc40c184e509fe1414284850b028604940908123029e1fa43f187e10fae189418c85f502aa0b0415d87e50fa6171417481e98c36055e722834a82ab1fa43f087d50b96324a0a7c52306c20d741a7818d010e0b0c15e82cb0cba1c5c0a780070366093c10185990a9e16cc10f81e8829f063437a88c509de1a2a0a1c0cb010e063c1a781830a16141427f851f09ca0d841ab818d02861e8c3f487e30fc21894263814f0ce619d4324863f0de61bec22a84ad0bce183c3f341438196021c0c7834f0306142c284850509fe148c29086f106ba0aac0c680a705860af40aa81430cba04c409a815682870af4165871705860d741a78143000604c437782db069a24cc40f85c510450d36630821d0c6d0b6e409883109de209a0a1c05b06ba0d3c0a1815780fa0d1c0034155831a231c37086f5118a0bcc18f8930824f11040c780cb006200b4017808700560554198833505b6049c3ec87d1011a1f74284817d0242048c42d8007037600a2093c2db02aa0ce419a833106560d541a8834d062211040c780cb006200b405480ab031a021c004800d001600ac4a2850902fa04840918127079e210c41488170cba20ec31285f502ae1b6429c848f107e171c425448f891e122441b829d10711b662758625082e104c41e8833098618743b186490db21c841e985a90ade14f43f68e71833a07ba1e7c41510b60f3a4a2c2db02aa0d340c789450a3e05e40ac4945805a11040aa8335001600240c680a906561a2c19888c50672231c31284ef0dea00c44a282db06aa063c0658087001a05f40918e71090e124c4998c929ce3231c46280a71646110c73684190b8e1abe630819d0101110e0ab853885b7055419c833506620cac1aa83110882063c06a8031005a00bc054818d0012110c3ec87a30fd21f5c3ea87d10c4a0bb4046814d0fba19cc33a8509082a192431f86af0d6a0d2c15887e505b6124c2fa85e90a721f8c26b87e68887055419c833506560d541a683110882063c06a80cb0062))) (q (ReplayFast.packedGroup 6 0x53e24684dd05960af4161836106ba0d5c0c880d31036202c4118415055a14e44108507104e17140f481431029053604382cb057a0b0c1ae834f055606343da87b70f9218a42778671029a1f0423d85b902f60bc43d8806f868e07ec12781d300de001c0948cee829b021c161835d06ae050e26e819102b204b40948007068e3982097c2bd020e050c0a7834d025e022406987f91002121c18d412f820e050c1a682bd029e0b2c1618361055606343dd87b50f9218a42778671025e1f0423d85b902f60bc43d8814d090e1f0c23184c90b65053620a831b055a1f0c14e87c4825f050c1a684dd091a184a083c19101960b2415f814d025e248c069893f0916041a0a6c2c90322032c344412f832216ea082c141024600c4016802f015202ac0c680a7010e0024006800b0056053408287af0fb202240b3808b0fa21f740f58aab060e0644065867705b61f7c16285210a52121c3f080d3053a1f543f1832f08f20da412e8301025e001c0dbc1b71cb50c0625a83c1077e020216dc307082a064426e848d0a7214043f080d30faa0cbc1b4825d0342314a0f5c0cb0fa607ac311862f0c62187c54f87e483d71f4c3ec8191019619dc0f587df058a11d424384930fc21f9406982b30b721f54231832f09961f9c187836904760aa2162c7df082a0ab418d87e3053a1f820f5c7d9091a1f6420a819109ba14e428087e101a61f541978e6306d2097473041b580b602020a6c1410322048c0658031005a02a4055818d014e021c004800d001600ac082814d0f7602240b3816901161fe441a825f036a0c1c555836903d60cdc194832f08ea14a44218829102e034c41c8485091220dc41f85c7062220ec23c82c5025e001c014c385036600a2162c529060e0ac60c8815883d70c1c12f819106d20cdc194832f108620a440b80d3107214042ef883f0b8e0ac441b847b062220ec0f582ac85630c1c0c884dd0a720564209805b056202020f5c417082620f441981eb0fda0ac60ce8c5283d70bac73341b584be06444068637036a0da4311862f0c62210454f883e836b0c0418788410c4e0b1431d414d8056002c0068009015602a4016803102460504082819101aa032c0c680a7010e07ac18382b102ce05a404582db08ea14842948531090e124c246814d04be0f3c1b4833706520cbc222830b103e216441689330622215422a81b486170cdc197871704be034c18f8827104611542e281b59a1204bc357414d8112032c0c68087029a200440287ff01a618a40a7829d100611e40da42db811605a40b3818d05b62aac1854445903a034c429430b84be0c1c0c880cb06d20cdc1978b2306161a14428881b09ca2132185c3070322097c1b4833706520cbc5918717079e1054156830b063e207c42b8859105a214c42a847b12660c4218fc0d3103a0a74410430b860e064426e815900b60b9e05f814485b705a404480cb031a021c0a6831b1002034c0a7830b0ffe11dc16d86230c5e18c440388050b6a132c28e86ed08890b6e20a82ad10060a743148b2310090ac60c682e7058a1edc158848709260b6a158c2c505621efc34284bf0f6e0b6e16d87c285630b143db825f0af2188c316862f0c6218cc3e687cb0f921f1c279831f0562171c72e87630c921acc390834b0b520be429e8e710f6115e616287b704be0c1c0c88369066e1f3459187c909cb171c64943118c4a13042fa851d0c36389c37c42e7831a029c043814d05ce14842948487092612343e187c90f8218a414e87c508f20c440dac1b5025e0f0425a431188f21f243e187b70b920c4223cc307032204ac0ac4311862204bc32e86ae862312d402f83bf0102067467b42e7882a0c6c3e182e709f61f24314830b0f820a743e282ad06aa1a8c70187b086170c1c0c884dd02b2016c13781b590b6001c0da802885cf1edc18d87c3097e0b6e3e485c919250ab60c8831083d700ac005800d001202ac054802d0062048c0a0810501aa032c0c6808703d6059c0b4808b08f20c2c23a8531090e124c2468579079e0b1412f819109ca207c42b8853055a18a42dc84ef02f620b417382da89cb097c0c880d31046207431482b309ca16e414e836908c62084264845510310f3e0658849058a0f3a2bcc0cb0af10c2e12f80cb0c720c2c20a84fb0d0a0b140c8864d103e215c31484ef105a0c0419483690c5a21642e38abe8c9b034c41184e50c9a18b441385c5157d19360c88369066e0ca441388150b8a07a4410831189b20c42272c2b30c520b9c187834b104a1ad42db863f0d560a22185c25f03220b1440d82ad0c9a0c2c426862909de20ac18083690c5e1394427464d866e0ca44288e51105518e6065880f0d0a15e640880d3058a202a27dc631164511e604480cb031a021c0a687f308f211d42438493091a200440287ff0c520acc2dc829d08c6200c26487fb00e201ec32e81a5092304ac6774479882a02240b48167031a12fc402862905660c6c40080d3029e124423c862f100e139617a866e88f3064423c85388923136426e8803053a1ffa23cc2b30c5213ec2838803101217140f487f70ce6099424887ea83d30acc31481e883d700ac005800d001202ac054802d0062048c0a08105019606343da81eb0462097c73481a90f6e11e418587c888f305040c88123005a02a40c68009001618a415984ef09ca) (q (ReplayFast.packedGroup 6 0x18fc3508167131206744b7856d05f2084a0b3c62d00ea0134422804b0f2a18c4502862f140e16dc0b340758c5a18c4502862f140e14c429580750b6a112c4fe4075832e18c43168a050c5e281c29a853106ce0d941b082890f2a02e402c8075115e020c26982fb033a2624159848b01860d72245c189154501d629a836506ce02e40438197020a18b43178a070c66280431185310a560d841ad807512de09542b682f9148a299c109869f0d4a1924321867d0eba043455d81590c1a211407b810f0a1a2b540b6817512050a26295836706b6029c144819d010a020423bc05b02b10a26316853106ce0d844c4835d02cf18c43168a05056618bc50382f5032e14ac1b3835b0906059c06188af02b2016c14482878c7e1aac14342898c6218b450282b30c5e281c17a86331402096c0c686230d6a1cf41a585db0a7a11dc0948007137a048418b890282cf18c43168a0509060acc3178a0705ea18cc500841104b606340cb86230a4a0d9c1aa82890d5618fc32986630d6a02c407e834b010e032c0b38183120511de29a853106ca0d8402287aa88eb009c0f644638c6618c42aa44558c6618c40eb8554888b1c1c29d44158a7637841dc43cf8cea1d6433143c18c861c9a1aec10d10890d361b2835b00ba08ba1a3c6330c622e4458d81e10ab50c7e52f8a5b0722299218dc03d000d0c4600f800686170d941b08e3c860f065c14743018c6618c40ce855a8557191c3494071860e01c20f4c1e1034105ae298836706c204240a18135817a001a03dc0bd1c3901c6317862d136618c44d8899f0b6a18cc4d68071133214fc0f4836106b605ac4cd8b970ada259c03c807b0f12225c09a82b705660aac495416b8ad60dac5ad407183d218b431889b10c6626b431789b300e2266c2b58307133e16d45cb407183d205ac03882bf801a2d6a0b5c071005618b431989ad0c5e26cc29a85310a5615b415f896700f21e241d6807b0a7a225c71181358c5e18b44d982fb09a618cc4d6841104b6063431889b10c460d9c2da847b0bb61cf439f863f0c8219d432a86fd02a202c428e810f02c6021c01788e480e314d429883010a7a0eb43168633135a18c44d883010a8224ac31789b30c460c2c026804b104e1e240c5841100e2266c2b580b50cb2191439585a680e318b431989ad0c6226c418085411256012c3c4804d104e011418d830b0c5a18cc4d684110c6226c4241818b0a560d9c1ad80b50ca6195432b863f0c82190c33a86650d6e1bfc07f816b112e01c409a815882d7032c317862d1366188c292836706aa134c17d851d02a20d2c0b5810f02fe2392180c2bf060e0c0215fc62d0c6226c4298836706c20ae418d82be860318b431889b1133e11ec31789b30b6a18cc4d683110ad6266c2b689670c46176c39f86410caa01e43c4825b00f21e240c68300862307a43168631136218cc4d6862f1366188c533830b06221c94320873f06360c1c4cf85b508f6176a18dc2b7057224ac0268826862318b431989ad0c461692185c25904b624ac0258788860f14c429584508603104405a41e98c5a18c44d885310a5607a423d8e2285e312a45bb42e984b610442d542db85ea18320f4c6330c5e161c2c4862d05d207a403d889683d307a42b4862d0c6226c431989ad0c5e26cc311853106ce0d8426982fb0c1a0b6c3ab8349056e0ae431f892b104e1c8c08685ab009a10344cc42e98c5a18c44d8862f136614c429585b51c450b6e17d84d30bb6183439e82c58eb21d5a15fc10d104d0ab637b86c085570a744c141e98c6618bc2c4862d0c6626b431889b10a8224ac1b0835b03d20a760ce828e83d7191c33541e98c5a18c44d8862f1366260c2db8b890a6214ac2238b5d133e06de21b8abc833f06740f3417b957e175455b414f817e0b920a6c53b0d7e1d2438341438a620d9c1b08109002e04320a0c05b026b02fc003412f8d1e1b241bd412d86ca0d540138021049d048e0308006820f081c24741058c6618bc2c340d5865604d40c040ab8a9a178a054c0a905de0bac44540a9910e0be4453406f88320e92018c62d0b3500be1aa8525030100a6018802d005e02a4055818d010e0024006800b005603540918141020a0aac1b0810700521ebc3ec808902ce05a404587d10fba19dc03787df058a11d424384930fc21f94069829d0faa1f8c15d87d30b72118c26487db00f601c40cf84910cb901be20a83610322032c26e848d0a720ab428385010fc61fa43f080d30faa0b0415d87e50fa617140f487d7036e04a40964029820e0aac065818d010e0b0c15e82cb025e05340b38169011601bc40b8835101a20fc0698629107218ec0148129025a20dc23d85b902f60bd442084e3028504b626e8142825304b4094800682870d5c158406f85960af416182ab0196050c0a7806f0d5a111440f881110ae11ec2dc817b05e21fc40f582e903f620b20f5c2cb10ae0af440f835d069e093c0e9859710b2171c69b406f85960af4161835d069e0aac407881b109a211c314847b0b7213bc0bd882b05e201bc3f7414f88a6034c222881b1016208c23d85b908c618a4264831f1032165c03d8071104e19740d285c5025633da0a1c2cb057a0b0c1ae8357019612340a781eb0d0a207c40888570c5213bc0a1882c83d70b2c15e82c306ba0d5c407881b109a18a427781431055) (ReplayFast.packedGroup 6 0x18bc31689fb081a00ac3188a3908fe032c0c582b901fe19ac35e86cd073a188c33487030e8a176c298852b08761922020c62f0c5a0d9c29283550306247430f88630082197c56940418c5a18bc30f88630c6618c42ad81e1008a18bc31685310a560d841ad828f131e010455e80c70c910116316862f0c3e218c292835506ce060c48e865f158d0106317862d0a4a0d541b38183123a0a0c32f8a94807718bc3168631147200e431183670a6214941aa804513f6103429f847f0216006c00b8183123a11dc5b48ad30cbe218c01d80410f3e258c12d82b70b521c9c3948743063e176232fc62f0c5a14c42928664863f119432f410b807218bc3168631147201144fd853f06ce14d4298836506c202e43cf831f004a042c43180350c76299218fc31f08ef011431d431f8c5a18bc022831f13f501160e6838108ee07341c080390c5a18bc338879f0822096c0c686311472188c1b385310a4a0d540158017008a010c0c1896310c624742a082b7090616a439387290cce199407f46598e061962338c3670a6a0d94705466f84b610440584169830605a448e4665819e197e2388a248cbb18b4317886306ce14c4295835b01fa0564329c8c10c9b0314324c4491429191e29a85310745122e317862d06ce14d42988365075a122c4fd879f063e008405c4641956e00445ab463f856e0ae44b1804d10c518e631986310a6a149420083810aa5082e1058b168c6f1c0c33d4095812a22f4454811710fd025604a88f90226273a2d2c2310b3d13963238680879f18cc317858885eb39542d54143807218c431689d90a8224da04ac1150222245a038c2d703ed00f60358006807318bc3168633146e18c451a814310be062c24182b9007a26341e78095079e18b43198071123600e40a1885f031614ac1b3835b02b2043c02d812905ea001c4ea875502560c5c3248a2b0cfa13b40b742f58c5e18b43198a370c6228d401e898d0b6e0bd401c862300b604a400389d5025628ac26285ef0c11054e0c584d30186054a1e7c6330c5a050c42f80711236033c51080cb041f14c4292846c807b18b43198071123600e40a1885f0c6e083c00380bd04de00f456b420f8c5a18cc295836706b6016402d805f02b218e445f417b82f62af2090c18b0b4903f605d80ad80b6001a04bc7410cc901c60388039000e14941b38355017a02fc0bf4095917e134c0618153079e03f2038c36700b2139201fc52b06ce0d6c0908158807b033403840398c5a18cc0a1885f007200f404a80970b3d00f631686310c6628d429a836706ca02e400b801b003200fc01e84910ab618fc56940398c6618c401c80ad008a154c319862d015a00641b28355002a1e740158039008a27dc207836103ce083c17cc24f0061083e0cb862d0c66050c42f818b0c5e28dc0f8821d12e60be4129820f016a1a843ac8652806318cc01840ad807218cc1b28361015a18ec0f681b3006118ee31986310aa502b631686330286217c3ce8039015a11de298853507490736319862d0b3102b600180010c6618b4318852506ce0d941b08355004a0084013818303da246c31d85531442216c0678a0b011629da01cc62d0c661e7400180010286217c0c5895d0066095c3268039039a190432a80b5015a10140438a0b10b611da0e6c257006618b43188633146a0ae4241818b0a6a14c4332869101fe032c32e83ab0a7a07340d3863e8cbb000c00086330c5a14941b3835510b600845058a4b0306022c48d464d8286006c02b86330c6214d42988555074519160c58101016a190e33287410ca918fe319862d0a6214941b0835508e20aa451080d100e118ee319862d0a6a0d9c1b2838500360e0c50580b913ee1e7401a808b149511de31686330a6a0d941b380b90f3a14c420783a513ed050e0a1861f017a18cc316800700b2016c02f8477117e18dc31cc62d0c660d9c017891b0a56149457d8113097228aa31bc62d0c6618bc51b8631146a14c429585b50896284223bc52b06ce0d6c23b461f86ce0d8429881088c271c0c33444bf87222d8422d8b548623019418843778c6618b4125859a82a70bec0a942db8b6e0b6a18fc377063e2d3c1ca8b56892318cc31684910a7e12fa248c6330c5a12444fb45e38a3a19943a086fc8b77190c32b45b38eca19f22d2c101079e054a2bcc74d0e6913be0ea81a289cb016c01744dd80da001a1bbc31f07320dda264cb6d170e116c5cc44bf8a8a2572249cb6107962dfa248c541128d122e317862d0c6228e43198a370a6a14c41d689fb0a7e00d4532437787262da201cc6330c62156c3168a3510be25744fb8545007229921aec6330c6214d4298834d874a154a03ac075020a18b43198a010c5e281c1ae856d12de0d343188a050a6214ac1b0835b051e05ac2258989108a27f42db8e1086bb041403a8b19001e2aea159c6330c62076c2aa42898c8e196a143c37702cf37b429d40758c6218b45028633140201d44a48541020a18bc5038167050e2e3c2ff8b94850f18c431980750aa9059e318862d140a18cc5008075129215042aa8b9080eb065c3168631140a18bc50386331402188c03a89e508fe103429f816712de06744c485b705ea0acc2ed82870e79059e12a856d05f2084c2d586df0d4101d60cb862d0c5e281c3198a0100ea00ac0258795031a096c20880b50ca6)))) (q (q (ReplayFast.packedGroup 6 0x1a02225c5310a56112c318836506c20d6c1aa8b2d16562cc431f86348d4309b40d2469f853e2b3c2fb8ac48d3b2ca414f8acc8d0b18c431689930d0a27c2349c45b1719124659a829f15b90fae31884911c5a0faa344cb69172a2bd42fb8b828d0b171c2e589ee8d0312444f78541127d0bc634082f115e51a0625384a315e119f6318862d007228bc2a089588cf72e942ea8ba28cef18cc3178039145217a44e44675893610ba338c1fb0b1119ae23d853a8cd3157429d46679c6606ba1d4c62f0c5a0ea41cd89c70bce2712332c45b1bdd197e59585f715c519762528e2a8cb70b8c25c46578ac612a41de43a98c5e18b41d489c28ca7379c3a7464d894e11da324c6330c6227cc513854512a5187e2a089b88be716a430f8b708b5317cc2d446478c6618c450e85c7134518fe21c85d5141d18ee298852b08960d9c1b081090a4a11a45b88b8b157e2b645d0843908ba241c4ce80cd10a5187e5b3845f159917ce22d8465159d124631984908bdb08c46f445a587c216922ecc4130c6618c41ce85e90be227442a289b6873b18cc318862f073916a65c5845d15b1163e721837c8923253c71689ec882718c431680390922104c2a189f88ab717f4255842e8a2f1d34371842e89e3295c0048634899b1174217448f87c217da245c69d0bfa1ac43a9447b8bda17cc01d44778e1a10ba230c6330c62118471889950a82265a231c5651bd111863198631124e24a429f8922887b14d4298843b80f60eaa211c9a3124a15044d244199296253429f893a882718c4316849112c1102671b81ae87d714fc4a843a9943217a450d43a78e2214ea1ceca3312b615144fa439b8bea17bc01d4347820e162218fc3cb15d10c061e58b62856f08cc24742858b0e0f2420a42838aba3922135c08b011a236a12cc4a90ac638120bdc53b1bda0de20b5c1270f2105660c480c5056a0402097c42304d602e2095c3a70a5e0ea2094c4130509043620c84d50a71031e31585a880ef0bec305403f803a026a01dc03b00b2021c317862d00720d9c295835b00ee00ac00a80b7000e1e7c097818d04b6104405988c10ca20564094803f02561d9408789db123a28c433e831709da05c203bc62f0c5a00ec02c8077025e230203bc36106b618b431785310a56114450a8631147205ac2dc898f06ce043443180c70076016429a8159017e001c010848b074a27ec180831f12ee1e7c03b83ea82d718b4317836706c214c408688630a56114450a803b06b629ac55e80c501ee230456b8159003a03f2097c62f0c5a14c42958451142a04bc062816b10c504be317862d0a6214ac1ce4049825e06b2020c241040900ee01d804104b201241d080c68217017400340c78c5e18b41b385310a560d841ad828f021a042c228898f10c6031c55e404984b200ec317862d0c6228e401c85310a560d941b0835b051e05ec4c7854112c607bc026804908a2218c063c0c71429096601d862f0c5a18c451c803913f614fc31d817b97222c5c317862d06c20d6c141416995162a242ea8a8c808b0adc0e7403b832e0104317862d0c6228e401c863306ce14d41b2803b0f3e02e40b489fb0a7e0d1c2a9804482d318bc3168631147200e41d0804b008a258c2a08b908077096401580390822096c0c6804106ea18bc3168631147202d432d86570d7a1ca438286cd0cce00ec4fd853f08fe0e6a01dc02b008200ec317862d0c6228e401c862306ce14c4295852506aa0e842288a1508f605ec0228a8b17222d742a0843d12c6147402688630cba0ae40b480fe808b18bc3168631147214c42958451142a05ec21c804516a90966317862d0a6214ac12c839d957a11445558a15086a2ad212cc62f0c5a0d9c1b08531021a218c01d852b04b2194a18fc62d0c5e0d9c1b08531021a218c3188a39007200d41ce8a6b008a293a020c62f0c5a0c7c460853506ca0d9c02080b908121e7a1cec4830822096c0c6853f006a02d41ce865b0d7a1b32204c62d0c5e0d9c1b08531021a218c29a852b074a11444fd8a15006a0314527431f807609661b3852b06b605040ac40418c5e18b43188a39007214d429880410a7a14fc1d189fa809318bc316863102f628e2020c62f0c5a18c451c80410c7e010412c831f009218b4317843b0e4e1ca43a186311472188c2048963009a078443184830216176a21dc0390c4616a2204c1c308c50fae316862f140e00e431982070ade163c5cb8b5b008a2aea090c0c5099a0482024c02b0c5e18b43188a39007214c429585170a261044204879f140e012c024807900ee258c431897711820adc17b864d02410c7e323804085072adc1478283131d096601c862f0c5a096412d896300961e7a020c02b0c5e18b43188a390072188c4fd840d08fe0104431863b17222adc022839d0d961c0c39585a91bb2096c4b180470f3d0116317862d0a6214ac21f864880830104065862f0c5a18c451c89fb08fe00ac319862303160ae407f86690e061d142ed80450ab60784085c62f0c5a18c451c85310a560d841ad828f08a2263c2dc8a14808b18bc31686311472188c15c89fb08fe00ac02080cb031603fc33487030e8a176401c840d0cd61af4366839b0e0a0d9c29a852506aa2a24022851d02160fac230891d141a28940718181080201a470e410b8c5e18b4298852509e211a451240458072) (q (ReplayFast.packedGroup 6 0x644221470f887210aa34fc4a50d3d1c260078c868e0f174c2aa4705853e036a381c63d03e91bfe3798d0d0022313a37ec29f035d1bee336834a8df308cc0d746f782ce0dea37ac3cb08291bce009800f18cd1bc63788bc3001a3432378c01300162f4a377c01118711ba611981f48dc30e541bd46db832a01f2363c5d50b811a16342853a8d870dec35ece2508551aee1f084148d730f2c21a83728d6f116c22f8cc88d5f105c35746b3886a10e462946b19a6a10dc62f46af84d21a2a356cd2d00223152354c02707191a9634083bd08a60f841c6469f877a0a4c3404693849606f2348c23103e91a3e1f083888ba3175472385790ba11a2621a842a8d0f1c043b546859c3610aa341c70d0d01173630a85cc8d031294217467f87ce0df2323c5a708fb0f0431d412188fa048230fc02f0dc11876017861e82b311f40ac45db8c8e00e203bc62700ed0b6e31482da815718c405541898c52176a0a8c18902a1186e312861a831b189430e40af831a02ba05ac18d016902c60c680b08b5718ac2d541018316040207dc18b01f503fe0c580fe8c13189c304460d8c4e1832305c6270c15169e31585a68cdf1af4354466d8e0619fa335c7290db519a639486a48ccf1c7c399465f8e6e1c62327c74d0e2519263a4872e8a771c3c29d451d8e0a147231dc6ff0a39188637d851c8c231be428e434b8d720d2a0c3c6b7069505b60c3816c82df061c0b74171830e05c2059c18d016505ce0c3817289b718c426d448d831a19ba174c62b05d101be246806e81ab063c06a40b9832a02e20c1c18f030505fe0c7817e8c1f159c1dd4109832604222f0c6310bc1177e31885de8bbb18c42ee417d831e05f20c0c18f030117c631686208bd718bc30845d98c5e183a0cfc05d033d04be0ca812e88f3136423c45cf80d60f1a2dcc02f1675145e3a08690897f0d2c28e866d0d75112e359834a887b0d2c35e86ba88770ffc010838c884f016405b8080881302dc04d436788b60d9a1aec3cb1c190ace159835c8753114c23b404180c601021b3c4a31c5109de22e8dee833f088c101419b80c60292094c01701f904161c88372805f18b43198ddb020a00bc2cc83e105c62cd459485310a4a11a4595868106fa0ea4361849b0a2d041631686330b36091c01785350b321494200806b04620f84318853105c602fc10181050aaa38d40e18b7116e62dbc5b3846903561a3434786870dee1ac43a686e90e221cec341812904fa0a440cd86690992385c5878013169d066e31783a90ba2126c21385b90b6a262a094c1c3040e09fc0ce819b161d041629a862d0c661664292859b048e1004035802f05c6080c05f82311bb618c4317810516e22da45b98b6f0baa04a414881af0d1e1ac4388873b0a76173c23d85e513ad04a65b48b710a621494234836506c209f4094843d033e18fa094cb710a62149423486310be61a744d241058c5a18cc2cc83e10b3608c408282910812199c25f86a2820b14c4292862d0c6616642cd8535048e1004035846904ee10f40828b63174a2e5434983910d09041631686330b32166c12385350a4a1004035802f05c60f841188277087a041435184bf06f21b0c363874d0dee1c2434681ab0386176433585f0820b14c4292862d0c6616641f0859b046211a41be86c30d8e1d3437b87090d1a04140e181aa820b14d431686330b3214942cd8247080201ac01782e30a620ea409481050d5e10ec1f54277805e0b8c05f8ddb0c5a18cc2cc83e10b3608c429a8525048e1004035836706aa060c2f9814506fa04a436181050e9a1c2413b86af172909de2f9837d0d8e1bdc34681ab0a6214942348e2d04ee18ea211c6f70c9d0d36232837c84ef0de433386c309220a7c3a68ad50e1219a2017c5350c5a18cc2cc85250b36091c200806b06ce00bc11883e11bb618c4298869f089609dc03d834c84ef376c31686330b320f842cd823106ce091c017869f089614d4292840100d614ac25b842304ee2e2c5d28afd094e01ec5c98b330a6a14c41b2836103da0eac53781c90c9109de118844b0a621494234868904ee197c59442778522149429584b7046206bc346868f0dee1ac436386e90e221bbc34982770bd614ea344c5350a620d941b080f3002e07b41d586890c7f1ab4209444b8a621494234852b096e17cc2258b8b174a2b6457e815d0c7d1a7e5428a7b150e2a442fb8a8c889717cc1b08355055214c4292846b0d3e112c32fc65f16691a7e5768acd0d3a0574470444b88121a7c2484423817a17cc6ed836106aa0aa431686330b320f842cd8231048e14c4292846b06ce00bc21181c30c76112c0d5868d0dee1b1c37486ef86fa2d9c5b98aed0ddb129c2174423817a17cc298852508d6376c13d836106aa0aa42958525096e0ea45d28b950922108a370cb3b16860e4459c46df8036001a36cc019000d1b362ea85d08d9723fc0458792883318cc20c86cb0a8a15044f346cb8c6618c4504854313d11ab635683ea8d93009400346c18e3e1ce235fcb0500262c9a35ac71f0ea11abe3348b8e8d5b172c230463f894e242a20cc6330c62106230fc63f1691108e3198631084517c6318861f0be11aae0e18e488d272dcc3498ba48d031a0459946a396d22e4c22d8b828c9318c432489550a7e2502340cb2908b62caa31fcb4108b62cea1f5c63107d6) (ReplayFast.packedGroup 6 0x2772248c55f1c8e14ec6f582ad06f62d9c35c8b4e88eb062c01c847508ff0a142644475805e0a145a285670dee2db21cec56f0ae227d21cbc6330c5e277c2b689e2863f116c34243018ade19da143c39d1271062e33e818a841f2ac40088b50831700e40c541e78b8a0a1a0c5c02f167a0a145bd856102f62d9201cc301071e00e423f8285173a2e042af81e70d7618cc316818a83cf0e3c0f383e1070e0e24012820e83cf0e3c01c839708fe11d43678ddd03ce0e2c00d802714e61c7c59a41e780720c7c1c7847f080e11d436986e7171a14ac29284b31702114c0f386811601079e1428b9d0a4a0d5405f806705c605141ff81831bb603940f34475850a2e745c0855f07710e5e23f8285173a2e042af8475004a0e5a23fc285024a2e7223acba50a62149423684910833009c1c5440d843a06820f3c53d0c6618c4317836506c226bc4d484610ada079c10e8964880f14f406f8418872f1aec1c4436b864a063218fc0390cf50c0601c853d0f6d09563dd8b6e83170e24096859e81bf0d941b080de82df0e9c29d863d0daa1692092c3011701037e1c4801b08e900e614286330a6a14ac29282550072037c2f3812507be12cc4ff412581be095401c85e70c6618c40928397144d049606f836b0ae2095401c85e70c6614ac292835b06aa049408784b90cee25c417281fb006104961b582550072049430b8492824b0dac06f818b063e11fc20386010c4618840928e5902dd0c7e52083cb1485062e18f8af082df14ac292825506d600e406f85e70c02180c259863302a222da092c36b01be180423f8623080e18442d982550072179c31985310a5614942598677024a124c48886190b8a05bc50b80cb08d9037e1b5855d04aa18cc318862f146611fc22287310ae6101c319862f0a5614942598a2909860bc4087803909d618c451986230a62124c30c85c70b8a26ac50f846d0196037c072885d1232062c0b784e50a390e6620081cc86d7095414286330c5e2dec1b583971452128c5c343978a561494259436b850a2dec2b18255007217a42f3836b168a0e5c2a287f0872f18cc318852b0a4a289c32d89d086d717a42b186330c5a1ef41d383e10c7a1cca12ac36b071e150c3f7856b050a1c0c5a28a450ac61034311853b0daa1fcc26787d504aa169c39587f516da2d6c1cc839714ce1c0400d849d0d1d1fd614287f48fe7158c29d86d5074e18f43fb47038ada17fc3ea8b468ad71fcc2b585630e051fce2b187f1850a00c46ed82311c922cba3f7c36b0a7e0a14318862f0a6a14ac1a387ef0fe615bc3f847f78ac618cc31683b90c1e0f841cd87338e66167a3f9c53f0fe60daa3fac39116b51fc61ef8a028fdf18c4317853d12ea1fc43f747f3850a18c4317852b0a4a2e1c25984a314591fbe14287ef0faa2d123f8c5630a7a1fc438bc7170af51fc61e5862f0c6225d43f78b390fab158c1d3870b0c7a1b443ea85a48fdf0d941b0821d0fe11696319862d03ea16941de43cf8c9211121cec19d045d0dae29f82850c6218bc29a852b16f615745a883df073a280c1b58e0f0cce16f45be439d850a2dec2ff8b7c838f071c0d54347871e18c4317839d0a8614fc4af414d829a0dca142c347050a00c411886330c5e07341f083cf0b0e081c1e48223169619c62b386708f632d8c0088ac08e07105433ec3e103990d1e3d88b81050b0a142b28031046218cc31783468ce31c0c1dc41438fde050c1cd867c850b0a1401886330c5e19c40cf82848fe3376c0f347ef8c6618c431787ef0736179c4e989d70a8224d23f7c62f0cee1fb42a089570bd224ba3f6c6310c5e28b42f489ca829f0d6c1aa814e850b18cc316859907c21ec459e85630c6618bc14247eb86f216e23e0c7c10b4d1af635e837c8fd318cc316836506aa093c1fe85988fcf0e440bd47e582ba024a3f1c6330c5a0fdc2cc448b891607e23f0c4350d091f7e21a84288fbb088c02e820081c303840bf47db858a1882091c0bf02451cde39b85488fb3128c21747d7894611da3eac39b03ed1f4e585800b14b506de3e981b717111f4e21a843f15691f4617182048f9b004c39747cb804e07923e4ce470c9e15223e3cdf907711f061e087688f7f07543d947bd8bce381a3ddc5d516e11ede5b98b6307222e523dac05f07b20f0a3d9c01903791ec6319862f1c290c2e001801f0615072e0e58a65038e295a0e5c1c503962cb2160c2c10bc11ebe03280068f57009c0e047a9866a06023d2c38f0aad1e8e5e9879d8012319a3cac45b06f91e4e0088c2481eb03d402a479195a62b441b44789858a12b2083c233020d1d96182825d06d11d8e0ea81a08eb335d43abc01118d9170e21a85c28eab17542df41078d56041a3a9c41b0d15041e08381a08ea314b429b8191032a0f7c03f474f886a31ca3a6c1e103451d26608801117f91d160ad80da8e870f9c1dc470588be1c123a0c45b06f51cfe20b83888e7b075c0de415782ae063239dc4a50e1614ec3688e1b0d491ce66b8801118d11cde1c7845307151c0e38186d6881310246004735801e3262347c68f07791cce11881f88e5f1cbc006800918a51cbe5e2801117551ca616085de8e4f34c4392c01118b11c86009800f19151c7e0e481ac83c7078c2ef4719801e31b238bc7310889163e1f3858e8e27004c38447119a0e10e461f4443827a))) (q (ReplayFast.packedGroup 6 0x14942988469039a0ff4318862f01e605a45468a8708b6288a079c5250a6200c43f18469005e18cc316859b0fd208c40e683e101260de41be815b068e16a40d981b1017a03ca1adc031039a0f843f18b690d460df2142c7b106aa11ec01881cd07c21f8c1428b6d08fe37ba1aac6330c5a166c1188031039a0f843f1802f0f620a1431883550aa60e3c1ad8b4516da159422081f886b71ec42ae86330c620d542a9838f0c5a166c1188e470e1637ac34c81f9006207341f087e30fd50d5601881cd07c21f8c3d883550aba0d6c2dc8e471bd6187c1bc435b86aa1ec42ae86330c5a13221aac6330c5a166c118802f0f620a142318b44861701240a843018936173a17cc54312290bc608988a6857f25f44bf85e712f500be01887e3005d02661f08098855310e470c420b915a240408889ba806300c41058ac0841f219c469811511a1082e018801116c507de04580890ce1079605b80508397117c342414f82a21234024c5bb0cf100e6251812c806318c431980310aa601241d080390fa600c401c86310c66154c02483a10f9900e60a7803108aa072c01c80490062083c1e586330c62154c1c783a10ac614ec156800d06e629ac21a8a62807318c431980310aaa070c2a98049041e158c317862d16ba2c9c2ff803b1c8e39246ee8231035a167c2e585c70071072e5b0800d009200c431986310aa60e84537414f8062012414286330c62154c1d082bf14cd05361e5814c828707240d540df8022119a01cc37f144500c601c820f0ac60a140188b450286037a018c039041e158c0a78b4109460124018820f025a0f2c59c412d8e161b4470786e7025a0ed20a7c20f0ac6050c06f820e828700c402e8007017e0bc206fc6330c5a38ec2cc40398c82083c06f84a303e2126c1cd80390ac61c2c72386990da2193c0fb814f0286070c2a381cb0ade1fda0e5c285170d053e018835b06aa053a06fc52b0a4a12cc10785631c0a083c2b1828501be2e1c107804900621c2c29d86d11c3605be1de812d87c2387c1c640df8ac6037c0b782cf0601037e385807588ae1a640fb85710bf5012603a8049041e00bc5a185671bca01d4024820f005e2d0c2b38dfd041e01d4017804916862e5406f87f681ef0b5c0fc4049873203dc03a802f041e01245a1820b0faa2e52024c02f06b60d94142822f0092069c31986310a6a14ac1b0855503ca0f7c21340f78c6618c429a85310aaa154c0f083a4809318c431980f70aaa0d941b0835b06aa012429a8525039a0ddc20040f7839a01d459680750a6a1494200803104960704107802f1686159c5b483e106ca0d841ad835501be0ee43678deb054e2e4c1a6879081bf0a145c7812d041d0266118867080931afc0f084f0806318cc318836506c20d6c1aa80310092026401780750afa0c2c5a140998092009c0108a810a6a0d9400d80b90a4a0d5401281830c6618c41b082a9166602641c283830aa6037c5968039080e104c23085c70d950266024802706c20d5401282a90c6618c407b85550396026207bc02706c2008400d836503da18e40e640498c6618c407b8553039618cc31880f70aa60e3c2aa81c3006200bc2dc8399003a2b245a48465053e012207bc03101ee00bc03a8b4281ef03dc0e5c381039903de01285310a4a11b41b28361034e006c0f680210a4a0d540128183041e0a141c383e101ee2e3c2af86f516ad03de1b08355034e0aa401c83eb0c7e118456c8a6f01a607244664099965a18fc5994031813200c40f881ca806307c41ad8365050a03dc1178207041e009c00f845500ea2da45448b8f07ce00c41188671025b0f2c5ab40f7825a03dc17c81a081ef04b4013807501ee18cc318820b0617155417cc1b3006104b60f8812d03970d941aa82f8825b03dc1078567000218cc31885310a4a007c010801d002a01d40e581a1061604b42a9838f08e20edc37b836106aa0aa42ed82850c5e2db434e856d134d0ede5378009157d072e319863106ca0d8410581e50aa904b600e80210be503de07b8099806202640e640f781ee06840f886330c5a0d941b08399004e04b400d81ed0c72167a07bc1f10c6618c407b81cb073229fc013812d003611d45828a550aaa08cc58b81c9123d072e319863106ca0d8400f8021002a01d40f28555162d03de31986310a620d941b0835b06aa151400f8021003a005403a83b703ca15540e5879114ca1f3c07b8ab68a8b07c431986310a6a14941b283550732009c012812d003611d40c180b90aaa072c4618781123e02240058a4a873314d429283988a87273408888ba89cb17fc32985fa85cf019c17344c98bda166a24ec5610e15053e172814f0159124e15380e8892318c43178a030ada25b223bc4a5085911d61b2836100361f2a105c28504162e3a223c15b046202921cec45f08ed034647788df01a21ee21cbc5e711f10a1e0358202836f017c003418b845e01f2092c3e702f501d60c58475007214f414286310a6a14c429583df074606dc0928b5d079601d44f085c51741049629a852b050a0f7c298853d074600bc14383cb072e2ce42af870b02de1a640fb839b024906de01c84750a6a14ac14283df036e062a1cbc6330c5e0e72143c2850c6618c4317836506b6277c4f189e1072e16dc2a0896b050e261a0dbc5310a6a14f41d1852b088e12445ae83cb036e) (q (ReplayFast.packedGroup 6 0x236c488862d0b2a164c47e8905012a103c27985eb031a0afc34342d98aa204443108195031e1dfc17681e70a6606141a586590c4623f416c82cb12250b662a88111031e079c0ca877f030a1884176834b0cb2188c47e862d1222112c1d9843d0ec20d6429685eb0aa20bb408880af031e06441ac8363057e245403b86090b6e15b446e820f033a08bc0f882d88c5b14dc1b1854f0d15188e01a840f016918860c7862b0c52244430089128aa306441ac852d0aa217ac45d460580560eaa2a8c18f032221dc18b81e705de154445c82b90906189c0c881950eee063c43b80af0a4e061429b836306a62e6c2f8809509ee181429e868b116e096c0ab4605831e064443b84f70c4e06543bb81850c4222dc12d8411087a12fc3a38605031118860c7819110ee13dc31381950eee06140c687670ed61db42eb843d03120944302888f0e02165420288b08aa3079c299835f0bc202bc0c881950eee063c43b862114e200d401988ab0aa22212310c195032618843118551009d188e0ca819300a1188600a8017151e057456d461f80ae00cc538461d8a4e0d4c2f840af8a4e0d4c2f880ae8c33063c0c88117022a17bc43e4617832a063c3bc825b11e5180e0c7819111ea044c45242f1831e064417845e5832a063c3bc8411080a23cc2c888ea8b8f063c0c881930f4e044c3dc44fb9172044448942bf8222134c48a41e7831e06440c987c502221eb2057c52d06b217ac0ca818f030a064429b83630326025431285c70b7223c43c589cd114220bc27b84d303ce096c12b8251139224bc15f868b0a9a153c2ca89cb136a26fc2418035081e022c31d85bb015d079e0c888a10a5a0d642f589cd09a60bec0c788f109ee0c940c9882f032a1e2c31281850a6e0d8c301834b087a1db43a38e5d09f62724345853d03ce272c2a589b5081e120425f41e78322228429683590bd6273426985e5031e23c427b8193105e06543c58625030a171424189c30e02062420784050bfe26d40f389bf06fe2daa27dc185087a1cb40c9882f032a1e2c299835f082213ec25f853d090617844e54603831e23c427b8193105e06543c586250a660d7c0c282b5057224bc4e58601139210442f0853d0aa2031c4da872b09021c02300c53706c6153434545f3816616ec0c345db819a0abc37d81728b8f063c0c885f50bd20be22dcc18f0322179c178c2f111ed16a622d870e83170d8c1ac8191032a062a2d2c6b30d61167e1c886f68afb004c1e945718a0a05fa163c2c70bc115be1c683eb0711116637684a708b115ae17182868a17142c2f84555848e08122a4c437085912ae21684ab0bf5151e0ca819100fd03b607480ed004a11a22a2c1c30ab105ee1c9817a8a7306540c78e3e87f306540c7802107f202721cdc0bf073514d60ca818f0322000c03f83bf013914c62ff871685870b0c15d81be814708ac0d240a181420004051452b8742006c1c4452597f6057461c44fb84b6104406344738572120c07f8643016511be239852108dd06c615e825f036207b2114c4a70859089611282290075107e20f873f0d1513c600f869289bf0ff41e144c988ba10aa210c4210171125e1ec822b0101124e0ea80190e7a068c3b1802f837e0cbc15d802e890f11541c6848708d907ee10a81fa83fb075c00081a103fa1cf20fdc21b03ae07ec0dd832703460aec01d4491843a11d220bc4170b2a080410a821f0d150c3626f830c88f701ac23381a50342080c17e847a861b0c342f583030405098e2cc85a104c61a2a1f5c4f907d511c628287a888c30874206846108e2069223fc00108eb080c10081a1034a119c17e847488e30bf4238447b850e080423ac32908e3097c01d4467834a0b0c0d0446383be068a230c21d081a0b0c0d24455804e0e22221c1d50825110600f824b0381104e0d0830503450ede0eb81a086e701ac1e142c9859203a2120c5d506e615220c1c4a3076d01060318241003e060c020440783b61eca1f5c48702190ede1de8293852610ba0c0c027037a06041024183837a06061008327057a099206ac24305fe060419580d50306080401181c1037a0a8c132418184860bfc1b482050662060217fc5090a1616820c0c0670301099613282ff00750e660ca819300320e621dac18f0326124a1cdc18f03220b8c09d439983aa013a1c2c195031e090404d438388ba38a21c0c195031e064c424876f01161f0a184c5890b160c241bbc4df0bb10dce721871486d3090c102800103810d96282817c86c3166c2d086af037904de19584ff026e05fa1adc4890bc10b2e16584fa86ab134c1628e590232182c0a882d704210396051809f0a0a0394198806102fd0c3618685850bd503c624b810881db03b400180f0868f090c3ee42b38b5a1672142c3dd04ab16b42c5421980be0f5c1e1402f805e1d920e6c02f08850436017810c82d300bc33940f3805e14e201dc02f06d100c610c8200805f00c40e6802f00761f8c2dc87b106aa0e6c1f08b410c3a38a201dc02f006218cc316859b0fd200ec3f182b2807700c43f187b106aa11ec0e683e100762dbc5c48665174100ee01887e3050a1ec41aa847b07360b3c319862d0b3608c40e686310c5e17fc01d8e470e1637ac34c835b01e6095451987ed03ea15bc1df8207092103ce01887e30f620d5423d82851c8e37ac1ad864b0bfe) (ReplayFast.packedGroup 6 0x29e402c803714a2005429c8099013500de57281f714f215840ca818f01f2183c36786d71bd6377431e81f5046202bc04d803f0042007c5618aeb15c20de41be803701a606b207ccae50ac2053c0fb8a3f09da15ec2bb84c501f1053e38d871d0daa18f41dc80af03e903e60c281910326104424686510b7616cc31d816d02e203e419e8317029e1e9a024c18f032204fc0228ae7009200345284049831e064409f804515ee0e5c1b1835909ea14fc039822f15ca15840c4835300560e64570815114f2093c04486e90d2a1cc42bd857704b6104405a8049111e25ec17784d3061501260c78191027e011457b839715ca15841b1835909ea08bc1cc8ae10a7e01cc0a88a790dd21a54398857b005606242a8804882a30654299853703260fe400a81e5009e07841d1404995c22b942b0819106c60d4c53c824f011239044468695098e1cc42bd857705f6096c2088151009202d227ac195032213d22a8c5ef031e064409f8afe8a7f01140c78191027e0e5c0c48ae50a8e016402f8a7903ee2bba1ddc191032a392a1cbc191032a063c09f80451c960e5a149c293077514c62518e04872f0e5c56f45178aba14c227ac05f00f90ece02f83c6872f004c573431d846619c20c6c18d0bde17a448b418d872e23c20c4c18f032204fc0228aff15ee031c0c78191027e011457f852d06b217ac2938353122a23dc2fa85f1123902be1188195031e0f8405740c78bfe2be2057c0a1011a29e2022c53306be06540c7818503220d642968193015e01140c48117022a1e843b9831d10f218ac12d84110766187404a83190bd6063443e87691c4e13141e08611018e120c29e85e110f50ece0c880450312045408b818f06b214b41d982ef0bd621f21d9c189008a045c08a818f032213ac04a84e910e2165c434831503261e842738875060e21ec15c81950ee60c7443c841104b618ac29981850a6e395c1a5853d0a7e1964436837f075600ac05a431d808a062408a8117031e064418e84eb09d202542c88870863b01140c48117022a0c7427a818f03220ecc43e82ef098a189c057853306be0614380875f0c12145c2ef887a8a2f063c0c885330a5a16d42288872863b063c0c981910f421204241886d063a21ea27ac189031e011408b811503220ecc43e82ef0c4e06543b981930f4202bc0c2850f080a103c438886d0b22165418e809510d221ec18c82510572055a0c4c045015e06540c7818503220d6429685c7031221ac3bc8551060e180c15c84f50a1e104420288f311d616442ca85eb012a2354178832304a20bec0ab44f5808a171c1838603090615440c78191031221ac26381950ef202bc0c2861d012a13ac380851d0ed60a2427a818d0682188c23988e7006618b446544f5808a171c1838603090606140c78191031221ac26385510c3a0254275851d032a1de430b802d08e70a2405a4321831e0dfc1fb88e70a7e2de218ec53706c6152c3454189832a064402281130eea0624451841104b6063c19080950c4a0c7427685c7015e14cc1af818506b214b40c687690ed60f04063853d0bd60bc42628701090617843014189831e064419080950c4a0c740ca804502261dd427685c7015e14dc1b181930d1614f41d9818d05e21d9c3b5876d098a2e6c2eb81890c0618042a5861f110106260ca81910eea061415c848303121c043038405087a2274128859511190c860ca8191008a044c3ba80af031e0c8445185930b2222340508089151d0c86022832109ea06540c881130eea2234044841104b618ac27685c7030a120c239851d051200b40594321808a06540c881130eea13b42e38597113a022c239832109eb0c1c301432189060c82239c19106b214b426285eb114d0c860ca81910eea104412d862b0a66061429b87010c2214743958b9f0512031c1f780b30a7a14fc1ba802b0756226218ec1950322011408987750b8e063c1a0832502c2057c190831d012a223444985930896228c3018411005a11ca022c18f032201144788517139213d42a1c325064202542c9897a89eb064402288a1031e23c428b89c90766150c17d84d3032620bc18389cb09060ae42a881950f1602bc0c284f5012a13dc0c6876b0eda1c0421e840504a215b64df859512f513d60ca878b031e23c40c285930b2225ec4df825109ea101425f436b89ee0daa28bc193008a20bc18389cb0aa2064445081950f16063c478818506b214b428b816584b60ae417d856d02ca058c1a58659091915b617d84d30822096c24182b9097e14740b08289091915460578a488a83063c478831d0896264228bc5eb0a8513ce32c8622808b063c0f38551022201142418913060f14cc1af85de85b3063c189844b11c501160c78551022206543bf82ed03ce02bc1af818503220d6416c88cf0066095c15a84f3012a15b4488862b0822188418988e30896244c2a08645016a030c32a88dd0a2e0c1c0224621856a095c019834b0be7196405a456d832a063c3bf81850b22164c48280a111b610141358315147a17ca279c1e7056a06540c781110efe095c01982ed030a189418c843d06961db432c80b50a1e063216cc18f0aa204440f382d9055e0ae44718913089714cc39442d9831e064416c83190c3a02521d9c3590a5a17aa16cc551022218840ca818f0efe02bc0c2819106b214b416c825104b6))))) (q (q (q (ReplayFast.packedGroup 6 0x6242c188ad099e0d142b48663058a04fc305410182ba058c2f180fe819f06440ca877704ae2214129888903261eb41af8363005600d4455854f045607ba037c2c700dd022e01680fe80df04040c880b1032a1ddc03780cf011602ca067c19303221eb40ca802d0eed022e0c880b1114205c41778627031e21dc18b81930f5a14cc1af81850cb204441a5406f816206440c78877032a1ddc04588b10112223c022806f012a04fc08088a1006e15a42ca836b0f820622037c191031e02c443b81950eee0524458806f0112165c447406f816206440a488b102e2046426588b3031e0114267820b0a1a22841778627020221dc18b81930f5a06543bb81850bb62254225814f0572061c1a585bb0cda02cc0b9802b006a033c45588b506fe01ba0a4c191016205c408c818f0a1a22841778627020221dc18b81930f5a06543bb81850116176c44a844b029e0ae40a4411982e2046409fc52706a6063c0c8804502e202c445085e90be2025208cc191016222841778627031e21dc18b81930f5a00dc2b4853306be06143058761087a044615c85df029d04060c880b11142063c43b831703261eb40ca8777008a00dc2b48533030a146c289840b0822101410581891162160c2bf8171015204043058761087a0ad415782b9110a22540a7854d05810406022818f032217a4060c591012902c602280370ad2063c09f81e70222054c0b2814b067e0b5416c814f090602c40b882bf00ee1d6c04b81190182040208cc045027e04440c781950efe079c0a98165029600dc2b482d501620afc0b880770ebe13cc47e875d07820c5446d831311c600ac01988cf036214f42a782e9031102c6022813f03ce04440a9816502960b640a78483031e064418c8095062a236c18988e305a206543bf82ed006e15a40c285930312104408c820f0b0a2404268818d0e56196436e870101620f441f48597120906360ca818f0efe104405741198822084435381190cb21c8c05a85ab005600cc29e81b1119d05960ca818f008a04fc0888037032218ac3138189122a15fc2c0808482a706540c78045027e04443bf825104b6236c0c48593032a063c022813f02221dfc12d8189006e0644129820f0b020afc0b881e70ad20d7c1ac818d00ee1d7c115863702a60a3c46e414b808a04fc0f3814b09060c1c0a7414b831e011409f811103ce052c15782b911c6112c0a7414b832a063c022813f02221dfc17681e7006e15a42998185032214dc0c3843d095a0d2c334866b07821d8430984f311fa05941798213097e0afc268814b041604042bf802b03120eb429e82f48427011409f8111031e06543bf82ed006e15a428685a70312084c0b8860b031a16442c9826b1209084e0c78045027e044417680370ad206442c0857f041e24042be821285e7061409f82ed095a05940c385bb032a063c022811101621dfa0b2c195031e011409f81110efe0bb401b85690322102c208820b031215fc2c1817106aa083a0a4c1870b7602c209fc193105e0d0c0a78629032a1e2c0c788f1008a06141ac852d027e27240b2830a827f063c47880450322150c1a1814f0c5204fc17c8149032a00dc2b4818503220e5c21e82f30ec202142bf817109a618321cbc193105e0d0c0a784830c520be40a481950f16063c4788045006e15a40c2819104a609444b4897b058e160c2c9817113760254269860d081613dc3ed4343827e0be40a481950f16064c41780370ad214cc1af81850a82291c2f0853d05ea2724055854b125e015c0198a68827f064c41782b9029e0ad449783490a660d7c1ac852d015627242ec813f02e10be61ac852d05f20c2e2ec89cc85f30be40a785b513820bee299852d08a10be60ca878b05f225a4129813f1392189c0a48193105e14cc1af81850bc21504055854b125e26d415a84f306950be60ca878b0a660d7c1ac82c702e20bcc12b825b125e2724055814f0b6e0a744c242f3858e05c40ca878b031e23c401b813f1392160c4dd840b05e616ec0588089011615b2179c037058e05c40c9882f06be0d6433c8153130a08ac147413f8c4e05240ca878b032620bc0c788f1008a00dc2b4853306be06140b2814f0bc2150429e82e90e5a10f4157844b027d0b1e1ac852d0bb10526022803706860d1417b82f302920bec4b48985139a16044e482f9032a1e2c2088193105e00dc2b48533016a191432c84830e56053c2d5853d058d0be60ca878b032600b441742f584b6104417a41f7832206543bb88a1008a00dc129825b111216040c441e5882211f41744189831e064445b81111221053e022814f139505c6022818f03220be20b6c21f03fd053e0c7819109f504fe022818f0322264446f8113112501160c78191027e011207cc0630aa9034e2d6859a818f0ff41e340af84b6169a04cc25b0822191a024c05f07b20f12022cae700222a5a01bc359006e01140c78191027e065429685eb15fe012430e80990bde179c3c740998f1a17d43cf4049808a063c0c8813f15fe14b41ac85eb006e2bdc0ca80c70f3500de022818f032204fc1cb8189006e0f2457b8ae50ac206540c88085040e01fc02c8a79011207d434c849c806f063c0c8813f008a2bdc1cb8ae50ac206240ca8037040e01f402c805f14f22bbc0458414806f01140c78191027e0e5c572818915ee06540248aef03ee) (q (ReplayFast.packedGroup 6 0x6543b98629006e15a40c2808b067a0c54434808d006621f4305875f0e0210442c98878806700dc02b8629008a01bc0168115022e063c0c981910f42120c045833d011a00cc33782d1068206543b98569030a084404b820e811b063c0c883590a5a13142ec887c8117063c0c8804500ae01bc01681150326045c3d08483032a1dcc31480370ad2022c396808d041e0bac12980330a261314261887d10de15fc2d3887880671d842b4818f030a064428e860b006621f2046c191032a063c3b98185011a1474205841110de160c43c408d831e064404c408b80ae0114037802d022a063c0c98191022e1e8415c81950ee618a401b8185011a083c0458099898a130c43e858510dd022e0228191031e01bc0168117030a015c3148115032a1dcc0c987a1057202341078483006e15a4045887d012f160404c8878811b0bac129843c8117015c022806f005a04540c781930322045c3d082b9090606543b98629006e15a40c282ef0c1610f43af825b04a61c0443c820f0816160c437407780ae0114037802d022a063c0c98191022e1e8415c8483032a1dcc31480370ad206142fa84eb063201dc43e84c505de182c3af87610e0210f4205841104a621bc43c8583041d01de016831900de13ac2fa8057008a04540c781930322045c3d082b9032a1dcc3148037030a01dc261886f0afe161443c820f04b60bac0ab4077806e0114037802d022a045c019831909d617d402b818f032606443d082b9090618a40c286110a3a389c0f5861b0b8a21d40c7819303221e840ca87730a66149c23680cb011500ce0c88195031e1dcc205841110de15fc43c402d808a01bc01680770226064426082fb113d00b60ca819100de011403b81130eea00cc451841104b613b402b85c70572120c31481850a3a0a240168101016500ce0c8806f008a01dc08984ed00ae171c2418629006e061406780331102023428e870105121d7c0548097110d02a606781910ad20d7c1ac858105e20b6c14e8890812f06540c887750a6614dc12980b5005600d444c854f07590236037804500ee044c0c881950eea015c2e382b90c5200dc0c7840b080a226c44e8583110e16441298095064a02ac0464033806e01140378113019e06540c8877509da015c2e382b9090618a40c781850162102c202889b113a15fc17880330bce0302019c113032206543ba81850b8e13b406780b10816226c2bf82f10b0602a401982570ad20234305815f0eb6025c07f40cf8322131426182f10afe226a058c03304ae040428e8289016502360ca81910eea15a40c285130816226c2c1857f01520bc421e87610c1501de0c781950ef2011401b8191011a185c1298251041e23542c188e90816164c03b408d80de063c0c8886b098e06543bc8057008a171c15c8629006e15a40c2808d012a02ac03b840b0822101447488f311d6160c2bf8595041e0bc446a82f70c160c8c3c44077808a01bc0c78191012a02ac275886b098e015c2e384830c5200dc2b4818506b214b4380875f00ed02ae1ac852d0bb216e2046c06f031e064443584c7032a1de402b80450b8e120c31480370ad20614055808d0a7a16b40f288f2811b063c0ca87790a66061429b80b111e616442f2859311d6184428e88d5173e0a24239808d07de188c01583750756239a058c569030a0262055c18f008a01bc2e38057006e15a4287849f09d2139c47588ef01561644479818f032a1de42998537064202bc395872d09e611cc30288e68157063c28785690a7a02ac2d585ad11e502ae0c784a1032221ac263856906b214b439182c500ef01dc2ec82f080af01bc02280370ad214cc1af8195031e064c02b8113022a1de43dc88f501620b2c2f080ab11ce14f44798617023102c6037804500ae044c0c78115119601140378057022a064c0c781130f7206543bc803304ae23d4299835f0bc202c405a818f032a1de429981930f7200cc2968655012e056422888ec8163104420788f30a96239a02bc06f008a00dc2b4853306be06540c880cf0bc202c408885c70eea03ec02b8411081e228c2a5889880af06540c88775110200cc12b8057016503ee0ca81910eea22040198257056a063c435835f0a66178429e8569030a0d640ae81610b5a228c31582e905ea1cac3968613055603ec0e7819705020a3c4484057832a06443ba88810066095c0c7886b09da0d7c29985e10a7a061429681930cb20a2439585ab1146152c02b88991476120428e84c108a2227a088c35f0a6601bc2f0853d008a00dc0c78191022e219408885ad10f104460c781930322011403781170f4206543b9803304ae00dc2b4841102220ba2058c04500de033c1af85330bc214f401b856901620b2c0a481950322171c3ba88a3027e22620a4c35f0a6601bc2f0853d008a00dc2b48195031e06440c981170ee61e8443c886d027f096c08cc41105d200d4088c5f30e55033e0c781910c06045c43d40b18a660d7c0c880b101562292058c06f008a14cc1af818f0322045c055887a80df0114299835f032a064405888a10eee01bc12b825b110a062406780ab029d033e01b80b100de01140c888a1032a1ddc12d8189019e095c4428251111e0d240c7887703261eb41af83530906044407f80cb019a06a444a4111816201bc0fb8171032206543bb8253111200dc02288a104b6) (ReplayFast.packedGroup 6 0x3002192c45f000a10ac3718ddd0dfa08c413d82048337004454e80050026124462740e586e23812046c011011a004c05f80bd0072038c0cd8c5d18c2308c63180e50a4a117c0cf82cf08b1066e002819b000a2ae4248419b870a087c0c4408d8336023405f8003000a0c940e5c01118f5066e008808d033632142b18c830592072a1ddc15d08b1023605f8003000a0c9403783c1011a09ec0a48011194e32ac21a83ba811b000c04683c1817e0f0413980130022028c07243c180720044623408380920f64115808301450d5625286eb0dae1a920cdc003000a02f405f827b064a01bc14e814906aa066c66e8ced0777129c1dd435582920a740028003017e0c94037827b00220d54191833f094a0eee16b89c0877302f461843b58b5a155a1d6c1c30f49052e0068bcc81bb088c1ec858a8097012c2d68130811b159c39d4055811a052c0f080dd00a90a1611182848757351c2b18d5a873715942b38dd4872f057408f438b977a158c5da4385800a087c23a437f8ac6128c710436b98ea158c6354039802600e21aac0bd184d0d2e3988574869302f461a4345817a30921a1c0bf18750d0605f8c4a84bb0e6412e4335802231aa087c24301e100e601c810f0022000c002833501762a5c0ac410f821e000c0028324866b000c0028334867f02f461b433587ee05641c685270a6611b2192c3f706690c1e1188e48833702f40cd412d817a30b201cc307025a0c9400883cb0abe000c01c80bf18990cbe05f8c3c864b0044178412d865e0c1c001812d000a0c942ae85610656367a192c33f0022329c21a832519550cfe0088c7b000a2abc2484339843a0692197c32f075e004419f433583520e32197c01101ca0044183800318ae04b62af812c85870574382412d879604b2046c1e107420154046855884bb110c3df81d50ec606fc0d1825d065e0b0c01d402f8e7a075c0d1802f03410c1e19c856106820c1c19a43418672157c2b08011000a315c6cd8b7509210cfe00180051532056462b433980220ce219ec00d176d0ce61638339000600145598158867332841e58e05095232ca183c003000a0c1c0ac43358006001458a81588657124410e818882630ffc125859c81c7038c0984307860e2cfa192c4a70bfe0b5c2554323817a02fc610419b817e3312071c00307fe091c21d80e303350c860088c5086030044638413182620c0218cc01118f903ce1ed80f2862f10fc63e43159c261be2189c2070d2107be05f8c4081cb02fc61c404b88760ffc125844109e2012c0f780e4809710ec1ff824b088213c4072804b071104b6252812c8263000c07c824707fe04c40cd418d878e06341e2430b865e093a183c003000a0eec0ac4305801a294a17dc3c705f60f0a180c003000a0ffc07c843b048e0294195857084cf000c00283fd04cd0bee1df845507d61aa217cc0bd18510bde21c842c85eb003c65142f3801e30a2178c0bf18850bbe0078c8885d700245f642e988ba1a02173c43508ed0b6e2ae8caa85b3004462b42d5817a33320bfc50902fd07de00981f6853b10dc21a829c85a3079c71284c8859b157427242c9886e0b22165c43909910b2621a8c80858f02fc62242c599de003c61f420f800a083c1e342c189fa12da15fcc91001e34d215cc0130022317a15ac00d00222eda157c5610aca359207ac1c301e90aae2ae853a8547003c68d428983820af40de426785120f1a0f7c26703dd0a7605e8c32851f129c2ae8e18851303e41238137014907be0de81c1057a07ba143c7351a790a060078c2e84d7004c670425b8026322212bc43917d9094e007800b1769085e0058013042d0426084804e841f000c002820e84a30044659420f816e083c27f809c842f003c5d8420f80060014107421388ba38bc2644211846237ea107c0b71c120274105c33502fd07de0088c2283d7117434141e788ba0dea045c08b181d079612181c0822f045c60781cf801e2ffa084c74b021212540294081890a112203ec07d0102138415840f387ba03ca0e6c4530d5106c61c784530831046602f811901e60fc41e141a9878e0f0c27c84d5096d06361fa811880ab000c1d080548313064436d41878aca11120c2c23b0375060618282fd050d05ce2ff85fa810711e40414171864e00ea08cc3d50231059601182a3059206fa0b1c019037d058627f817c82bf081c167828682b30fdc1e3856f0785055e02f83f307aa0f0a0a9c37d029f0f8433a83c68297006c1d0838a8293113c294844c828f128c2b18e18827f0f84180411987ae03ca08bc013011504560a382070105044e10b8237040104462b3810680eb158403a41018aca122a07fc05b039903ee194846081e306043d540d5800a14d2067c21f08fd030e02f84968083010422040c180c60e1205ac0bd076902ce0c780d48163090c2d040af85c60b9a055c5670771019e03387d0815301941fc40998672142a04bc39909250256033839a811b0b34078408b80222fea03bc979111e030c401406f897a147c25d405789ae1762022c25d049d00de18185d8806708ac0d0402d831e064401b8569008a01bc0168115022e01dc04a80570066143428784e910e20b1c43e82ef0c161d741e08191032a063c3b98591015e21e202bc3590a5a176430c4033831e06440228077012a015c037802d022a064c08b87a10906))) (q (ReplayFast.packedGroup 6 0x2d4022845b032a06440058e4b1639011605a803906f61b143738044816b064c0c780bd0a660dd4293846901d6005c536845b0e821b1437386ed14e1027601c8095032a06440058e4b15bd01160ca81910dda002c7258b1e8073027402283a3016a02741af835906c60d4c01c8b03001e18d201cc09d00722c1c0078aa08073027407380bd007200b40c78193000203a402c83ad05220b3c2b3822e81cf01141bc409d808a037c0c4804501be02f401c802d031e064c00086a101d1011601c802d031e06441ac8353017a0114000813d05c9011602f8134807306540c782350072007403283fd013900e60c9818f017a011422980eb004a0004073803916be116c5a640e780722d4a022c36306a602d41278235017a14cc2938195031e064429b819301da017c03f800700f600e41df802501ce2cdc5928a8314b20e941c08233008a00d43c2422f845e390201cc1950322062401c807e8783017c2a343b980122a9a1d6ca75001e29f21d1caaf001e2c421cfc00f14a501460ca819300a105ae0b58aa68717005c07543798322037c36d41bb83ae06ea1b8c6e9045f377c37c4051802e014206fc22f01be08ac02d8750860b2a9c0048a58846b149c29684b281bf037c093422f8a4e14b425c80fe824f2c240078aa68227149c0c781910a5a12cc09e40e58072087406fc013046901ce29b852d04460f7a022c195031e049a01cc20700e60114115822f02d61d440898039000e005c00d837101be00441828a93155a039434d40df86be0d641b1835301bd00e629981950a6e064c001808d00a2013c5c281e100720e8a1b8c011156503fe01685330a4e063c1ac853706a603fa182c35f06b20d8c1a98ab914ea18d42b086e8845f01141cc816b801a00445264127824e05ac3c1808f0ef505ae0ca818f02d50116022835906c608bc1ec8370808b081c1e485270a6e14b41d783df0456088c2c18073008a0c140098b07161a0de453e840107ce19c4118859c86f306540c7801f0496026a18ec5330a4e063c1ac85370a5a0d4c259802d01ff09ec07f82e4860b009c003808d00262c52022c52d0a6e0ebc1ef8583044608ac10383c906a60c14022859d07c2004c5818b07063a29f2182c52d0a6e0ebc03983df04560de429c801306090de61e485370a5a0ebc1ef822b044601cc10383e106f208c43388013160d0de61ff83e1079206540c7809b002a004c5838a53161a159c1c987c686e3004c588416f9c361b54001816e86df00543d7434983a60a2c0d142bb834609940d2423980ca0292095c019004e04aa0ecc1d904721eca122c023048907760ee81a082e30aec0b843458b5e0c22071c06301c6001a122c2a7037d08de122823686870d0c1a284a5094e36f21a2cdc7095236d21a1cd0b1a06128c6804341868233e467a84a319e50d0646484a9094e351a11fc06b05be08fa19fc06b04010c5e18b806e865f0cac6ba8d770872319a195c32b0e9e31b2195c43f086e360a18bc4b709aa0dca18ac1d1062905fe04d817f013d0c5610a81a0857f10d418b42b982ba024212ec5610629046602d8118831b006412e415185720afa089c05f02a101c62b2807081ef159407b40c180ba044a020c041003e030205ac0230169046608c84b1031904361cf810c8233063425781188647009c12e42f180223192105c01b016e016421d83ff013a3824282820a85a3017c0ac42c3848606f214ec4170b3508de11b803a84d309a420f428f87ee0e320b1c1db02c5099e02e832a846b004454c4213801a2f3a0f7c437086a329a0f5c5ad0aa5020e0028082835737ac6ee8379075a06aa0f3c4350d8505ce29d8e4308b60dec1b78684823f068c0d281d3044903d622d842a81cb390c70d81e706de132206cc55d02e5023605f80d9002207bc07a801101b207ac046845d023e08d4655856701c9047e06c801101ea31ec642856301c90236046811f193d03d600880d9017e03d40f7cc4d065e159404681ef064606b622e828f0d0903d60d6801103d6117410980f5046a099a147ce471bd60dbc0f34267886a32fa11ac5650c9903d610981ad03d6004406c80f51909084e0f581ad00220b4426483910726386c109853b002615842b28c63196e32f45de81e10065084e0f581ad04260f8400880d9190a0a3c3da8c7e83d7004406c80bd184e0cfc2b284a7053a38620d6c01101b202f40468c9f1856047e63c82d7094e15940468003000a1c2c0f98699001a047c07b8bb302b6057411884088337066c6e985671b31066e2b285631b2d039625280e51c31036606c812d800609e40f240f5894e06b206cc011011a066c0f580d9193a0d041a48cc11952117413340d9817a023406c8c2b06460cfc096845b04cd036605f808d053e117c07a82f1189a07bc25180d9035b0dbc11a40f588be0a7c046834305860366001842b0d0a0b44371838f072638046ee838b01b203d40d64343993e325c133c6ed0ac61c320f5cc6906860d141b581eb18d5066e008808d017e066c1338c9d06820d24660845d094e1bb41c182350dce0f841c88e0f0b9e0dcc65a855d09aa12dc65d84fd064b16b42cc4267817a02341338c2b06460cfc22d86ed0bee1b9c1f08e0f0aba1ed41dc4267817e0c9421a8c49011a099c161c43506de08d42538cbe84cf117c05e8c9f0dda1b8c1338e010586) (q (ReplayFast.packedGroup 6 0x319a117c15517a5044e1648bfe8203074c06640d1842a2efc0048c2880870fdc02f83c70936033400d80cf04321ed40f880c500ca05840d484b7070e13f411b85a10b3216c411881910616093c1a7832900860854089856501a2302c6618ce906a2335416b81010b9608ba068c0d1181a342467e8bc108be0a7c014878681a30b5c15a80d108be057460e41139ba2342c60f8ceb1af6117c089435199d60ad466141c999aa2efc0e48ce2856b129c2b282d70dda156c37286150d32168411880f6818b017c06242698a9e09a2147c28f1bae15946d0428f8aba15846d240c5818e006c15a80c4846f13f411b41f987ee05ac20d81f882d70fdc2ce859902d6063a012c025019907e60fc8262818b0fdc06283b283f3063c2f8859d06a21d4a062c3f7051e031400d81f8851f0fdc02f83c283a7006c10a416b87ee05ac27e828f00020f1a0a1c233028506c60e881d3007506260c481b10ba10cde1e5857a8667116c33f433185ba00ea091c021024500c6018803a864f0e4c0f3418b88b619320a6c3e706cd044e0ae81128277157c0a6413780c20292050c3d9026901e60358039026a0ff407c8247026e080403c80a08133026409d814509b2062a18ec01118c10c6e0018005018d0c3e16b82cc860b003c639417d86ca05f4284838c85fb15942b38dbc85a30b4407b42fb80122f8a172c49b00710b4631e8354859300245d342bf801e324a15ec009191d0aee0078c948563003c63b42998baa1cdc366429386323632070c33101c1043621a810c8343086c0d0425f8ac614c2071c02101c5012e00f804a81d702fc12f40bb817603aa06ac09d01a9022615e808884c30ffc13040b3808202ca13ac0bd00460a9c077416b8a0205aa132c437063d01960328021018d030e10381e88107017c01980830636030a043c19f010e1f7204fc79319a9018e1238063040201e404f426180420e2211bc523046d097e171827c82ff005402c80b702fd08fe011802e84771894735423787f6098a0e2cc0f038a2e9a08fcd211a4e10d468d4119823e04646d14235879e1b1a026c01b083201340df410f8ac6043a0dac56307ce043a042c24906c20ccc0e04055810a16340da8054817304bc05c841d0b15044e14f8112842b00340088215175e099c3e642258f6a0f6411580c307fa04bc2c54215856a00440068bb9086a2ef45dd8565028e0c7c3f08bb51766114c22f828f004a2ea20fdc2b503f32f9c0048c8a81db0cdc1a4823b00760a3407641af8a5e399207fc2fd01fd068610a803b065a0cdc10240dd8fba03742ca87b4831317543e44045843e01141018201034a119c12f8188833b0f3c2e041958532305a0c9c2a70f5506461308420831f0cdc2f84089864e02220c5c4fd0965010e02183ec83130bf4194803a80ff01fc10d8315047e0d2401d418382ce1d020b8c5fd03f2185411885a082d7140c2cc415999a2004c67441398ace3882093c5a51a62355c21f8c58823f0afc6c6843918ed04661648d9081d700740ba80ea822706bc49680da81ab035401e410185ae040202ac4e3061e0ac2029c01b03d2078402a84dd0742006c029410f8946381a086c3e70d7900b6016823681ff00b40b840fb805a0aea079c02d021903c6016811881db00b408f40e5805a03ca017c02d005d037e016810e81ab00b41c240cf805a0bea066c02d05a1031e0168158818b00b42b740a9805a089204ec02d019d025601681fa811300b41324087805a03ea03fc02d08f501de01680f0807700b401d40738ac6128c149404f8e0a111c37e403980ca031a01ac567077900b601a807f005a039427a4037806e162201ac02d013a017418e402d832a0644093802d093603fa016cb5300fe00b401a8039009e02540ca819110c20624573805901d9013e03980de806b14dc296807f005a0f7c29384b500b6044c0ca8191027221840cf80de805b017c0168a83006a021c003403581aa00d401cc191031e21dc0c987c50a6614b45538449018a242201ac3b914b2064c0ca8003009e035429981910a5a2a9c22480350ee21ddc0628796806b017c1dc8a59031200b454180d5032a06441b18353032602240078b091c960e640ce824f00ed00b606a802d012a00e42998527032a063c29b819301522d34235845d0f32215448580cd134209d46f98a59074a00d44f540d582d62a0c06a8df3060905ae02f8189040e01fc1ec8b59010e05ac59b818b0ac20c140ca81930732013c59281c30a2905ae0ca8191024d021e0ca8191010e049e7258126810f021c02f8189040e01fc1ec8b59012a00e42998527031e0d8c1a98193166e062c2b08aa7001229641cc801b164a093c5a6846b046611741b888d9019a200203fc3c1032a0644042807f00ba037a09ac06509bd03b60ae8a8281cf158c0c140b58486080204ec54701ca062204ac039159600445494051886a1af2022c21f034100e6022838f0072014404e8a4c8073027401c819503220254022838f00a1011605a8045007206540c88e4b01ce002c58640e7817a00e402e86c8816b011405e803900ba001c03d802514b9027601c800b001206540c88e4b15310116022802b001205aa022c04506ea02f42998527031e064c234838b14c10256725839e808b0dd405e8039012a14cc293818f032611a40758017008a027452840458072) (ReplayFast.packedGroup 6 0x34ec62a8d4109460aa2070ccc919a6053466540df99e2347406f8d448113004c39081cf011203840ac80790506047206fc2d701bd05661ba80b30322066c2378135068603c4037890b02ba0564675814d19c1066e121806681c31c84070808881fb123c15a40e1853e085c02f80e101fa078a062c53b018a383a044c00f0112321a06fc45f077502263908089004a0bbc141853b001e01e406f8c948113009c04441938326158c11b419397ea15945ed419180460a9c0f2417f8ac60b420bac231032505c6013848682d3352405d8d5e82cb34dc2fb845b07c20ad20a2c277066504f61318d510aba352a09bc2af1a561574692413384d20c9c2b28d50823b059c14f411587ce197207ec0e700921ed424d83e1056215946e38e2b1ba1039e07385650ac2372a073cd8f0aba3652070c12d0321031672186c108b61e54062874080af09542c3822d00ad02ee1f386568113017412182c303ca02d40448204807b04b401e40a5804603f2038c00b1779012e254804a80c30184188403f807e09e42204005800a0b5c03881150239018600f824b088200e41fe823902660bfc070404b845e05c2023c1c3048900fe020804b007e0a1c01f804703523472023c03f0622066c00f80470496110403080f1054e003c64e8c9f192e30ac22f82d70d3e11641f0815b00b20292030c4410522007c1258311007e066c02382a700c2003c64e8c971856117c3ec80e70dc60f84700813680c3003c64f40479a86351469d8441054e1adc3eb403f807e092c22082a7054a05fc164403f80ca0b240ec824b080e11041488047062200fc009800f064a0bf41208c8c807f05d40b2801f037a00fc0e040478e4e019418882c10aca383c373829f01ea116c3ec8c57086e34ba01fc06102ea04f401f82d9008e02ea09ec14502d204f2093c127028d0cce00c81b686531b9c060432583ee119414f415f859a057c28b42d989f212cc294846884ef346c0468d2084cb023439241f99a6a1acc18f4131840e04c208fc1870bfe0d2a034c069023e34ec6a2855d0aca34fc06e81f8823f0b6403482c10aba047c06e8d551a6635746b0839103ce116c6b1411f8aca34846918d1b023e0e44361845b1a5100c6016803082a707145e740698d5a0b64393853b053e060c034839104ca316a034cd39031633bc0348152829f14ec70d845d029e09da109c2131a7104c61e4851681bf386c06f404b809604c207bc23301ed0afe00982be831f0acc0c78324826f1d1409b432784d2347a18ec21506372f940048c88861b003402e830c862f17b40c4430f9a5e003402d830d8dbe2f1a16cc2d91a5d0c2e254830e85e731d40088d7a80cb019415841f783ee0bca14fc29f00260c72179c2f3198d0ac61588d1a82ab05545f743079782002461f4225842a08945ec42e9842a1e8a164c2170e5d096e10a825a8297052c69b42c19a720afe0088c62853f0afc69b42838ace158c6ca42698ace158c69542638abe158c6b242618bfe0cda12dcbf100123252127c03301460a340d84241992217446494189804e07040de82910386062211bc56717c108be1f08656844b002463b4113842a044a041c083044905c62b2817084332fa40048c8c835701646fa404f809e1b8c174413588b6117467440ef846604d2055c3e70b5a08cc2b381ab0d2e1b3c0fa80ef0155059e0b383328333003c601413583323922080c3e7070501e6007825a80c7157c080401d80f200741fe80630269083e5e581c5199d07e60128d1c83d7006c00b8cc8839b0ff40e641e38a76054e70d8e4308b6054a0e9c013056107361078df28333066415b41c9803606da0e2c017036d06a60098d88833b017470e419180ba1b620b5c5ad0b1105862c7853a82af117c3ec4131804e0984098826909e1037e08780df0fb103161f0838f018904be1da81e303d503c607882c482030f2c3a140f180261bba077c3c901e103a6074847101dd03ce21a831e81e3081c12a40df87c20732067c45b072a090437040cd88b60c9a063c323042903160f583250ba61732060c55f1c1d01960098320809f117c00180051bd638046ee837d07c2013a021c4350339009601280650636010c0e9803c80870fdc02f83c70936033400d87b500ca010c062800d17c22f742ae8e2117bd019606083f700ca1ed40ab821900be098c16083c680cb017c063804307ee14ac5ec80c119fe01946098cdb02ba03141e381a902c205ac6c9812f08be00a43be40c78182031418d83f700ca01ac01e80df06e6173c18b81a90036058427e83870b421ed41188191061a099c06780c7177e002c66340cf983e304460c81c50505031e13380c7019e002c0148cef02ba1df2067c26708be002c69b40c797822fc40ae80c708be2fba063c459121a17a448740c1818a010c1fb8069078e031c25883c30936006c06787b501e233ac6728cdb0aba030408080f307520e1a080ccd503921d4c08040f187ee1ed403483c709620f0c0fc80c507ee03c43da8069078e0f0c258849b018e006c06780f3070e114c244842f0dce08bc5f88beb0aba383a117c5450f3a1b8c6ee8df702ab00246494101860e1672021c3f70f6a017c1e383c3008612c40fc8101018a0fdc078805f078e12c424d80cd00360f0c067806501e60e1c22984890ab2070c21786e31bba044c117800902aa)))) (q (q (ReplayFast.packedGroup 6 0x12e0218035000a03246dc8c8905520d0c02d80bf0dbe0c6a021c035000a010c0468dff0022037c008808d1bfe159c05581071811010e01a80050086325425185670a76041c0318bfe8087010c2b3800917da006c0a0873b1a0d010e2b3804304b6006c0a08343055100d60028035009607bc0298c9701ae0c7c65440538022012e00280351b5636e4644843901920c7c6dd4035806a00440258c9b0156327a025c1a7009632fc251835d197200cc051822b051a0a2c04880f503da00ec0da8057180d012e2b3837f01e6330201ac04b190e2aa45528c951922014c21884330946159c29d8e0f04be043c70d86b508060f943ec863b08b619ac01a83d280a7051c64a404b809636bc6e7800900a62fb202bc059016e0054126809a80a7159c1d3825f021e06d431e83c907c2306c21383131c11012e21c804b028e36ca025c4390ace010c18f8dd0800b015c025839b00d232846598005195a014c19e40058e160e9c0f986991c7200141638c451bfe016c60286df02862eda002c259095203dc1e480051bfe3012034c0570022012e6458db51b8e0e6c385800917ce006c0a0804b1a05015e07e839b010232646458cb3196211143988069195a0244657800d00ae030c5db40698a76390c1c887e7001a19841f08bb7180a3824034828b08c5020604080111b850206008839b1b8e02040fd81e10e9a07a4019827f040e37042ff80c1023e199c2d187070b7d02061cd81fb010200cc051822b020e077c1468c17015201a402c80b7002a026e04d817700f902066e38dbf030e19246e085ff0102371207ecdb500223282025c2d70d321b4422b804a81eb089c1a240eb8672087419f8181051600b2073c21505f6321a054c03b01520772070c1071809037e0888c0681b7128c17b40d99b8e03d46e840d78aca159c65540cd804a31e2065cc850ac631ea064c28305fa362a062c2df066102ce04180e6812308ac04880a28157128c09c40918b5a0c22047c3e7082a0db409240898722157c044859e81170ec40824089827610941ae4077826a10ba037c2b30a0e034a034c231049a08f401d86ab0825018e0b78dfe80af157413040519a2600fe01f8028806b0aac36a85ff0aca036470680350bf20b4c1e683e5047500de01b8116808710e40a340378e4e00a437f8043006e049c6a28d6700ae34e4046805d00a1015e69c808d04d214ec70d82e701e2016c028c6df0425010e01b80570086018c6a681331a5e023421a830f00a1018e01b8025008735046a28d1d1a5a08cc2b2808d086a0e9c7078de91c721b9c33382cf1a861be4148827d04fe010c2e185c90bde10a202bc03700ae34ec697808d0619015e01b80dd004a35046a28d2d1a7e17fc21a855d05560e9c7078e1b1c72199c11485c319e209fc033821101d501461a08e18809b0f9c7034037805200dc0288057009a018c02f806e80c704dc22d80630fc2017c0444063826e07e2026c1370e16197c29d8e4306ea0ebc034853d1a2634c45898d571ab635646aa8d210bfe097415b805f009a0a5414d8209041a0f841f18e5707860f242b9405786ea00dc1d7805700d10146014803700d60374031806f00ee01440448d191a2a022c155406f9a6e35a46b1808d0aba053c0a581c519a10146035845b00ee023404480cd01161a3429d805107c2173c24d87df0dc6380403786fd011e1c12045c45b1c86386c3ca813f0fbd022605981e280ef34d469c8d3300ee0aac0c58e4319de02443ca40639a62355c6ad8d591aaa15741558e43009a0f842e7837309360f240af404d82f60d345e48ccd05aa071201bc029006e04cc0658089009a14ec36a8e1b01920312026c133009a04cc6898d311a8e34841f380ab0fce022a01bc037027a14ec36a80d71a6e353c0318d6281af04f429d86d5018a386c04480c988b6059c3448d2e818b34c46a380631aa900de01b80c906ea022422d80c51a5e01a40f380cd071e2f1c0978521035e063a062c45b029a043469c404d818a013201bcd311ab2351c1d583e70fce00dc04540cb9ab203266a781b51ad102260448d4c8167359c2ae8d6081230f842b5813106e5022e6a9814d1abd02266ab814d1acd02062ea8755019216f203bcd390aba34ca037c13d041e15740a98cd280af16b41ec8057009100de2d6819f04460a1401b403d8ac60b02014c0890e4e0224045829f011200f4014808101e201bc08a8d2e80df00f404480290102116c1ba8077019611bc078815d068201bc080890b035a35440598565064d01de04080f108b60dd41a0807701c210bc09982a7042a1b942cf81630da205a2040c19b026602040d68d39029a34ba040c19b02660dd40708023054e06fc02681db059101360b381831a5e0e446a44029811200a405f804d1a5a009c056404d842a00640a04029807a0224078802900ee04cc040821503d60134664873b19950136044804d08a6169434240819a72331c6978d2d1a36008c0ba817e809b0a9c13a804d023901de0c8824301c2017403b4029811200f4078806f0682032c22f815d085e1b8c372864b1c0207cc06d80d7072e046c1488297059e0bb41b480df004e05f43d5890b04621f9404883e1005205c4090851f0102242201ec159059200640a08019007a02240a280fd011a06da07ec45b19de03f469c4159804a0224356411d9a8a) (q (ReplayFast.packedGroup 6 0x754103826f00de06e2025c0150095011602f80aa802f005c67e8d75065e0ba405681290036335405b8d70802f01946ba8c67065e0ba400b84770e1e01840e281c9008a335203cc12905d101be03c82310d3201ba060c2eb192102de22e807c804300340e28bd0802b0054010404d802a0132059c01503c502c600a8160815700540a740a9802a06b2053c015062d028600a8188813b00540b3409b802a08d204ac0150fcd024600a8e20811f00541ce4087802a0aa2042c0151c3101fe00a8e0680fb0054342407b802a383a03cc0150e1501be00a81f480c7099c031406598e600446bb4063860a345a030c3351ae5016600b870e80930054047404588ba35c2020c01502e500f61ad84db083100b6016802880630054723402d831a044a00ec0150a75005e3868015802a003400b803d0506007200bc045002a002c0168017010e343200ec031003a010403c8045805a01ba020c01d0106005a00ec01500120074016801718d6035c1a480cb00920c54062401d805a007463580d70082032a018c045006200f401682671a2100f61a380168063005c01880d5008100c6018802d002e020c686402d802a002c0028037002e0284016800500790126121816c803b002400a4017802e012400e805380fe010200ec049003a005401582670de1007600a800b000a005c024801d006d012600a80490ac2003415e4049802a01240298005001604da029cd6f0aba35b2024c01700c200a400a800d0165011600580148073092439e80848063003400a402d800a146400a4017802a002401c4015812a01ec02280310aba36040028015006e005c0164031808a01ec00b8095006235fa022c01700f602542b1855f1b0e00c60028015006e00b60078038802f005c2b180490136011400a80370576012404d804500a5005e00b809500f6012404d8045002a027401b40178092067c024809b00c60804118803106ae00b40028015006e016403d82e3002e01f4053826b000a03c401b82f5038e1a3421182b90331005e00b80bd02060a84074406384460122018c049013600c4048402d813601240328091005a0884181816a805b00b4031409184060814110802c80cb01241ab822300c9018e031820480b302440028015006e01ec1298091000a005401b856300b10276007836a813701740244091812a01ec0488bd4812b01240208095013a090c0f2816d04da028a04ac0490082090c04a800103fa0b0c04281e5051206c410d81ff04da03ea04ac049008202d404083490341020602080b50486081404a829d016101ee024826700f603740244053802a014a03dc07b0aba005401b8013057501ee00a8037001e004c647406381a60cb403140158092007403d8049048e0054024809b0ac6020204dc04917ea15743ee8bf28123158c5eb4039807232942b18cbc8103157c3ee8bf6802b0054085407b809201de13d80f880e31bfc020c0410051012603b807100920014190801300ef01c40248c77000a0a8a038c565009200140388d3900e2159415d4071800a159415f404980ee01241128561042a2faa024c04900e20634014407180e20184024407780e2012403b807980c200a203bc08300e301240c98069831a00fa024c0690092159c6b985670669012603485651b0a01a42b28d7b0ac215945eb8301011a00942b287b5009207141f0849b1afa0e0c66c406f80d201bc2b2801118e901be03485651af501a61788d6a80cb05ac1bb825480c701bc2f880d280b3003c038405781c600da028c71900a100c616e82df0061014e0098036809f03ac37f404b800a0192010c021009e012c0108217003605040d5820a8043012c0128057000a00dc010808d00a50086002804b00ae34bc002803700421cec09180f080af0014393404b8096004c025800504ca001401b80539be60852025c04b000a00dc027c0ef000a045a025c04b009e02f405f8005039a0b22027c04b00a61c8438480bf000a0b1405e800500f207dc027829e80a7012c00280bf1a5a34c467781651a71012e0028df30591010e00282c88073157c16d403580b22ec2002c267006a001402f80830072010c64280cd18ee31fc2ae800d029e2ebc03d8c26808700d40028025008600446c44043807200d4002804b017a0714021404b8022017c059814f19b5010e01a822480730a4c01ac005004a0014041803500be00e40258043011a018a021c0050072020c025803500be015c03d8df30085012e2b285611979010e0298107029e300201cc00500be015c03d803500d202fc04680b31c1e041c373804b0086126c2538039181901a60088005006a02cc02b8df300be01ec70781070dce302c60d82cb1829018e643814f05f1015e002803504b6159402b821500be321c083814f17fe06ac614405997da2f8c2d48bee80af159408382150aca017c004811317c606ac0a780d080a7041c5fc404b9b9e36cc21c80d88087152417b80771b5d00d601a800504a215940418011196232bc10a804b058e041c16b80431809012e1b780e0806b0014041828f1b86371c6e081fb006a02fc0838d03182e0b5c021c2e5059900d61b78107182d001600280350396001408c80430096051c642404b802200d2021c005063200d60028d951b1a04640a38d8a800b012c01a8005011a37fc021805301ae041c60140538022) (ReplayFast.packedGroup 5 0x2bc0ad80930462019a005c013002e007470d800f008200bc60f84a3099a302c009801700420004007802f0082001401b800b009d00be00981b5013a3742007c021000200140208037001e00bc0098c88805f00840008005008200dc3908021002e01ac00080b3005d00ee010803b00010106010800100a6010a009c0130043089401081d300a600da010c053000a0a4c0348061002e010405480650e92027c024802100c501960308017052601a404b81d5017e00cc6ce8da7011236a2030c06900da031c034806d000a019400e8e1b052614445e8801b028202b467d82e700c101b60e98087006d01a60e98d1b000a35ac0c6822480bb02dc00b4059821201b43b1401781ce005c0348738807700140784029807e075c0d18413069209c401f81bb0492110401481b1030a00ea02bc2150431014600f808c809f01645d34013802600040028039806e014c1644035806a2f9a017c005053d005e002806e801b0174003400180e200341a48017000201c400680b50342020200bc00d00e20c5412181e5002e069407f81fe802f0034121828900e20c5410d821f007601c401c800d801a099c028400d80ca003421c804f00c2051c179400d80ca005c02780610dfe319c006802f175a31bc0f0840c805f10d400e82ad0122022c04a4017802e015c0f8802e80af099c02b801798d2003c1338d0e8007000c00b40218006008205fc003066502f600186de815b000c0e4409980060262047c0030db102360018df0810f000c6ff4053800637ca003c003000d00be009802e809f014c0274077800606da037c7130d59018e002806080b3000c0ce404b800609f2017c0031ad6017436f82e88007000c02c80bd0502023402c82f9001e000e001800500b200bc05e8063011a3352001c04b0005018e02c802f017a335c00282d480b30164133800280b3000c03b80370e4201640028151011a02fc0318c3f192a129c0478c9280c7023405f843900fa01ec22f86e71a1208a46e84059805e000c031808d18ce02fc67e8087094e35ea025c077006d00be0968003809600fc00184ef00b201bc04680bf060d000e025803f00b2000c017806f011a02fc682827f015a0164037808d017e341c388809a815b0164037808d017e3422055cce319be04d4370405980de023405e80591852339c04384a719d50166025803f00de023405e80591926373421c80ab064636c409a807c815701bc046815480b301bc22f807b00fa1b9c3768273009600fc037808d09de32540048256809701bc046804b017a3354037808d0096319c6bc845f00b20192037c06f00961d62037c29303f6000c01f84ef0ec6))) (q (q (ReplayFast.packedGroup 4 0x8c003800b191e32541858141187d002e00085a90872005c04d80a704fe0b3c02540078052002c6da8dbb00f61b9c6448db9000e16a400b400b805202fc005807b0dce00340128034801b00c46f5800d004a02ac0228016801b008c03b400b831a07ea002c039000a002c01580830639002e01c8003031a00e4002808317c9001e0a48349007a009c6dd8db91b6e322421c80a10baa00c403e80ed1426193c2bc845f0b960a640238ce0800b000c01c80070002001468183af049e0a946e18dc50686371c16b800b1b7e029c03f84410329001e01c8003000e002e11583b6800f00e40018007192200245f681d50065001e00280a304fe002c01981c304561d8c1d7834300ae000404284391762325464980cf05ae001a005c7111a0a026c6844007814e005a002c3af006607441158467076e1d8c02d824f0292177415282e100a2001c0528099004e06cc095846f0e9602e419d849900aa05e40724003801600e40028002801700e4005800505e5002e01c800b007200340318005003a386c007822900be004461d821500f202f402e8c24801f00e4002832a801b0014005832b028d002e00287568003002c0108001000a038c01b82170042002c00d800c8017010401080170026003c00e84230daa002c6e38195182e02ec026803b0936) (ReplayFast.packedGroup 2 0x1c0048c8f192630a422f8c950946055c03986e500ea050416b8c3e8023003c0058007004e007c00b802d026a02c2007c00b03f600361a4801903aa0164047400b8002001c011800b1b82370c6e3830b0282340a005c23f031a0864003800b1b923734649832901b63742005c18d0182000403d86e7054e)) (q (ReplayFast.packedGroup 1 0x140c68214800b00e400180050002001c005800d001e00440048beb17de2efc22f8bf10946055c03986e500ea0b5c0a08bc080130004008800f0016) (ReplayFast.packedGroup 0 0x600540004003800a1bcc0014005807e065c001c0030072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23580 : (runProg 6 (evenMask 217) (s23580,get4 s23580 0) p23580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h70 h74 h89 h98 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u55 := (R u119 Z2787 119)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s23580 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4973,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5813,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z2025,(R Z7044 u74 74),Z2025,Z2025⟩,Z3166⟩,⟨⟨(R u70 (R Z296 u66 66) 70),Z5077,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1324,Z6120,Z1324,Z1324⟩,⟨(R u48 Z2260 48),(R (R Z7235 u74 74) u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3467⟩,⟨⟨Z591,Z5280,Z591,Z591⟩,⟨(R u96 Z1548 96),(R Z6348 u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2432 112),(R Z7445 u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3762⟩,⟨⟨Z774,Z5543,Z774,Z774⟩,⟨Z1798,(R Z6628 u125 125),Z1798,Z1798⟩,⟨Z2775,(R Z7611 u125 125),Z2775,Z2775⟩,Z4784⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4997,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1130,Z5859,Z1130,Z1130⟩,⟨(R u112 Z2074 112),(R Z7173 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z350,Z5143,Z350,Z350⟩,⟨(R u89 Z1389 89),(R Z6186 u74 74),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2311,(R (R Z7265 u74 74) u105 105),Z2311,Z2311⟩,Z3528⟩,⟨⟨Z645,Z5342,Z645,Z645⟩,⟨(R u32 Z1580 32),Z6402,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2473 112),(R Z7505 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3826⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5693,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1854,(R (R Z6704 u122 122) u123 123),Z1854,Z1854⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7668 u105 105),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z4904⟩⟩,⟨⟨⟨Z175,Z5019,Z175,Z175⟩,⟨Z1186,(R Z5914 u98 98),Z1186,Z1186⟩,⟨Z2158,(R Z7193 u74 74),Z2158,Z2158⟩,Z3333⟩,⟨⟨(R u2 Z470 2),Z5192,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1446 96),(R (R Z6232 u74 74) u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z7292 u74 74) u123 123) u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3639⟩,⟨⟨Z668,Z5377,Z668,Z668⟩,⟨(R u32 Z1629 32),(R Z6468 u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2646,(R Z7536 u122 122),Z2646,Z2646⟩,Z3861⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5733,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1912,(R Z6783 u98 98),Z1912,Z1912⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7749 u98 98) u105 105),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4930⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5055,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1235 96),(R Z6002 u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2206,(R (R Z7213 u74 74) u123 123),Z2206,Z2206⟩,Z3427⟩,⟨⟨Z550,Z5252,Z550,Z550⟩,⟨(R u89 Z1504 89),Z6298,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2389 112),(R Z7354 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3682⟩,⟨⟨Z738,Z5416,Z738,Z738⟩,⟨(R u96 Z1654 96),(R (R Z6564 u98 98) u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2688 49),(R Z7558 u122 122),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3879⟩,⟨⟨Z1031,Z5758,Z1031,Z1031⟩,⟨Z1977,(R Z6828 u125 125),Z1977,Z1977⟩,(R Z3103 u123 123),Z4946⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4978,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1099,Z5832,Z1099,Z1099⟩,⟨(R u48 Z2044 48),(R (R Z7052 u74 74) u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3181⟩,⟨⟨Z308,Z5097,Z308,Z308⟩,⟨Z1333,Z6148,Z1333,Z1333⟩,⟨(R u112 Z2274 112),(R (R Z7249 u74 74) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3501⟩,⟨⟨(R Z614 u74 74),Z5293,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1558 96),(R Z6362 u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2436 112),(R (R Z7451 u98 98) u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3767⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5624,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z6644 u105 105) u122 122),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7643 u98 98),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z4848⟩⟩,⟨⟨⟨Z139,Z5002,Z139,Z139⟩,⟨(R u70 Z1138 70),Z5864,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7178 u74 74) u98 98),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z359,Z5147,Z359,Z359⟩,⟨(R Z1411 u123 123),(R (R Z6195 u74 74) u98 98),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2315,(R (R Z7270 u74 74) u123 123),Z2315,Z2315⟩,Z3534⟩,⟨⟨Z650,Z5360,Z650,Z650⟩,⟨(R u96 Z1600 96),Z6416,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2477 112),(R Z7510 u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3830⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5702,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1868 u98 98),(R Z6748 u74 74),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2865 u55 55),(R Z7680 u123 123),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4911⟩⟩,⟨⟨⟨Z185,Z5030,Z185,Z185⟩,⟨(R u119 Z1192 119),(R Z5951 u125 125),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R Z7199 u74 74) u122 122),(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,Z3341⟩,⟨⟨(R u2 Z479 2),Z5196,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1456 96),Z6248,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2359 48),Z7311,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3651⟩,⟨⟨Z677,Z5389,Z677,Z677⟩,⟨(R u32 Z1636 32),(R Z6488 u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7540,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3866⟩,⟨⟨Z999,Z5743,Z999,Z999⟩,⟨Z1924,(R Z6799 u105 105),Z1924,Z1924⟩,⟨Z3009,(R (R Z7761 u98 98) u123 123),Z3009,Z3009⟩,Z4934⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5059,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1245 96),(R Z6018 u122 122),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z7218 u74 74),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3437⟩,⟨⟨Z559,Z5259,Z559,Z559⟩,⟨(R u32 Z1520 32),(R Z6312 u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2403 48),(R (R Z7360 u98 98) u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3704⟩,⟨⟨Z742,Z5459,Z742,Z742⟩,⟨(R u96 Z1658 96),Z6580,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2734,(R (R Z7566 u123 123) u125 125),Z2734,Z2734⟩,Z3884⟩,⟨⟨Z1038,Z5765,Z1038,Z1038⟩,⟨Z1992,(R Z6842 u98 98),Z1992,Z1992⟩,Z3109,Z4951⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4985,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R Z1119 u6 6),Z5849,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u48 Z2050 48),(R Z7097 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3208 u125 125)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5116,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1360,(R Z6168 u125 125),Z1360,Z1360⟩,⟨(R u112 Z2281 112),(R (R (R Z7254 u74 74) u98 98) u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3510⟩,⟨⟨Z621,Z5303,Z621,Z621⟩,⟨Z1572,Z6370,Z1572,Z1572⟩,⟨(R u48 Z2459 48),Z7493,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3774⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5658,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1821,(R Z6664 u122 122),Z1821,Z1821⟩,⟨(R u119 Z2821 119),(R (R Z7649 u98 98) u122 122),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z4860⟩⟩,⟨⟨⟨(R u2 Z154 2),Z5011,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1148,Z5868,Z1148,Z1148⟩,⟨Z2139,(R Z7183 u74 74),Z2139,Z2139⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z377 u6 6),Z5167,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u32 Z1420 32),(R Z6204 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2336,(R (R (R Z7275 u74 74) u105 105) u122 122),Z2336,Z2336⟩,Z3613⟩,⟨⟨Z656,Z5369,Z656,Z656⟩,⟨(R u96 Z1604 96),(R Z6440 u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2482 112),(R (R Z7524 u98 98) u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3845⟩,⟨⟨Z967,Z5706,Z967,Z967⟩,⟨Z1873,(R (R Z6754 u74 74) u98 98),Z1873,Z1873⟩,⟨(R u119 Z2873 119),(R (R Z7739 u98 98) u123 123),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z4922⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5035,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u32 Z1209 32),Z5970,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u122 122),(R Z7203 u74 74),(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122)⟩,Z3392⟩,⟨⟨Z522,Z5211,Z522,Z522⟩,⟨Z1480,Z6270,Z1480,Z1480⟩,⟨(R u48 Z2363 48),(R Z7318 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3665⟩,⟨⟨(R Z695 u6 6),Z5405,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1645 96),(R Z6540 u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2674,(R Z7545 u125 125),Z2674,Z2674⟩,Z3870⟩,⟨⟨Z1016,Z5747,Z1016,Z1016⟩,⟨(R Z1948 u6 6),Z6806,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7768 u98 98) u123 123) u125 125),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4938⟩⟩,⟨⟨⟨(R u70 Z282 70),Z5065,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u121 (R u89 Z1284 89) 121),(R Z6026 u125 125),(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨(R Z2240 u123 123),(R Z7222 u74 74),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3446⟩,⟨⟨Z563,Z5263,Z563,Z563⟩,⟨(R u32 Z1530 32),Z6320,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2408 48),Z7402,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3716⟩,⟨⟨Z748,Z5499,Z748,Z748⟩,⟨(R u2 Z1730 2),(R Z6596 u123 123),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨Z2754,(R Z7588 u98 98),Z2754,Z2754⟩,Z4746⟩,⟨⟨Z1042,Z5778,Z1042,Z1042⟩,⟨Z2004,(R (R Z6847 u98 98) u125 125),Z2004,Z2004⟩,Z3119,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4993,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1125,Z5855,Z1125,Z1125⟩,⟨(R u112 Z2067 112),(R Z7132 u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3224⟩,⟨⟨Z345,Z5138,Z345,Z345⟩,⟨Z1377,(R Z6178 u74 74),Z1377,Z1377⟩,⟨Z2292,(R (R Z7258 u74 74) u105 105),Z2292,Z2292⟩,Z3521⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5308,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),Z6384,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2466 48),(R Z7500 u125 125),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3813⟩,⟨⟨(R u2 Z895 2),Z5671,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1834,(R Z6684 u123 123),Z1834,Z1834⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7659 u125 125),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z4889⟩⟩,⟨⟨⟨Z161,Z5015,Z161,Z161⟩,⟨Z1180,Z5872,Z1180,Z1180⟩,⟨Z2146,(R Z7188 u74 74),Z2146,Z2146⟩,Z3322⟩,⟨⟨Z404,Z5184,Z404,Z404⟩,⟨(R u32 Z1432 32),(R Z6214 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2345 u125 125),(R (R Z7284 u74 74) u122 122),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3618⟩,⟨⟨Z663,Z5373,Z663,Z663⟩,⟨(R u96 Z1608 96),(R Z6456 u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2487 112),(R (R Z7530 u98 98) u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3855⟩,⟨⟨(R Z983 u81 81),Z5714,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6761 u74 74) u122 122),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2962,(R (R Z7745 u98 98) u122 122),Z2962,Z2962⟩,Z4926⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5046,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1219 32),(R Z5990 u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2202,(R (R Z7208 u74 74) u105 105),Z2202,Z2202⟩,Z3397⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5229,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1488 u25 25),(R Z6288 u123 123),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2378 112),(R Z7331 u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3671⟩,⟨⟨(R Z720 u74 74),Z5411,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1650 96),(R Z6550 u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7550 u105 105) u123 123),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3875⟩,⟨⟨Z1021,Z5751,Z1021,Z1021⟩,⟨(R u70 Z1960 70),(R Z6819 u98 98),(R u70 Z1960 70),(R u70 Z1960 70)⟩,Z3077,Z4942⟩⟩,⟨⟨⟨(R u70 Z289 70),Z5069,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u121 (R u89 Z1296 89) 121),Z6110,(R u121 (R u89 Z1296 89) 121),(R u121 (R u89 Z1296 89) 121)⟩,⟨(R u48 Z2248 48),(R Z7229 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3455⟩,⟨⟨Z574,Z5267,Z574,Z574⟩,⟨(R u32 Z1534 32),(R Z6338 u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2428 112),(R Z7410 u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3758⟩,⟨⟨Z766,Z5516,Z766,Z766⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6606,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2758,(R (R Z7595 u98 98) u123 123),Z2758,Z2758⟩,Z4773⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5787,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2016,(R Z7037 u74 74),Z2016,Z2016⟩,(R Z3126 u57 57),Z4969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4974,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5814,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u48 Z2032 48),(R Z7045 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3167⟩,⟨⟨(R u70 (R Z298 u66 66) 70),Z5078,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1327,(R Z6130 u98 98),Z1327,Z1327⟩,⟨(R u48 Z2261 48),(R (R Z7236 u74 74) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3489⟩,⟨⟨Z599,Z5284,Z599,Z599⟩,⟨(R u96 Z1549 96),Z6350,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2433 112),(R (R Z7446 u98 98) u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3763⟩,⟨⟨Z775,Z5597,Z775,Z775⟩,⟨Z1800,(R Z6632 u105 105),Z1800,Z1800⟩,⟨Z2776,(R (R Z7615 u105 105) u122 122),Z2776,Z2776⟩,Z4816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4999,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1131 70),Z5860,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u112 Z2076 112),(R Z7174 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3264⟩,⟨⟨Z351,Z5144,Z351,Z351⟩,⟨Z1394,(R Z6188 u74 74),Z1394,Z1394⟩,⟨Z2312,(R Z7266 u74 74),Z2312,Z2312⟩,Z3530⟩,⟨⟨Z646,Z5353,Z646,Z646⟩,⟨(R u32 Z1581 32),Z6404,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2474 112),Z7506,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3827⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5694,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1865 u98 98),(R (R Z6708 u122 122) u125 125),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2840,(R (R Z7670 u105 105) u122 122),Z2840,Z2840⟩,Z4905⟩⟩,⟨⟨⟨Z176,Z5020,Z176,Z176⟩,⟨(R u119 Z1187 119),Z5922,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2161,(R Z7194 u74 74),Z2161,Z2161⟩,Z3335⟩,⟨⟨Z471,Z5193,Z471,Z471⟩,⟨(R u96 Z1450 96),Z6234,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2350 48),(R Z7297 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3644⟩,⟨⟨Z669,Z5379,Z669,Z669⟩,⟨(R u32 Z1632 32),Z6472,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2647,(R Z7537 u123 123),Z2647,Z2647⟩,Z3862⟩,⟨⟨Z989,Z5738,Z989,Z989⟩,⟨(R (R Z1920 u97 97) u117 117),Z6793,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7751 u98 98) u105 105) u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4931⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5056,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1236 96),(R Z6004 u105 105),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2208,(R (R Z7214 u74 74) u125 125),Z2208,Z2208⟩,Z3433⟩,⟨⟨Z551,Z5253,Z551,Z551⟩,⟨(R u89 Z1509 89),Z6300,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2390 112),(R Z7356 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3699⟩,⟨⟨Z739,Z5417,Z739,Z739⟩,⟨(R u96 Z1655 96),(R (R Z6568 u98 98) u125 125),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2698 49),(R Z7559 u123 123),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3880⟩,⟨⟨Z1035,Z5759,Z1035,Z1035⟩,⟨Z1984,(R Z6839 u98 98),Z1984,Z1984⟩,(R Z3104 u122 122),Z4947⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4979,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1102,Z5834,Z1102,Z1102⟩,⟨(R u48 Z2045 48),(R Z7058 u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3182⟩,⟨⟨Z309,Z5100,Z309,Z309⟩,⟨(R u89 Z1335 89),(R Z6160 u122 122),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2275 112),(R (R (R Z7250 u74 74) u98 98) u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3503⟩,⟨⟨Z616,Z5298,Z616,Z616⟩,⟨(R u96 Z1559 96),(R Z6364 u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2437 112),(R (R Z7452 u98 98) u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3769⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5641,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z6648 u105 105) u123 123),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7644 u98 98),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z4854⟩⟩,⟨⟨⟨Z141,Z5004,Z141,Z141⟩,⟨(R u70 Z1140 70),Z5865,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7179 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z360,Z5152,Z360,Z360⟩,⟨Z1413,(R (R Z6196 u74 74) u98 98),Z1413,Z1413⟩,⟨Z2316,(R (R Z7271 u74 74) u125 125),Z2316,Z2316⟩,Z3564⟩,⟨⟨Z651,Z5362,Z651,Z651⟩,⟨(R u96 Z1601 96),(R Z6424 u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2479 112),(R Z7511 u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3831⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5703,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1869,(R Z6750 u74 74),Z1869,Z1869⟩,⟨Z2866,(R Z7733 u98 98),Z2866,Z2866⟩,Z4913⟩⟩,⟨⟨⟨Z186,Z5031,Z186,Z186⟩,⟨(R u119 Z1193 119),Z5960,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R Z7200 u74 74) u123 123),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,Z3384⟩,⟨⟨Z512,Z5197,Z512,Z512⟩,⟨(R u96 Z1457 96),(R Z6254 u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2360 48),Z7312,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3658⟩,⟨⟨Z678,Z5393,Z678,Z678⟩,⟨(R u32 Z1642 32),(R Z6492 u125 125),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2671,Z7541,Z2671,Z2671⟩,Z3867⟩,⟨⟨Z1005,Z5744,Z1005,Z1005⟩,⟨Z1930,Z6801,Z1930,Z1930⟩,⟨Z3018,(R (R Z7762 u98 98) u125 125),Z3018,Z3018⟩,Z4935⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5062,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1247 96),(R Z6020 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2237 u105 105),(R Z7219 u74 74),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3439⟩,⟨⟨Z560,Z5260,Z560,Z560⟩,⟨(R u32 Z1521 32),Z6314,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2404 48),(R (R Z7361 u98 98) u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3706⟩,⟨⟨Z743,Z5464,Z743,Z743⟩,⟨Z1723,Z6582,Z1723,Z1723⟩,⟨Z2748,(R Z7568 u98 98),Z2748,Z2748⟩,Z3885⟩,⟨⟨Z1039,Z5774,Z1039,Z1039⟩,⟨Z1995,(R Z6843 u98 98),Z1995,Z1995⟩,Z3113,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4990,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1121 u6 6),Z5851,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u112 Z2058 112),(R Z7108 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3210 u122 122)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5127,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1368,(R Z6170 u74 74),Z1368,Z1368⟩,⟨(R u112 Z2285 112),(R (R (R Z7255 u74 74) u98 98) u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3515⟩,⟨⟨Z622,Z5304,Z622,Z622⟩,⟨(R u32 Z1573 32),(R Z6373 u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2462 48),(R Z7494 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3794⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5666,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1822,(R Z6668 u123 123),Z1822,Z1822⟩,⟨(R u119 Z2822 119),(R (R Z7650 u98 98) u123 123),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z4865⟩⟩,⟨⟨⟨Z158,Z5012,Z158,Z158⟩,⟨Z1160,Z5869,Z1160,Z1160⟩,⟨Z2142,(R (R Z7185 u74 74) u122 122),Z2142,Z2142⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z378,Z5173,Z378,Z378⟩,⟨(R u32 Z1426 32),(R (R Z6206 u74 74) u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2342 u105 105) u125 125),(R (R (R Z7277 u74 74) u105 105) u125 125),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3614⟩,⟨⟨Z657,Z5370,Z657,Z657⟩,⟨(R u96 Z1605 96),(R Z6444 u123 123),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2483 112),(R Z7526 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3847⟩,⟨⟨Z968,Z5707,Z968,Z968⟩,⟨Z1885,(R Z6755 u74 74),Z1885,Z1885⟩,⟨Z2892,(R (R Z7740 u98 98) u125 125),Z2892,Z2892⟩,Z4923⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5036,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u32 Z1215 32),Z5974,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R (R Z7205 u74 74) u98 98),Z2189,Z2189⟩,Z3393⟩,⟨⟨Z531,Z5217,Z531,Z531⟩,⟨Z1481,Z6272,Z1481,Z1481⟩,⟨(R u48 Z2364 48),(R Z7319 u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3666⟩,⟨⟨(R Z697 u6 6),Z5408,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1646 96),(R (R Z6542 u98 98) u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7546 u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3872⟩,⟨⟨Z1017,Z5748,Z1017,Z1017⟩,⟨(R Z1950 u6 6),(R Z6808 u98 98),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z3052,(R Z7775 u125 125),Z3052,Z3052⟩,Z4939⟩⟩,⟨⟨⟨(R u70 Z283 70),Z5066,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u121 (R u89 Z1290 89) 121),(R Z6028 u125 125),(R u121 (R u89 Z1290 89) 121),(R u121 (R u89 Z1290 89) 121)⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R Z7224 u74 74) u122 122),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3451⟩,⟨⟨Z564,Z5264,Z564,Z564⟩,⟨(R u32 Z1531 32),(R Z6324 u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2409 48),Z7403,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3733⟩,⟨⟨Z749,Z5505,Z749,Z749⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6600 u125 125),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R Z2755 u50 50),(R Z7589 u98 98),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z4751⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5779,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u119 Z2006 119),Z6858,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3120,Z4966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4994,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1126,Z5856,Z1126,Z1126⟩,⟨(R u112 Z2070 112),(R (R Z7134 u98 98) u122 122),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3234⟩,⟨⟨Z347,Z5139,Z347,Z347⟩,⟨Z1378,(R Z6180 u74 74),Z1378,Z1378⟩,⟨Z2295,(R (R Z7262 u74 74) u122 122),Z2295,Z2295⟩,Z3524⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5309,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),(R Z6392 u122 122),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2468 48),(R Z7502 u98 98),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3816⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5679,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1843,(R Z6686 u125 125),Z1843,Z1843⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7660 u105 105),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z4896⟩⟩,⟨⟨⟨Z172,Z5016,Z172,Z172⟩,⟨(R u119 Z1181 119),Z5875,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2153,(R Z7189 u74 74),Z2153,Z2153⟩,Z3324⟩,⟨⟨(R u65 Z443 65),Z5185,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1440 96),(R Z6216 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2346 u105 105) u125 125),(R (R Z7285 u74 74) u123 123),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3619⟩,⟨⟨Z665,Z5374,Z665,Z665⟩,⟨Z1624,Z6460,Z1624,Z1624⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7531,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3857⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5720,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6762 u74 74) u123 123),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2965,(R (R Z7746 u98 98) u123 123),Z2965,Z2965⟩,Z4927⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z5049,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1221 32),(R Z5992 u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2203,(R Z7209 u74 74),Z2203,Z2203⟩,Z3399⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5230,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1489 u25 25),(R Z6290 u125 125),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2386 112),(R Z7333 u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3675⟩,⟨⟨Z724,Z5413,Z724,Z724⟩,⟨(R u96 Z1651 96),(R Z6552 u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2680 u114 114),(R (R Z7551 u105 105) u125 125),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3876⟩,⟨⟨Z1025,Z5752,Z1025,Z1025⟩,⟨(R u70 Z1966 70),Z6821,(R u70 Z1966 70),(R u70 Z1966 70)⟩,Z3078,Z4943⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5070,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u121 (R u89 Z1299 89) 121),Z6112,(R u121 (R u89 Z1299 89) 121),(R u121 (R u89 Z1299 89) 121)⟩,⟨(R u48 Z2254 48),(R Z7230 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3456⟩,⟨⟨Z586,Z5269,Z586,Z586⟩,⟨(R u32 Z1535 32),(R Z6340 u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2429 112),Z7411,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3759⟩,⟨⟨Z771,Z5537,Z771,Z771⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6612,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2759 u50 50),(R (R Z7596 u98 98) u125 125),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z4774⟩,⟨⟨Z1070,Z5788,Z1070,Z1070⟩,⟨(R u119 Z2017 119),(R Z7039 u74 74),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R Z3130 u57 57),Z4970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4976,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5815,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u48 Z2039 48),(R (R Z7046 u74 74) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3175⟩,⟨⟨(R u70 (R Z299 u66 66) 70),Z5083,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R Z1328 u25 25),Z6136,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2269 112),(R (R Z7237 u74 74) u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3498⟩,⟨⟨(R Z612 u74 74),Z5287,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1556 96),Z6352,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2434 112),(R Z7447 u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3764⟩,⟨⟨Z777,Z5603,Z777,Z777⟩,⟨Z1809,(R Z6634 u105 105),Z1809,Z1809⟩,⟨Z2780,(R (R Z7617 u105 105) u125 125),Z2780,Z2780⟩,Z4820⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5000,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u70 Z1133 70),Z5862,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2084,(R Z7175 u74 74),Z2084,Z2084⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z352,Z5145,Z352,Z352⟩,⟨(R u89 Z1397 89),(R (R Z6193 u74 74) u98 98),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2313,(R Z7267 u74 74),Z2313,Z2313⟩,Z3531⟩,⟨⟨Z647,Z5357,Z647,Z647⟩,⟨(R u32 Z1582 32),(R Z6410 u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2475 112),Z7507,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3828⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5695,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1866 u98 98),(R (R Z6712 u123 123) u125 125),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2862 u55 55),(R (R Z7672 u105 105) u125 125),(R Z2862 u55 55),(R Z2862 u55 55)⟩,Z4907⟩⟩,⟨⟨⟨Z177,Z5028,Z177,Z177⟩,⟨(R u119 Z1189 119),Z5934,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2162,(R (R Z7195 u74 74) u105 105),Z2162,Z2162⟩,Z3337⟩,⟨⟨Z472,Z5194,Z472,Z472⟩,⟨(R u96 Z1451 96),Z6236,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2351 48),Z7299,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3647⟩,⟨⟨Z670,Z5380,Z670,Z670⟩,⟨(R u32 Z1633 32),Z6476,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2648,(R Z7538 u125 125),Z2648,Z2648⟩,Z3863⟩,⟨⟨Z992,Z5741,Z992,Z992⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6796 u98 98),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z3005,(R (R (R Z7752 u98 98) u105 105) u123 123),Z3005,Z3005⟩,Z4932⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5057,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1238 96),Z6008,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2209,(R Z7215 u74 74),Z2209,Z2209⟩,Z3434⟩,⟨⟨Z557,Z5257,Z557,Z557⟩,⟨(R Z1516 u125 125),Z6302,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2401,(R Z7357 u98 98),Z2401,Z2401⟩,Z3701⟩,⟨⟨Z740,Z5451,Z740,Z740⟩,⟨(R u96 Z1656 96),Z6572,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2699 49),(R Z7560 u125 125),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3881⟩,⟨⟨Z1036,Z5760,Z1036,Z1036⟩,⟨Z1988,(R Z6840 u98 98),Z1988,Z1988⟩,Z3107,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4981,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1104,Z5837,Z1104,Z1104⟩,⟨(R u48 Z2047 48),(R Z7072 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3184⟩,⟨⟨Z310,Z5104,Z310,Z310⟩,⟨(R u89 Z1338 89),(R Z6164 u123 123),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2279 112),(R (R Z7251 u74 74) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3505⟩,⟨⟨(R Z617 u74 74),Z5301,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1560 96),Z6366,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2456 48),(R Z7491 u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3771⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5649,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z6652 u105 105) u125 125),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7645 u98 98) u105 105),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z4857⟩⟩,⟨⟨⟨(R u2 Z152 2),Z5006,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u70 Z1141 70),Z5866,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7180 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z374 u6 6),Z5160,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u32 Z1414 32),(R Z6198 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2318,(R (R Z7272 u74 74) u105 105),Z2318,Z2318⟩,Z3566⟩,⟨⟨Z652,Z5363,Z652,Z652⟩,⟨(R u96 Z1602 96),Z6428,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2480 112),(R Z7522 u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3832⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5704,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1870 u98 98),(R Z6751 u74 74),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u119 Z2867 119),(R (R Z7734 u98 98) u105 105),(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z4916⟩⟩,⟨⟨⟨Z187,Z5033,Z187,Z187⟩,⟨(R u119 Z1194 119),(R Z5962 u74 74),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122),(R (R Z7201 u74 74) u125 125),(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122),(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122)⟩,Z3385⟩,⟨⟨Z518,Z5198,Z518,Z518⟩,⟨(R u96 Z1458 96),Z6260,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2361 48),(R Z7313 u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3660⟩,⟨⟨(R Z692 u6 6),Z5394,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u96 Z1643 96),(R Z6534 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2672,(R Z7543 u122 122),Z2672,Z2672⟩,Z3868⟩,⟨⟨Z1014,Z5745,Z1014,Z1014⟩,⟨Z1932,(R Z6804 u123 123),Z1932,Z1932⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7766 u98 98) u122 122) u123 123),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4936⟩⟩,⟨⟨⟨(R u70 Z276 70),Z5063,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u89 Z1281 89),(R Z6022 u123 123),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2238 u105 105) u123 123),(R (R Z7220 u74 74) u105 105),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3443⟩,⟨⟨Z561,Z5261,Z561,Z561⟩,⟨(R u32 Z1522 32),Z6316,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2405 48),(R Z7376 u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3708⟩,⟨⟨Z746,Z5478,Z746,Z746⟩,⟨(R u2 Z1725 2),Z6584,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨Z2749,Z7573,Z2749,Z2749⟩,Z3886⟩,⟨⟨Z1040,Z5775,Z1040,Z1040⟩,⟨(R Z1998 u55 55),(R (R Z6845 u98 98) u122 122),(R Z1998 u55 55),(R Z1998 u55 55)⟩,Z3114,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4991,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,Z5852,Z1122,Z1122⟩,⟨(R u112 Z2061 112),(R Z7128 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3211⟩,⟨⟨Z332,Z5133,Z332,Z332⟩,⟨Z1369,(R Z6172 u74 74),Z1369,Z1369⟩,⟨(R u112 Z2286 112),(R (R (R Z7256 u74 74) u98 98) u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3517⟩,⟨⟨Z628,Z5305,Z628,Z628⟩,⟨(R u32 Z1574 32),(R Z6374 u105 105),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2463 48),Z7496,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3799⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5668,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1828,(R Z6672 u125 125),Z1828,Z1828⟩,⟨(R u119 Z2823 119),(R (R Z7651 u98 98) u125 125),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4875⟩⟩,⟨⟨⟨Z159,Z5013,Z159,Z159⟩,⟨Z1165,Z5870,Z1165,Z1165⟩,⟨Z2144,(R (R Z7186 u74 74) u123 123),Z2144,Z2144⟩,Z3318⟩,⟨⟨(R Z379 u6 6),Z5178,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1430 32),(R (R Z6208 u74 74) u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2343 u105 105),(R (R Z7281 u74 74) u123 123),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3615⟩,⟨⟨Z658,Z5371,Z658,Z658⟩,⟨(R u96 Z1606 96),(R Z6448 u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2484 112),(R (R Z7528 u98 98) u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3852⟩,⟨⟨Z970,Z5712,Z970,Z970⟩,⟨(R Z1892 u33 33),(R Z6756 u74 74),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2958,(R (R Z7741 u98 98) u105 105),Z2958,Z2958⟩,Z4924⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5042,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1216 32),Z5976,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2193,(R Z7206 u74 74),Z2193,Z2193⟩,Z3394⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5224,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1482,Z6276,Z1482,Z1482⟩,⟨(R u112 Z2376 112),(R Z7322 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3668⟩,⟨⟨(R u70 Z705 70),Z5409,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u96 Z1647 96),(R (R Z6544 u98 98) u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7547 u105 105),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3873⟩,⟨⟨Z1018,Z5749,Z1018,Z1018⟩,⟨(R u70 Z1954 70),Z6810,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z3054,(R (R Z7802 u105 105) u125 125),Z3054,Z3054⟩,Z4940⟩⟩,⟨⟨⟨(R u70 Z287 70),Z5067,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u89 Z1292 89),(R Z6102 u74 74),(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2242,(R (R Z7226 u74 74) u125 125),Z2242,Z2242⟩,Z3452⟩,⟨⟨Z565,Z5265,Z565,Z565⟩,⟨(R u32 Z1532 32),Z6328,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2410 48),(R Z7404 u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3735⟩,⟨⟨Z761,Z5506,Z761,Z761⟩,⟨Z1765,(R Z6602 u105 105),Z1765,Z1765⟩,⟨(R Z2756 u50 50),(R (R Z7590 u98 98) u105 105),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z4757⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5784,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2014,(R Z6862 u125 125),Z2014,Z2014⟩,Z3121,Z4967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4995,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1127 70),Z5857,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u112 Z2071 112),(R (R Z7135 u98 98) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3235 u55 55)⟩,⟨⟨Z348,Z5140,Z348,Z348⟩,⟨Z1379,(R Z6182 u74 74),Z1379,Z1379⟩,⟨Z2309,(R (R Z7263 u74 74) u123 123),Z2309,Z2309⟩,Z3525⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5312,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),(R Z6394 u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2471 48),Z7503,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3817⟩,⟨⟨Z920,Z5687,Z920,Z920⟩,⟨Z1844,(R Z6688 u125 125),Z1844,Z1844⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7665 u123 123),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z4900⟩⟩,⟨⟨⟨Z173,Z5017,Z173,Z173⟩,⟨(R u119 Z1184 119),Z5883,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2154,(R Z7190 u74 74),Z2154,Z2154⟩,Z3328⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5186,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1444 96),(R (R Z6224 u74 74) u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R Z7286 u74 74) u125 125),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3620⟩,⟨⟨Z666,Z5375,Z666,Z666⟩,⟨(R u32 Z1627 32),Z6464,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2628,(R Z7532 u105 105),Z2628,Z2628⟩,Z3859⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5724,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6763 u74 74) u125 125),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7747 u98 98) u125 125),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4928⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5052,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u96 Z1229 96),Z5994,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2204,(R Z7210 u74 74),Z2204,Z2204⟩,Z3424⟩,⟨⟨Z542,Z5242,Z542,Z542⟩,⟨(R u89 Z1497 89),(R Z6292 u125 125),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2387 112),Z7335,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3677⟩,⟨⟨Z735,Z5414,Z735,Z735⟩,⟨(R u96 Z1652 96),(R (R Z6560 u98 98) u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2686 49),Z7552,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3877⟩,⟨⟨Z1027,Z5754,Z1027,Z1027⟩,⟨(R u70 Z1970 70),Z6824,(R u70 Z1970 70),(R u70 Z1970 70)⟩,(R (R Z3100 u122 122) u123 123),Z4944⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z5071,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z6114,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u48 Z2255 48),(R (R Z7231 u74 74) u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3460⟩,⟨⟨Z588,Z5272,Z588,Z588⟩,⟨(R u96 Z1546 96),(R Z6344 u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2430 112),(R Z7413 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3760⟩,⟨⟨Z772,Z5540,Z772,Z772⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6620 u122 122),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2760 u50 50),(R Z7604 u125 125),(R Z2760 u50 50),(R Z2760 u50 50)⟩,Z4778⟩,⟨⟨Z1071,Z5801,Z1071,Z1071⟩,⟨(R u119 Z2019 119),(R Z7040 u74 74),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z3131 u57 57),Z4971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4977,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1095,Z5816,Z1095,Z1095⟩,⟨(R u48 Z2041 48),(R (R Z7050 u74 74) u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3176⟩,⟨⟨Z300,Z5091,Z300,Z300⟩,⟨(R Z1329 u25 25),(R Z6144 u105 105),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2273 112),(R (R Z7248 u74 74) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3500⟩,⟨⟨(R Z613 u74 74),Z5292,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1557 96),Z6354,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2435 112),(R (R Z7450 u98 98) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3765⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5608,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6636 u105 105),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7626 u125 125),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z4843⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5001,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,Z5863,Z1134,Z1134⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z7176 u74 74),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z353,Z5146,Z353,Z353⟩,⟨(R u89 Z1400 89),(R (R Z6194 u74 74) u98 98),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2314,(R (R Z7269 u74 74) u122 122),Z2314,Z2314⟩,Z3533⟩,⟨⟨Z648,Z5359,Z648,Z648⟩,⟨(R u96 Z1599 96),(R Z6412 u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2476 112),(R Z7509 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3829⟩,⟨⟨Z936,Z5696,Z936,Z936⟩,⟨(R Z1867 u98 98),(R Z6738 u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2864 u55 55),(R Z7676 u123 123),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4910⟩⟩,⟨⟨⟨Z184,Z5029,Z184,Z184⟩,⟨(R u119 Z1190 119),(R Z5943 u122 122),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R (R Z2183 u98 98) u105 105) u122 122),(R Z7197 u74 74),(R (R (R Z2183 u98 98) u105 105) u122 122),(R (R (R Z2183 u98 98) u105 105) u122 122)⟩,Z3339⟩,⟨⟨Z475,Z5195,Z475,Z475⟩,⟨(R u96 Z1452 96),Z6240,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2352 48),(R Z7310 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3649⟩,⟨⟨Z671,Z5381,Z671,Z671⟩,⟨(R u32 Z1635 32),(R Z6484 u122 122),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7539 u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3864⟩,⟨⟨Z993,Z5742,Z993,Z993⟩,⟨(R (R Z1923 u97 97) u117 117),Z6798,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z3006,(R (R (R Z7753 u98 98) u105 105) u125 125),Z3006,Z3006⟩,Z4933⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5058,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1244 96),Z6012,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2210,(R (R Z7217 u74 74) u98 98),Z2210,Z2210⟩,Z3436⟩,⟨⟨Z558,Z5258,Z558,Z558⟩,⟨Z1519,(R Z6310 u98 98),Z1519,Z1519⟩,⟨(R u48 Z2402 48),(R (R Z7359 u98 98) u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3703⟩,⟨⟨Z741,Z5453,Z741,Z741⟩,⟨(R u96 Z1657 96),(R Z6576 u105 105),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2700 49),(R (R Z7565 u122 122) u125 125),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3883⟩,⟨⟨Z1037,Z5764,Z1037,Z1037⟩,⟨Z1990,(R (R Z6841 u98 98) u105 105),Z1990,Z1990⟩,Z3108,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4983,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1116 u6 6),Z5840,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u48 Z2048 48),(R Z7085 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z320,Z5110,Z320,Z320⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6166 u125 125),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u112 Z2280 112),(R (R Z7252 u74 74) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3506⟩,⟨⟨Z618,Z5302,Z618,Z618⟩,⟨(R u96 Z1561 96),Z6368,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2458 48),Z7492,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3773⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5652,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,Z6656,Z1818,Z1818⟩,⟨(R Z2786 u114 114),(R Z7647 u98 98),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4858⟩⟩,⟨⟨⟨(R u2 Z153 2),Z5007,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z1143,Z5867,Z1143,Z1143⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7181 u74 74) u105 105),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z375 u6 6),Z5164,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u32 Z1419 32),(R Z6202 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2330,(R (R Z7273 u74 74) u105 105),Z2330,Z2330⟩,Z3589⟩,⟨⟨Z653,Z5368,Z653,Z653⟩,⟨(R u96 Z1603 96),Z6432,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2481 112),(R Z7523 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3842⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5705,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1871,(R Z6752 u74 74),Z1871,Z1871⟩,⟨(R u119 Z2870 119),(R (R Z7738 u98 98) u122 122),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4921⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5034,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1195,(R Z5964 u74 74),Z1195,Z1195⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122),(R Z7202 u74 74),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122)⟩,Z3388⟩,⟨⟨Z519,Z5203,Z519,Z519⟩,⟨Z1466,(R Z6268 u105 105),Z1466,Z1466⟩,⟨(R u48 Z2362 48),Z7315,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3663⟩,⟨⟨(R Z693 u6 6),Z5404,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u96 Z1644 96),(R Z6536 u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2673,(R Z7544 u123 123),Z2673,Z2673⟩,Z3869⟩,⟨⟨Z1015,Z5746,Z1015,Z1015⟩,⟨(R Z1946 u6 6),(R Z6805 u125 125),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7767 u98 98) u122 122) u125 125),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4937⟩⟩,⟨⟨⟨(R u70 Z281 70),Z5064,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u89 Z1283 89),(R Z6024 u123 123),(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z7221 u74 74),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3445⟩,⟨⟨Z562,Z5262,Z562,Z562⟩,⟨(R u32 Z1523 32),Z6318,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2407 48),(R Z7401 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3710⟩,⟨⟨Z747,Z5480,Z747,Z747⟩,⟨(R u2 Z1727 2),(R Z6592 u122 122),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨Z2750,(R Z7577 u125 125),Z2750,Z2750⟩,Z4745⟩,⟨⟨Z1041,Z5776,Z1041,Z1041⟩,⟨(R Z2002 u55 55),(R (R Z6846 u98 98) u123 123),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3115,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4992,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u70 Z1124 70),Z5853,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u112 Z2064 112),(R (R Z7130 u98 98) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3223⟩,⟨⟨Z333,Z5137,Z333,Z333⟩,⟨Z1370,(R Z6174 u74 74),Z1370,Z1370⟩,⟨(R u112 Z2287 112),(R Z7257 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3519⟩,⟨⟨Z634,Z5306,Z634,Z634⟩,⟨(R u32 Z1575 32),Z6380,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2465 48),(R Z7498 u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3810⟩,⟨⟨Z883,Z5669,Z883,Z883⟩,⟨Z1832,(R Z6680 u122 122),Z1832,Z1832⟩,⟨(R u119 Z2833 119),Z7652,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z4884⟩⟩,⟨⟨⟨Z160,Z5014,Z160,Z160⟩,⟨(R u119 Z1178 119),Z5871,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2145,(R (R Z7187 u74 74) u125 125),Z2145,Z2145⟩,Z3320⟩,⟨⟨(R u70 Z380 70),Z5183,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u32 Z1431 32),(R Z6212 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2344 u105 105) u125 125),(R (R Z7282 u74 74) u125 125),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3617⟩,⟨⟨Z660,Z5372,Z660,Z660⟩,⟨(R u96 Z1607 96),(R Z6454 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2485 112),(R (R Z7529 u98 98) u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3854⟩,⟨⟨Z979,Z5713,Z979,Z979⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6757 u74 74) u105 105),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2959,(R Z7742 u98 98),Z2959,Z2959⟩,Z4925⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5044,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1218 32),Z5980,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2198,(R Z7207 u74 74),Z2198,Z2198⟩,Z3395⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5225,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1486,(R Z6284 u122 122),Z1486,Z1486⟩,⟨(R u112 Z2377 112),(R Z7325 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3670⟩,⟨⟨(R u70 Z706 70),Z5410,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1648 96),(R Z6548 u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7549 u105 105) u122 122),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3874⟩,⟨⟨Z1019,Z5750,Z1019,Z1019⟩,⟨(R u70 Z1959 70),(R Z6817 u125 125),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z3075,(R (R Z7826 u105 105) u125 125),Z3075,Z3075⟩,Z4941⟩⟩,⟨⟨⟨(R u70 Z288 70),Z5068,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u121 (R u89 Z1293 89) 121),Z6108,(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨(R u48 Z2243 48),(R (R Z7228 u74 74) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3454⟩,⟨⟨Z567,Z5266,Z567,Z567⟩,⟨(R u32 Z1533 32),Z6330,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2411 48),(R Z7409 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3756⟩,⟨⟨Z764,Z5508,Z764,Z764⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6604 u105 105),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R Z2757 u50 50),(R (R Z7594 u98 98) u122 122),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z4763⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5785,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u119 Z2015 119),(R Z6877 u125 125),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3125,Z4968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4996,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,Z5858,Z1128,Z1128⟩,⟨(R u112 Z2073 112),(R (R Z7136 u98 98) u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3236 u55 55)⟩,⟨⟨Z349,Z5141,Z349,Z349⟩,⟨Z1380,(R Z6184 u74 74),Z1380,Z1380⟩,⟨Z2310,(R (R Z7264 u74 74) u125 125),Z2310,Z2310⟩,Z3527⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5313,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),(R Z6398 u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2472 112),Z7504,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3823⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5692,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1852,(R (R Z6703 u122 122) u123 123),Z1852,Z1852⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7666 u125 125),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z4903⟩⟩,⟨⟨⟨Z174,Z5018,Z174,Z174⟩,⟨Z1185,Z5895,Z1185,Z1185⟩,⟨Z2156,(R (R Z7192 u74 74) u98 98),Z2156,Z2156⟩,Z3331⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5189,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1445 96),(R (R Z6228 u74 74) u123 123),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2348,(R (R (R Z7291 u74 74) u122 122) u125 125),Z2348,Z2348⟩,Z3632⟩,⟨⟨Z667,Z5376,Z667,Z667⟩,⟨(R u32 Z1628 32),(R Z6466 u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2645,Z7534,Z2645,Z2645⟩,Z3860⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5727,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1899,(R Z6769 u98 98),Z1899,Z1899⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7748 u98 98) u105 105),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4929⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5053,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1232 96),Z5996,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2205,(R (R Z7212 u74 74) u122 122),Z2205,Z2205⟩,Z3425⟩,⟨⟨Z548,Z5247,Z548,Z548⟩,⟨(R u89 Z1503 89),Z6294,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2388 112),(R Z7353 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3680⟩,⟨⟨Z736,Z5415,Z736,Z736⟩,⟨(R u96 Z1653 96),(R (R Z6562 u98 98) u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2687 49),(R Z7556 u125 125),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3878⟩,⟨⟨Z1029,Z5757,Z1029,Z1029⟩,⟨(R Z1971 u98 98),(R Z6826 u122 122),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R (R Z3101 u122 122) u123 123),Z4945⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z5072,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1307,Z6116,Z1307,Z1307⟩,⟨(R u48 Z2259 48),(R Z7233 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3465⟩,⟨⟨Z590,Z5274,Z590,Z590⟩,⟨(R u96 Z1547 96),(R Z6346 u125 125),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2431 112),(R Z7424 u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3761⟩,⟨⟨Z773,Z5541,Z773,Z773⟩,⟨Z1796,(R Z6624 u123 123),Z1796,Z1796⟩,⟨Z2774,Z7607,Z2774,Z2774⟩,Z4779⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5807,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u119 Z2022 119),(R (R Z7043 u74 74) u98 98),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3163,Z4972⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23580 ok23580)
