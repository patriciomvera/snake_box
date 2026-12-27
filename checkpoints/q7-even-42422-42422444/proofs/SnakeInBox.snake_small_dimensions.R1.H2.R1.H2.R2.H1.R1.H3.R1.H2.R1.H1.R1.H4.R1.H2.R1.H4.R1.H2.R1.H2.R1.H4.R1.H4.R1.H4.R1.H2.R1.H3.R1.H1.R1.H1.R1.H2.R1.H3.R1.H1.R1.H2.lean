import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s30024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 15838576666) (lf 57349)) (node (lf 11342766215) (lf 7822203200455068467230) (lf 11342766215) (lf 11342766215)) (node (lf 990906280989769868) (lf 747686058761961492) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718383) (lf 7305577262904345001996) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 981886983012565008) (lf 16375513138) (lf 1155085)) (node (lf 16174686353) (lf 9298086847040151207976) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 108862456250418) (lf 46734814781461) (lf 46734814781461)) (node (lf 139654890217658) (lf 666610814739972110) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1220629) (lf 9297942723055982067736) (lf 135254024044626) (lf 1220629)) (node (lf 4094074909) (lf 7896107283534492270646) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 17248993398) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 675621311321653268) (lf 3244301) (lf 3244301))) (node (node (lf 155037179543579) (lf 7527046286976412385308) (lf 155037179543579) (lf 155037179543579)) (node (lf 46734412128261) (lf 9372081014206750490710) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587351) (lf 1062924286098096136) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 8781397859094644441110) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 909818389160558630) (lf 2617319431)) (node (lf 2441262) (lf 954865386187816990) (lf 2441262) (lf 2441262)) (node (lf 122609439695047) (lf 88520752922646) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727597867061) (lf 76970377560076) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112711552868493) (lf 7379400274593406222360) (lf 13556596804) (lf 112711552868493)) (node (lf 1098981675520925844) (lf 918836590108311596) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9003002018649834406036) (lf 111059332055108) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445872513900345131196) (lf 9076473702282449567758) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 117110136283283) (lf 900822190256619544) (lf 137455463252086) (lf 117110136283283)) (node (lf 4228309039) (lf 954875283671515212) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439179) (lf 630578719186059272) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277079) (lf 747678906567671828) (lf 3277079) (lf 3277079))) (node (node (lf 990895282853224596) (lf 900822190525055004) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 14430101703) (lf 1157554855733985288) (lf 14430101703) (lf 14430101703)) (node (lf 1777873) (lf 1098953083654127624) (lf 1777873) (lf 1777873)) (node (lf 3391821) (lf 1107967979624628246) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355901063) (lf 6420169578360718196752) (lf 130853024677926) (lf 13355901063)) (node (lf 7449468967) (lf 7822347315643144585246) (lf 7449468967) (lf 7449468967)) (node (lf 5436465169) (lf 1318938) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 9395650572) (lf 2023543) (lf 2023543))) (node (node (lf 113809185431691) (lf 8855148807692109463576) (lf 1071986461069115460) (lf 113809185431691)) (node (lf 1107989974287311014) (lf 918836590242529326) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511432038939215151126) (lf 17248600134) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099733975230) (lf 909805195020877838) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 47830836371463) (lf 8855364980474223640600) (lf 47830836371463) (lf 47830836371463)) (node (lf 9371806279240076607646) (lf 1135039059975962736) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820749) (lf 7453124191697502322696) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 1107966880112853012) (lf 3359007) (lf 3359007))) (node (node (lf 122608365592727) (lf 7822338307344378200092) (lf 122608365592727) (lf 122608365592727)) (node (lf 118761216090248) (lf 10805673996) (lf 118761216090248) (lf 118761216090248)) (node (lf 1941613) (lf 111059801817096) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 137449020801046) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605864921497911300) (lf 7600815242275805528080) (lf 945864778902454322) (lf 79791760605864921497911300)) (node (lf 3288719405) (lf 9297978760649094119464) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 945847192018108454) (lf 1728595) (lf 1728595)) (node (lf 1144050661371592886) (lf 9224263826554996965388) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 44531361882121) (lf 9297915701458217795608) (lf 137452242026566) (lf 44531361882121)) (node (lf 12416639129) (lf 8855364992568851546158) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 1107996569813041226) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 108861181181966) (lf 3252619) (lf 3252619))) (node (node (lf 84628054252200188107210772) (lf 837756402578735132) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548449) (lf 8855419052257054507084) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 6124994647185017716744) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 9076743921558627172372) (lf 3440941) (lf 3440941))) (node (node (lf 12081004712) (lf 6346436652957855711262) (lf 12081004712) (lf 12081004712)) (node (lf 59928551710789) (lf 1157533965415399438) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957301805228) (lf 9076897037348888281096) (lf 131957301805228) (lf 131957301805228)) (node (lf 3342703) (lf 130849266090010) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204363) (lf 3244411) (lf 16778215450) (lf 1204363)) (node (lf 1333096279248805896) (lf 7822230222052832739358) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 44535523139655) (lf 141297176838164) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 9076464693983683182604) (lf 1974385) (lf 1974385))) (node (node (lf 42334217707533) (lf 7896107262643771342864) (lf 1108015258624950322) (lf 42334217707533)) (node (lf 20535754803) (lf 9371900844932887904296) (lf 20535754803) (lf 20535754803)) (node (lf 102762974726248130400632852) (lf 1318962) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072701) (lf 8781316789903305113614) (lf 2072701) (lf 2072701))) (node (node (lf 29138736029701) (lf 7600869289869380583448) (lf 9076861049233799479378) (lf 29138736029701)) (node (lf 8389107741) (lf 7896134305132256542774) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278171) (lf 1157559260491448428) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293455) (lf 7748308132271480815636) (lf 3293455) (lf 3293455))) (node (node (lf 33537051025429) (lf 837765198671888412) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 725157614459142152) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 747672309497905160) (lf 17114587295) (lf 17114587295)) (node (lf 3342661) (lf 891795194289471510) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 1107976775717650470) (lf 4764852231)) (node (lf 7315234829) (lf 1116994972773449758) (lf 7315234829) (lf 7315234829)) (node (lf 131405532717199) (lf 17248206870) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389566517) (lf 1098955282677186572) (lf 8389566517) (lf 8389566517))) (node (node (lf 918828891648401546) (lf 6198817661073102192664) (lf 1126010965704917060) (lf 918828891648401546)) (node (lf 65424767508503) (lf 7600977387255553949740) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254355) (lf 129753177489476) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827243729007) (lf 909805195020681230) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 117110136348821) (lf 963872585039921176) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341871) (lf 981897980947415118) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356819) (lf 76974940848136) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490073) (lf 91269397528596) (lf 3490073) (lf 3490073))) (node (node (lf 17044242358287) (lf 963872585308356636) (lf 17044242358287) (lf 17044242358287)) (node (lf 1646665) (lf 725162012774154252) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 909801896486141960) (lf 1712289) (lf 1712289)) (node (lf 3162451) (lf 9002902903167637831702) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271623) (lf 7600761199080276983824) (lf 8781713119864653971494) (lf 13745036271623)) (node (lf 97318524477583) (lf 9298122870339612098590) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965201) (lf 141303216979994) (lf 7583965201) (lf 7583965201)) (node (lf 69826975031351) (lf 891789696731480076) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 96217938911371) (lf 6420223625954293252120) (lf 1126030756914511940) (lf 96217938911371)) (node (lf 1107989974220062870) (lf 1080966176828162094) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441649815) (lf 1157555959406379078) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056895) (lf 1071934784022134798) (lf 1056895) (lf 1056895))) (node (node (lf 10256777031044749778950) (lf 7896161310237346398232) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1056829) (lf 7822347338732888768584) (lf 1056829) (lf 1056829)) (node (lf 6241755165) (lf 8781289765007005958152) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 9932668948) (lf 3227943) (lf 3227943))) (node (node (lf 999903581619609742) (lf 8855364982673246896156) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 181425459003467) (lf 1098966829160628236) (lf 181425459003467) (lf 181425459003467)) (node (lf 68727060930637) (lf 9076707886164538376200) (lf 68727060930637) (lf 68727060930637)) (node (lf 3318163) (lf 891803990382395418) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187435657) (lf 7379472327789397770256) (lf 1126008766681628722) (lf 110511187435657)) (node (lf 3288670225) (lf 981886984623177768) (lf 3288670225) (lf 3288670225)) (node (lf 185823505596499) (lf 11141128230) (lf 185823505596499) (lf 185823505596499)) (node (lf 13872528070710125068344) (lf 9002920912068589207564) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 82209907429036952849055752) (lf 7527046284777389129752) (lf 115462277578826) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 9150548926545760272430) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 17248698450) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 9002920913168100835342) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462613) (lf 7895918118056491204636) (lf 101715094462613) (lf 101715094462613)) (node (lf 2105529) (lf 7896161339924160348238) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 7453160220494521352200) (lf 6376087583) (lf 6376087583)) (node (lf 3227955) (lf 135249863294996) (lf 3227955) (lf 3227955))) (node (node (lf 1474732) (lf 7379454321087469649950) (lf 1474732) (lf 1474732)) (node (lf 59928551661581) (lf 10805690382) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574799) (lf 639588116256112652) (lf 69826572574799) (lf 69826572574799)) (node (lf 3482023) (lf 111055641018394) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 4630585349) (lf 3375485) (lf 891803990382493734) (lf 4630585349)) (node (lf 97318121824393) (lf 7600878300367170224158) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028197556239) (lf 17248190484) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192107185) (lf 675616914483101708) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 42334217805837) (lf 8855391997673941401616) (lf 909835981346619460) (lf 42334217805837)) (node (lf 64324987412501) (lf 9298122875837170237480) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530389) (lf 134151224066098) (lf 119311307530389) (lf 119311307530389)) (node (lf 114852675792889672658419804) (lf 675618012786769934) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182981046451145187332) (lf 7527091320773662916632) (lf 134156257230956) (lf 10182981046451145187332)) (node (lf 16980091067) (lf 9371909859828724056118) (lf 16980091067) (lf 16980091067)) (node (lf 52232909840411) (lf 1157562559160598638) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490065) (lf 747678904554307604) (lf 3490065) (lf 3490065))) (node (node (lf 51131384569883) (lf 837768497206820892) (lf 51131384569883) (lf 51131384569883)) (node (lf 1468220762757857351) (lf 88519813251080) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 9002758780282980319240) (lf 1827033) (lf 1827033)) (node (lf 3293511) (lf 1107967979624480790) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 6715299469142098378768) (lf 8707755006783841157158) (lf 9597689991)) (node (lf 12684992653) (lf 7600959365160463040542) (lf 12684992653) (lf 12684992653)) (node (lf 8781587041621250719886) (lf 91270269943834) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104933028021) (lf 91268860657676) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 25840603766799) (lf 6715326495137909162008) (lf 1098993765584617540) (lf 25840603766799)) (node (lf 65424633258023) (lf 9372026947921477763116) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470487) (lf 134151224066116) (lf 52232641470487) (lf 52232641470487)) (node (lf 115457138711701987074490430) (lf 747675608032788494) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 954862087519248530) (lf 7822320290746845429784) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819325087) (lf 981902378993926230) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253867210) (lf 9224002615577585745928) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 9076545763175022510100) (lf 3277083) (lf 3277083))) (node (node (lf 52228882915343) (lf 1135009371148746780) (lf 52228882915343) (lf 52228882915343)) (node (lf 12101460473106039095304) (lf 1157516373094875148) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 958533) (lf 1071931485487398920) (lf 958533) (lf 958533)) (node (lf 3293523) (lf 9002920917566147346454) (lf 3293523) (lf 3293523)))) (node (node (node (lf 22541666164741) (lf 6420178585559972954128) (lf 115454224400434) (lf 22541666164741)) (node (lf 131403384938639) (lf 9297942731852075089960) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 141303753916442) (lf 14027448465) (lf 14027448465)) (node (lf 17114800375) (lf 1062926485121695756) (lf 17114800375) (lf 17114800375))) (node (node (lf 7600842263877932630150) (lf 7379454317788934766616) (lf 111063962566726) (lf 7600842263877932630150)) (node (lf 8120639543) (lf 7600959373956556062766) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 13557309514) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105599) (lf 909805195021025294) (lf 2105599) (lf 2105599))) (node (node (lf 6715326495144419672198) (lf 9150548914451132366872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 96718788214909369626001440) (lf 8855392028460266979400) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 5534689829625983565832) (lf 16980353243) (lf 16980353243)) (node (lf 3457321) (lf 1125981278890917908) (lf 3457321) (lf 3457321))) (node (node (lf 270365) (lf 8855392004271011168284) (lf 270365) (lf 270365)) (node (lf 120410282221707) (lf 725160913396727822) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315497005) (lf 129751499767816) (lf 7315497005) (lf 7315497005)) (node (lf 3473761) (lf 1071947978161569818) (lf 3473761) (lf 3473761)))) (node (node (node (lf 900803498022609030) (lf 7600842263873569800208) (lf 1098989367538040882) (lf 900803498022609030)) (node (lf 11879702697) (lf 7896107275837910876200) (lf 11879702697) (lf 11879702697)) (node (lf 120410953375891) (lf 1071947981584711718) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410180837560) (lf 130851279847436) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7674566190327676371080) (lf 837765198403452952) (lf 134153975529546) (lf 7674566190327676371080)) (node (lf 12752224443) (lf 9372062977818008420398) (lf 12752224443) (lf 12752224443)) (node (lf 8120901657) (lf 1157562557281550418) (lf 8120901657) (lf 8120901657)) (node (lf 3416479) (lf 9076743918260092289038) (lf 3416479) (lf 3416479))) (node (node (lf 6789122479188201341064) (lf 837761900136955932) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9445588753034933305504) (lf 8855401038958056620110) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 8781325793804024987656) (lf 8523604047) (lf 8523604047)) (node (lf 3391797) (lf 82466727739414) (lf 3391797) (lf 3391797))) (node (node (lf 1324083581899038726) (lf 9150341752166807830558) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 130306155323595) (lf 1071945231530573838) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648379043718479918) (lf 78074720927756) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3252619) (lf 130849266237466) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 9592613174099549683717) (lf 3473789) (lf 1071947978161668134) (lf 9592613174099549683717)) (node (lf 19998818348) (lf 9371765731446508404766) (lf 19998818348) (lf 19998818348)) (node (lf 114912858300615) (lf 1107974028952256532) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011597390000) (lf 9002686724887965515788) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 95117487743115) (lf 5829873772398985314328) (lf 1098987168514752580) (lf 95117487743115)) (node (lf 16443187381) (lf 837765199745630252) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771093) (lf 108856349327393) (lf 134704738771093) (lf 134704738771093)) (node (lf 139105067245805) (lf 82472901722126) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99516071190675) (lf 8043600154838469885976) (lf 135255903092846) (lf 99516071190675)) (node (lf 12684992669) (lf 954873084648259656) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 5460866824533992112136) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293461) (lf 9932324884) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736230924) (lf 7822239228152575868956) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393167559) (lf 945844441561317384) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 891787497708077064) (lf 1810649) (lf 1810649)) (node (lf 3244363) (lf 10066886678) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134610055) (lf 7895891089861657165840) (lf 9224281855247157641254) (lf 10134610055)) (node (lf 1433647) (lf 8855337962174994251806) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 108862456250394) (lf 1712209) (lf 1712209)) (node (lf 138555110105268) (lf 76970377756684) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 9961448981879765196806) (lf 7600770210677578252312) (lf 15972810820) (lf 9961448981879765196806)) (node (lf 65424633159703) (lf 7600878309163263246382) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 909835987185123398) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204578824415) (lf 91268994875406) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 30238650343447) (lf 9298059816646293913624) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 1080983769819512922) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 6124958618387998687240) (lf 6241869909) (lf 6241869909)) (node (lf 3391773) (lf 945837291111596052) (lf 3391773) (lf 3391773))) (node (node (lf 52231030431767) (lf 7822320292945868685340) (lf 52231030431767) (lf 52231030431767)) (node (lf 972891882211819656) (lf 909815644810723340) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2023623) (lf 108860778528776) (lf 2023623) (lf 2023623)) (node (lf 3424597) (lf 129752439291926) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852274697) (lf 6420223621556246741008) (lf 134148203774002) (lf 40133852274697)) (node (lf 1071961176731410574) (lf 7822239234749645635624) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948553) (lf 891803996489564198) (lf 16174948553) (lf 16174948553)) (node (lf 136905775308983) (lf 1125976880844406796) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1187857) (lf 7895963151853741735960) (lf 129755660517446) (lf 1187857)) (node (lf 8120639529) (lf 8855337970971087274030) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 1157554860163170378) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 1098956382189158414) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551489900678) (lf 6198817663272125448220) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564833) (lf 9298239987019668127816) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 8707529810309797806088) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 8707773011286746021908) (lf 3309867) (lf 3309867))) (node (node (lf 1319069) (lf 9298122869240100470812) (lf 1319069) (lf 1319069)) (node (lf 113263389532298) (lf 747686058359308302) (lf 113263389532298) (lf 113263389532298)) (node (lf 132507057627309) (lf 137448081276936) (lf 132507057627309) (lf 132507057627309)) (node (lf 3211631) (lf 4563812378) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9597722763) (lf 7896026197850478526480) (lf 1071972167417741362) (lf 9597722763)) (node (lf 11879686289) (lf 9298059825442386935848) (lf 11879686289) (lf 11879686289)) (node (lf 119861130453138) (lf 1157560355305472038) (lf 119861130453138) (lf 119861130453138)) (node (lf 207816154374234) (lf 9076870017950147264524) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 10134659219) (lf 7822203197156533583896) (lf 9224471026222716846154) (lf 10134659219)) (node (lf 16778756283) (lf 981886985428484148) (lf 16778756283) (lf 16778756283)) (node (lf 14564384921) (lf 17248927854) (lf 14564384921) (lf 14564384921)) (node (lf 3547567) (lf 135249460641806) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161560200) (lf 7895963154052764991516) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5704851525) (lf 9298122900026426048596) (lf 5704851525) (lf 5704851525)) (node (lf 14967070927) (lf 74770146344968) (lf 14967070927) (lf 14967070927)) (node (lf 3408193) (lf 747680006079299606) (lf 3408193) (lf 3408193))) (node (node (lf 96218610196615) (lf 7527046288075924013086) (lf 96218610196615) (lf 96218610196615)) (node (lf 130305886871693) (lf 1157560353694859278) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194287) (lf 666609712409772044) (lf 16175194287) (lf 16175194287)) (node (lf 3408249) (lf 13288128538) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 17314136068) (lf 3539321) (lf 15972810778) (lf 17314136068)) (node (lf 12282355879) (lf 8855220868584682405918) (lf 12282355879) (lf 12282355879)) (node (lf 8707854109071898132620) (lf 88520618557460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040714415) (lf 7748299120674179547148) (lf 16040714415) (lf 16040714415))) (node (node (lf 42332338626565) (lf 7527172381168909221904) (lf 16509747250) (lf 42332338626565)) (node (lf 168228903354419) (lf 9371873823335123632168) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327135158293) (lf 111061479538738) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144052860663316666) (lf 7305577264003856629774) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 15944596496389) (lf 6715425574329711493144) (lf 137453047332946) (lf 15944596496389)) (node (lf 8389107765) (lf 9371846809433940754486) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 16778535034) (lf 14564270233) (lf 14564270233)) (node (lf 3326221) (lf 675621312529612820) (lf 3326221) (lf 3326221))) (node (node (lf 155037179559963) (lf 7600833263271384809500) (lf 155037179559963) (lf 155037179559963)) (node (lf 5167947781) (lf 9372081028500401651824) (lf 5167947781) (lf 5167947781)) (node (lf 14967038111) (lf 1098953083653931016) (lf 14967038111) (lf 14967038111)) (node (lf 3178821) (lf 9002758787979561713686) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 11140628518) (lf 4764803079)) (node (lf 1417261) (lf 963872585442574366) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 891801246972297238) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131093) (lf 891789696731136012) (lf 8121131093) (lf 8121131093))) (node (node (lf 112711552966797) (lf 7600761203478323494936) (lf 1071967769371164740) (lf 112711552966797)) (node (lf 1499191) (lf 981886984891613228) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716052) (lf 141300800766020) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9445872513900345000124) (lf 78068681228302) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99516339658901) (lf 918836588766134296) (lf 9003083094431732973676) (lf 99516339658901)) (node (lf 4228309023) (lf 981896881435787340) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 7305541231908302716936) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326231) (lf 7305658332095684329492) (lf 3326231) (lf 3326231))) (node (node (lf 990895282853224588) (lf 918836589034569756) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 118211393151111) (lf 725157614727577612) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105561) (lf 1107960283043086344) (lf 2105561) (lf 2105561)) (node (lf 3457357) (lf 7748524306153106620438) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13356032135) (lf 6715317483540607893520) (lf 134151559610406) (lf 13356032135)) (node (lf 4228243471) (lf 7896134291938117009438) (lf 4228243471) (lf 4228243471)) (node (lf 5436448785) (lf 2105370) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511255) (lf 1071933684510507020) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 96216999387271) (lf 9150296712871999160344) (lf 1108015258624950340) (lf 96216999387271)) (node (lf 1107989974287310998) (lf 927843789497286702) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441748167) (lf 1062958374515998790) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445881521099197104318) (lf 945833992576712718) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47832447049751) (lf 9150512885654113337368) (lf 47832447049751) (lf 47832447049751)) (node (lf 516153) (lf 1144046259230720112) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 7748272096877392019464) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 891794094777991188) (lf 3490079) (lf 3490079))) (node (node (lf 855771900802154638) (lf 8043699236229295472668) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1663051) (lf 1157554856002420748) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 8707773004689676255240) (lf 8389533805) (lf 8389533805)) (node (lf 3539287) (lf 9076870023447705403414) (lf 3539287) (lf 3539287)))) (node (node (node (lf 79791760605869319544422404) (lf 7895963147455695224848) (lf 13288128562) (lf 79791760605869319544422404)) (node (lf 3288719377) (lf 9371765736944066543656) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 1157540564095877158) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 7748542315054057996300) (lf 2039929) (lf 2039929))) (node (node (lf 44533509398537) (lf 9371702677753190219800) (lf 9076861042636729712710) (lf 44533509398537)) (node (lf 16711622839) (lf 9298086850338686091310) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 1157560357721391178) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 8707754993589701623822) (lf 3260675) (lf 3260675))) (node (node (lf 84628054252200188107210760) (lf 7379409283991684235292) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105533) (lf 9298140910026889052236) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 675614714251886600) (lf 6376087639) (lf 6376087639)) (node (lf 3457325) (lf 129752305074196) (lf 3457325) (lf 3457325))) (node (node (lf 12081004712) (lf 6641584558137745408030) (lf 12081004712) (lf 12081004712)) (node (lf 42336231399437) (lf 909815644944941070) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371571884) (lf 9224470989938833129480) (lf 138554371571884) (lf 138554371571884)) (node (lf 3408241) (lf 135247849472026) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 9799024774) (lf 3277179) (lf 1108016358136594458) (lf 9799024774)) (node (lf 11879653543) (lf 837769596852682782) (lf 11879653543) (lf 11879653543)) (node (lf 61028331806795) (lf 909815645347594260) (lf 61028331806795) (lf 61028331806795)) (node (lf 111225898279995991998988336) (lf 9224038646573628030988) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 24740957888517) (lf 8855337954478412857360) (lf 1099009158747635762) (lf 24740957888517)) (node (lf 1482805) (lf 8043744278822639026216) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 2105394) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727732084845) (lf 9076464695083194810382) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46732801155093) (lf 7896017195049270280216) (lf 9076897078030818508882) (lf 46732801155093)) (node (lf 12685107381) (lf 9298086854736732602422) (lf 12685107381) (lf 12685107381)) (node (lf 51133398212635) (lf 1157560360003092588) (lf 51133398212635) (lf 51133398212635)) (node (lf 3408145) (lf 82473304375316) (lf 3408145) (lf 3408145))) (node (node (lf 51129237069845) (lf 7600842270470639566876) (lf 51129237069845) (lf 51129237069845)) (node (lf 47834058006599) (lf 725160912994074632) (lf 47834058006599) (lf 47834058006599)) (node (lf 761937) (lf 7305658325498614562824) (lf 761937) (lf 761937)) (node (lf 3211591) (lf 909809593067388950) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617434119) (lf 5756068777307456864272) (lf 1125991174495567910) (lf 2617434119)) (node (lf 11068532865974057410572) (lf 1135009371282964510) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 122609439662223) (lf 1062938032812687382) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727329169461) (lf 747674507313201164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918828892453707914) (lf 6346391613663047041048) (lf 14093533252) (lf 918828892453707914)) (node (lf 34638307680295) (lf 7822347323339725979692) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587159) (lf 141303082745924) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138711704186634747966) (lf 9529671694) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 810733705035423890) (lf 981886983549435928) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8523341855) (lf 1135020368278290510) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 8707493781512778776584) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522841) (lf 8707610881700160389140) (lf 3522841) (lf 3522841))) (node (node (lf 34636696870935) (lf 981886983817871388) (lf 34636696870935) (lf 34636696870935)) (node (lf 44535120453701) (lf 88520081489932) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445732885817342951584) (lf 945830694041976840) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195219) (lf 9076689879462610255894) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13745036271621) (lf 7822122127965194256400) (lf 9076870032243798425638) (lf 13745036271621)) (node (lf 131403519221927) (lf 7379481348182792060968) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448525) (lf 134151224066074) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537923153974) (lf 909804095509397516) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 113810124955787) (lf 6641584554839210524696) (lf 1108019656671526980) (lf 113810124955787)) (node (lf 1515577) (lf 1135009372356706350) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 1107994370789785670) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056893) (lf 1107963581577969678) (lf 1056893) (lf 1056893))) (node (node (lf 10256777044238889312262) (lf 8855392002071987912728) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 466993) (lf 8855365006862502707272) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 9002650693891923230728) (lf 8389369885) (lf 8389369885)) (node (lf 3260711) (lf 1062930883168206868) (lf 3260711) (lf 3260711))) (node (node (lf 8191210140627843072142) (lf 9298086840443081441308) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 181425459019851) (lf 1157559254048997388) (lf 181425459019851) (lf 181425459019851)) (node (lf 68727060930605) (lf 115457848393736) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375457) (lf 909818389160312858) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110512261177481) (lf 9371720687753653223440) (lf 945866977925742642) (lf 110512261177481)) (node (lf 7583703081) (lf 7527172394363048755240) (lf 7583703081) (lf 7583703081)) (node (lf 120410953392339) (lf 17248337958) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554777) (lf 115458116829196) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 79724190736521) (lf 7895981166252251250712) (lf 9076743951245441122378) (lf 79724190736521)) (node (lf 12416524441) (lf 9371909855430677545006) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 1157554860700041298) (lf 5973385241) (lf 5973385241)) (node (lf 3326211) (lf 115458251046926) (lf 3326211) (lf 3326211))) (node (node (lf 101715094462601) (lf 9297870667660967264284) (lf 101715094462601) (lf 101715094462601)) (node (lf 1450145) (lf 8855392031758801862734) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 7748308125674411048968) (lf 6376054863) (lf 6376054863)) (node (lf 3277107) (lf 137448886583316) (lf 3277107) (lf 3277107))) (node (node (lf 1368103) (lf 7527028273677414498334) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 17248141326) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574767) (lf 639588117464072204) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506545) (lf 115454224400410) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1409392645) (lf 3391869) (lf 909818389160411174) (lf 1409392645)) (node (lf 11879653513) (lf 7822239229252087496734) (lf 11879653513) (lf 11879653513)) (node (lf 52232104501263) (lf 1062938032678469652) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153054011731837104) (lf 7748308127873434304524) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 9887797112474236461060) (lf 9371900831738748370960) (lf 945864778902454340) (lf 9887797112474236461060)) (node (lf 11363464596172608782356) (lf 9371909852132142661672) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 134705007206611) (lf 134149076582450) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672658288700) (lf 675618013994729486) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182981059645284720644) (lf 7600878297068635340824) (lf 135255768875116) (lf 10182981059645284720644)) (node (lf 12685058221) (lf 9372026953419035902006) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195803) (lf 1108019659557224564) (lf 67626341195803) (lf 67626341195803)) (node (lf 3522833) (lf 81367216111636) (lf 3522833) (lf 3522833))) (node (node (lf 85835946946058649289785356) (lf 7822230220953321111580) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1468216364308684806) (lf 88519813398536) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1827025) (lf 9076545756577952743432) (lf 1827025) (lf 1827025)) (node (lf 3342663) (lf 891795194289618966) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 7379382255796850196496) (lf 9002902911963730853926) (lf 10134560903)) (node (lf 15906349229) (lf 7822320294045380313118) (lf 15906349229) (lf 15906349229)) (node (lf 8781650092566125297806) (lf 10804936730) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641074869) (lf 8707610877302113878028) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 43432789811215) (lf 837756402310299672) (lf 1108000964973576260) (lf 43432789811215)) (node (lf 65424633258007) (lf 9372080991117006307372) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 135250735710276) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578889967) (lf 7305658328797149446158) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 954862087519273109) (lf 7896107267041817853976) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 17114325179) (lf 1117010367815286870) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967399051474) (lf 5460875831733246869512) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293467) (lf 81368424267796) (lf 3293467) (lf 3293467))) (node (node (lf 52231030431771) (lf 1144016570403504156) (lf 52231030431771) (lf 52231030431771)) (node (lf 114912455614601) (lf 88520081686540) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023663) (lf 1098953083654275080) (lf 2023663) (lf 2023663)) (node (lf 3342675) (lf 9076707893861119770646) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40133852209157) (lf 837756401773428752) (lf 557106) (lf 40133852209157)) (node (lf 855780697969049742) (lf 6715425583125804515368) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432137) (lf 137449758998554) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672215) (lf 1071933684510654476) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7600842271574581174410) (lf 7527028270378879615000) (lf 8781560015069509140550) (lf 7600842271574581174410)) (node (lf 3825639449) (lf 7822320302841473335342) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 17248632906) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105597) (lf 945833992576860174) (lf 2105597) (lf 2105597))) (node (node (lf 7895918115861830975622) (lf 9298122867041077215256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 9298113886230101524552) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 666607516205088776) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 7748524305053594992660) (lf 3195179) (lf 3195179))) (node (node (lf 270361) (lf 9298113862040845713436) (lf 270361) (lf 270361)) (node (lf 120410416439435) (lf 725162012908371982) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792233005) (lf 130851011411976) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490145) (lf 1098969576328445978) (lf 3490145) (lf 3490145)))) (node (node (node (lf 900812294115631238) (lf 7822203192758487072784) (lf 1107996566926999602) (lf 900812294115631238)) (node (lf 11879702673) (lf 8043681228427855724584) (lf 11879702673) (lf 11879702673)) (node (lf 119861130461395) (lf 1157555957258895398) (lf 119861130461395) (lf 119861130461395)) (node (lf 2056315) (lf 134149814779916) (lf 2056315) (lf 2056315))) (node (node (lf 7674638256168252850316) (lf 7379481339386699038744) (lf 135253487173706) (lf 7674638256168252850316)) (node (lf 137451705696443) (lf 9371765743541136310324) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384981) (lf 15839010924) (lf 14564384981) (lf 14564384981)) (node (lf 3449251) (lf 129751902421006) (lf 3449251) (lf 3449251))) (node (node (lf 7969714099905612644488) (lf 7379454319987958022172) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412161093) (lf 9371909873022863589454) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 9002686722688942260232) (lf 6375989279) (lf 6375989279)) (node (lf 3424565) (lf 945838390623027222) (lf 3424565) (lf 3424565))) (node (node (lf 1324087979945549830) (lf 9297915704756752678942) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 114912724082829) (lf 1157555955648282638) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740299874350) (lf 8781289767206029213708) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3277175) (lf 134148203773978) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1105927) (lf 3506557) (lf 1107976775717503014) (lf 1105927)) (node (lf 19998818348) (lf 900822190659272734) (lf 19998818348) (lf 19998818348)) (node (lf 131405666967755) (lf 1125988427461771284) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 9076473701182937939980) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049483) (lf 6420169582758764707864) (lf 1107994367903711300) (lf 95118293049483)) (node (lf 12685058197) (lf 7600842279266732589100) (lf 12685058197) (lf 12685058197)) (node (lf 134705007206549) (lf 108862456250436) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067245789) (lf 8707538820807587446798) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 117108257235091) (lf 9150404799263056248856) (lf 137454926381166) (lf 117108257235091)) (node (lf 16980091053) (lf 963880283903017032) (lf 16980091053) (lf 16980091053)) (node (lf 67626072629275) (lf 5534653800828964536328) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326229) (lf 1062930883167862804) (lf 3326229) (lf 3326229))) (node (node (lf 121506572181645) (lf 7896026204447548293148) (lf 121506572181645) (lf 121506572181645)) (node (lf 13893181639) (lf 10805641224) (lf 13893181639) (lf 13893181639)) (node (lf 1810641) (lf 909801896485994504) (lf 1810641) (lf 1810641)) (node (lf 3260747) (lf 1062931982679834646) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208351879) (lf 9297843639466133225488) (lf 115459861659686) (lf 11208351879)) (node (lf 3288719399) (lf 9150485867354883948574) (lf 3288719399) (lf 3288719399)) (node (lf 5436465229) (lf 141300800765978) (lf 5436465229) (lf 5436465229)) (node (lf 136355885252788) (lf 891789696731332620) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 9961593105863934074886) (lf 7822131139562495524888) (lf 16375513156) (lf 9961593105863934074886)) (node (lf 105015642742935) (lf 7896026214343152943150) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907479) (lf 1157536168196784198) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204578824383) (lf 8781397854696597929998) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 47830836387863) (lf 9371846792941266337816) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226783) (lf 1117012566838542426) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 639585917232857096) (lf 6241869901) (lf 6241869901)) (node (lf 3440925) (lf 9932521492) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614550765582) (lf 7896107269240841109532) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114362699792520) (lf 1157536164304470028) (lf 114362699792520) (lf 114362699792520)) (node (lf 2023591) (lf 8707754990291166740488) (lf 2023591) (lf 2023591)) (node (lf 3490133) (lf 130851950936086) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926016521) (lf 6715371526736136437776) (lf 135247849619506) (lf 40134926016521)) (node (lf 8781505959783715618958) (lf 7896026211044618059816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399313) (lf 1157533967026012198) (lf 14027399313) (lf 14027399313)) (node (lf 17114783959) (lf 7748524300655548481548) (lf 17114783959) (lf 17114783959))) (node (node (lf 9346855575561) (lf 8043537104443686584344) (lf 130855172161606) (lf 9346855575561)) (node (lf 8120639513) (lf 9150485876150976970798) (lf 8120639513) (lf 8120639513)) (node (lf 8191327264458147414166) (lf 1071967772794011722) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 1107963581578117134) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551422750854) (lf 6346391615862070296604) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2105535) (lf 8855365009061525962828) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 8781316786604770230280) (lf 16980353229) (lf 16980353229)) (node (lf 3326251) (lf 9002920916466635718676) (lf 3326251) (lf 3326251))) (node (node (lf 1319065) (lf 9371909845535072895004) (lf 1319065) (lf 1319065)) (node (lf 119860459298954) (lf 88520215904270) (lf 119860459298954) (lf 119860459298954)) (node (lf 139104127393965) (lf 8781713103371979554824) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244399) (lf 108856349179930) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13624254603) (lf 9371765723749927010320) (lf 1126015363751493682) (lf 13624254603)) (node (lf 16174686381) (lf 7822347321140702724136) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 1125991177113255974) (lf 1744981) (lf 1744981)) (node (lf 139105067032763) (lf 5534689832924518449166) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14161191059) (lf 7895990173451506008088) (lf 129756465823826) (lf 14161191059)) (node (lf 16778772667) (lf 900822192269885494) (lf 16778772667) (lf 16778772667)) (node (lf 14564368585) (lf 16375881844) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 137448483930126) (lf 3383707) (lf 3383707))) (node (node (lf 50029859676187) (lf 9297915703657241051164) (lf 50029859676187) (lf 50029859676187)) (node (lf 46734143692805) (lf 9371909876321398472788) (lf 46734143692805) (lf 46734143692805)) (node (lf 17114587355) (lf 74771354304520) (lf 17114587355) (lf 17114587355)) (node (lf 3473729) (lf 7305658333195195957270) (lf 3473729) (lf 3473729))) (node (node (lf 11745435815) (lf 6715398556030482104350) (lf 11745435815) (lf 11745435815)) (node (lf 130306155323533) (lf 1157562552718147598) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735759) (lf 6124985642184786214924) (lf 140203907735759) (lf 140203907735759)) (node (lf 3424633) (lf 13556596762) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 1138823) (lf 3187075) (lf 16375513114) (lf 1138823)) (node (lf 819750800968704134) (lf 837768497341038622) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1062970472298815628) (lf 81372517908500) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140203773255855) (lf 81373255860236) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 24740957921293) (lf 7600959357463881646096) (lf 16778215474) (lf 24740957921293)) (node (lf 168228903354419) (lf 7896161319033439420456) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327135043605) (lf 141300800766002) (lf 64327135043605) (lf 64327135043605)) (node (lf 138555311210682) (lf 7453151216593801478158) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 29139004497941) (lf 837768496938385432) (lf 8781713144053909782610) (lf 29139004497941)) (node (lf 4094009373) (lf 9371864823832450269238) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 17249026170) (lf 16711884953) (lf 16711884953)) (node (lf 3211535) (lf 7305586274501646270484) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 7895981168451274506268) (lf 1286173) (lf 1286173)) (node (lf 5704818693) (lf 141303082745889) (lf 5704818693) (lf 5704818693)) (node (lf 17114587343) (lf 1107960283042889736) (lf 17114587343) (lf 17114587343)) (node (lf 3227973) (lf 9076545764274534137878) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543626759) (lf 3441023) (lf 1062940778772856870) (lf 1543626759)) (node (lf 3288702989) (lf 981886983952089118) (lf 3288702989) (lf 3288702989)) (node (lf 131406606491851) (lf 909815645481811990) (lf 131406606491851) (lf 131406606491851)) (node (lf 66528305913909) (lf 9395453964) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 774704907479523466) (lf 7822122132363240767512) (lf 1098989367538040900) (lf 774704907479523466)) (node (lf 31339772796951) (lf 1135009372222488620) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 115459526115396) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 78069889187854) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 117108525703317) (lf 927843788020891672) (lf 9076870070726705397868) (lf 117108525703317)) (node (lf 8523341879) (lf 1080976073238118476) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139083) (lf 7453115184498247565320) (lf 138003542139083) (lf 138003542139083)) (node (lf 3408153) (lf 7453232284685629177876) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615890572) (lf 927843788289327132) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893165191) (lf 1157503178955145228) (lf 13893165191) (lf 13893165191)) (node (lf 1777825) (lf 1125974681821003784) (lf 1777825) (lf 1777825)) (node (lf 3490125) (lf 108861718052886) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7305658333200028598407) (lf 837755302261784592) (lf 135251071254566) (lf 7305658333200028598407)) (node (lf 7449468943) (lf 7896161313535881281566) (lf 7449468943) (lf 7449468943)) (node (lf 7583965257) (lf 129753177489434) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511223) (lf 1107962482066341900) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 113809185431687) (lf 9297870665461944008728) (lf 1099009158747635780) (lf 113809185431687)) (node (lf 1107986675685179542) (lf 963872586516316206) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804250415315) (lf 1157554859894734918) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445881518900173848766) (lf 9529868302) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 47832446984199) (lf 9298086838244058185752) (lf 47832446984199) (lf 47832446984199)) (node (lf 516145) (lf 1144050657277231224) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 78074452492296) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 909808493555908628) (lf 3522847) (lf 3522847))) (node (node (lf 999887088878010510) (lf 9298077833243826683932) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 50033081294923) (lf 1071945231396356108) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584194637) (lf 8781559980984648679432) (lf 7584194637) (lf 7584194637)) (node (lf 3359067) (lf 91262820859930) (lf 3359067) (lf 3359067)))) (node (node (node (lf 92918464454791) (lf 9297915697060171284496) (lf 1071965570347876402) (lf 92918464454791)) (node (lf 3288702993) (lf 900822191330361384) (lf 3288702993) (lf 3288702993)) (node (lf 185823237144659) (lf 11140382753) (lf 185823237144659) (lf 185823237144659)) (node (lf 113643749955258445950812216) (lf 111060070252556) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 82209907429036952849072140) (lf 837764098891808792) (lf 9003083073541012045894) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 9371873826633658515502) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 1157562556744679498) (lf 8120901719) (lf 8120901719)) (node (lf 3285391) (lf 111060204470286) (lf 3285391) (lf 3285391))) (node (node (lf 84628054252200188107194376) (lf 7600770212876601507868) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515697) (lf 9372026965513663807564) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 675614715459846152) (lf 6376087631) (lf 6376087631)) (node (lf 3506477) (lf 130851816718356) (lf 3506477) (lf 3506477))) (node (node (lf 1409192) (lf 6715371534432717832222) (lf 1409192) (lf 1409192)) (node (lf 59928551710733) (lf 1157536164438687758) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399170220) (lf 5460875833932270125068) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3441009) (lf 137447141163034) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 872488965) (lf 3309947) (lf 1126034055449444378) (lf 872488965)) (node (lf 12416524455) (lf 7379517371482252951582) (lf 12416524455) (lf 12416524455)) (node (lf 61028197556295) (lf 945844442366623764) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323012656) (lf 6124994649384040972300) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 42333143932933) (lf 8043699229632225706000) (lf 1108016358136594482) (lf 42333143932933)) (node (lf 31339638579221) (lf 8855401018067335692328) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400518164) (lf 141303082745906) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727732084797) (lf 675618011176157198) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 46732801122309) (lf 837769596450029592) (lf 9224471030620763357266) (lf 46732801122309)) (node (lf 12685107373) (lf 7896161326730020814902) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978075) (lf 1157562559026380908) (lf 67626206978075) (lf 67626206978075)) (node (lf 3440913) (lf 8781325800401094754324) (lf 3440913) (lf 3440913))) (node (node (lf 33537051025421) (lf 7895990175650529263644) (lf 33537051025421) (lf 33537051025421)) (node (lf 47833655336967) (lf 725162012505718792) (lf 47833655336967) (lf 47833655336967)) (node (lf 1056861) (lf 91268592222216) (lf 1056861) (lf 1056861)) (node (lf 3227975) (lf 10066739222) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764917767) (lf 5829855753602429288464) (lf 7748524314949199642662) (lf 4764917767)) (node (lf 11879686285) (lf 1144016570537721886) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092566125297862) (lf 1157554856673509398) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852433461) (lf 747674508521160716) (lf 7852433461) (lf 7852433461))) (node (node (lf 918828892453732493) (lf 6420178589958019465240) (lf 1062964968028782660) (lf 918828892453732493)) (node (lf 34638307680279) (lf 7896161321232462676012) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106488855) (lf 130850541649988) (lf 48934106488855) (lf 48934106488855)) (node (lf 115457138711704186634616894) (lf 1071934784021938190) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 954848893111279762) (lf 7527172385566955733016) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819325111) (lf 1144027567533047886) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 9002641686692668473352) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195163) (lf 8781397857995132813332) (lf 3195163) (lf 3195163))) (node (node (lf 52228882915351) (lf 1080966175620202524) (lf 52228882915351) (lf 52228882915351)) (node (lf 48933166964805) (lf 141296639623180) (lf 48933166964805) (lf 48933166964805)) (node (lf 958573) (lf 9127362568) (lf 958573) (lf 958573)) (node (lf 3227987) (lf 111060741341206) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541129293829) (lf 9371648630159615164432) (lf 108856349327410) (lf 22541129293829)) (node (lf 105015105872015) (lf 7527055300772736909352) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 141303619682330) (lf 14027448521) (lf 14027448521)) (node (lf 1684412239320891446) (lf 945832893065232396) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 6420178585566483398790) (lf 6715371531134182948888) (lf 1126034055449444420) (lf 6420178585566483398790)) (node (lf 3825655861) (lf 1144016571611463726) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068499) (lf 1126008769299300422) (lf 135804653068499) (lf 135804653068499)) (node (lf 1056889) (lf 1125977980355887118) (lf 1056889) (lf 1056889))) (node (node (lf 10256777044239291965446) (lf 9298113859841822457880) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1056825) (lf 7896161336625625464904) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 9076437670186895654920) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 1071938082557165588) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 9371873816738053865500) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 1125988426924900364) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722466349) (lf 8707809033486695284744) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408225) (lf 945847186716147738) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110512261243017) (lf 837765197866582032) (lf 13556596786) (lf 110512261243017)) (node (lf 7583703057) (lf 7600959370658021179432) (lf 7583703057) (lf 7583703057)) (node (lf 118211795902611) (lf 1062940782329954342) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641107641) (lf 8707809035685718540300) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 97316511015053) (lf 6641611576436974796824) (lf 129755928952906) (lf 97316511015053)) (node (lf 16711622825) (lf 9371927869829187059758) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 1071972170840522834) (lf 8120901705) (lf 8120901705)) (node (lf 3350935) (lf 8707809036785230168078) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507017) (lf 9371657643955939688476) (lf 119307280507017) (lf 119307280507017)) (node (lf 2105521) (lf 9298113889528636407886) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 82472499068936) (lf 8523604055) (lf 8523604055)) (node (lf 3309875) (lf 9076870022348193775636) (lf 3309875) (lf 3309875))) (node (node (lf 30239724216359) (lf 7822176178857304195102) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114947084) (lf 1062938032275816462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856700463) (lf 7305550241306580729868) (lf 62129856700463) (lf 62129856700463)) (node (lf 3539313) (lf 557082) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 4630618117) (lf 3416479) (lf 945847186716246054) (lf 4630618117)) (node (lf 12416524425) (lf 7896026205547059920926) (lf 12416524425) (lf 12416524425)) (node (lf 61028197523471) (lf 1098966829697499156) (lf 61028197523471) (lf 61028197523471)) (node (lf 9445818464107209818288) (lf 82472767504396) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9887797121270329483268) (lf 9298122862643030704144) (lf 13288128580) (lf 9887797121270329483268)) (node (lf 11363716799950966136852) (lf 9298239969427482083368) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510330785941) (lf 135250735710258) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672121417788) (lf 7305586271203111387150) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182981059645553156100) (lf 7822239225953552613400) (lf 137454792163436) (lf 10182981059645553156100)) (node (lf 12685058205) (lf 9372062982216054931510) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 1157562559697469558) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178773) (lf 81368424071188) (lf 3178773) (lf 3178773))) (node (node (lf 85837127537679366701088780) (lf 837769596718465052) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1468220762355195910) (lf 891801246032773128) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2105567) (lf 9224119709167897591816) (lf 2105567) (lf 2105567)) (node (lf 3490121) (lf 909809593067536406) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11208302727) (lf 7600743184681767469072) (lf 7748542329347709157414) (lf 11208302727)) (node (lf 15906218125) (lf 7896107270340352737310) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092566125265038) (lf 10805084186) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664330421) (lf 8781397853597086302220) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 43433863553039) (lf 7379409281792660979736) (lf 1126015363751493700) (lf 43433863553039)) (node (lf 34638307581975) (lf 7379508373079091216430) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 135248588226628) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578889951) (lf 7453232281387094294542) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1237015) (lf 8855337958876459368472) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 1135024766324801622) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967399051466) (lf 5534662808028219293704) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3326235) (lf 891794094777843732) (lf 3326235) (lf 3326235))) (node (node (lf 34636696838159) (lf 7527172387765978988572) (lf 34636696838159) (lf 34636696838159)) (node (lf 119310502125705) (lf 88520081833996) (lf 119310502125705) (lf 119310502125705)) (node (lf 1958087) (lf 1107960283043233800) (lf 1958087) (lf 1958087)) (node (lf 3375445) (lf 115458787917846) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40134925950981) (lf 7379409277394614468624) (lf 129749620391986) (lf 40134925950981)) (node (lf 1071961176731410598) (lf 7379508369780556333096) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948557) (lf 91270270042150) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672183) (lf 1098955282677530636) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7600842271574581174406) (lf 7600815246673852039192) (lf 9002920943954426413126) (lf 7600842271574581174406)) (node (lf 8120639541) (lf 7896107279136445759534) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 1062960573539254346) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105593) (lf 9530015758) (lf 2105593) (lf 2105593))) (node (node (lf 7896026205551489900690) (lf 9371909843336049639448) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564857) (lf 8855401035659521736776) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 7305577260705321746440) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 108861583835156) (lf 3244331) (lf 3244331))) (node (node (lf 270353) (lf 9371900838335818137628) (lf 270353) (lf 270353)) (node (lf 119860593524939) (lf 88520215707662) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104396091597) (lf 134149546344456) (lf 139104396091597) (lf 139104396091597)) (node (lf 3514795) (lf 1107976775717404698) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652502150) (lf 8855220860888101011472) (lf 14093533234) (lf 900812294652502150)) (node (lf 16174686383) (lf 8855337967672552390696) (lf 16174686383) (lf 16174686383)) (node (lf 117661972979858) (lf 1098969579348983846) (lf 117661972979858) (lf 117661972979858)) (node (lf 69827377979483) (lf 135249326424076) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7674638256168252850312) (lf 7527055291976643887128) (lf 137452510462026) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 954865387664212020) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384969) (lf 17248911468) (lf 14564384969) (lf 14564384969)) (node (lf 3482023) (lf 130851414065166) (lf 3482023) (lf 3482023))) (node (node (lf 7969822190145161576596) (lf 7600815248872875294748) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5167980613) (lf 9298239990318203011150) (lf 5167980613) (lf 5167980613)) (node (lf 8523603999) (lf 9076473698983914684424) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 10066542614) (lf 3350935) (lf 3350935))) (node (node (lf 1324087980348203014) (lf 837764099294461982) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 130306960629963) (lf 1098966829294845966) (lf 130306960629963) (lf 130306960629963)) (node (lf 17114734831) (lf 9076437672385918910476) (lf 17114734831) (lf 17114734831)) (node (lf 3342711) (lf 135247849619482) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1006706695) (lf 3539325) (lf 1125991174495420454) (lf 1006706695)) (node (lf 19998818348) (lf 918836589168787486) (lf 19998818348) (lf 19998818348)) (node (lf 114912858300559) (lf 747686058896179222) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389599349) (lf 747674506507796492) (lf 8389599349) (lf 8389599349))) (node (node (lf 112710479093899) (lf 6715317487938654404632) (lf 1126008766681628740) (lf 112710479093899)) (node (lf 16443220149) (lf 8855220876281263800364) (lf 16443220149) (lf 16443220149)) (node (lf 1098999269854716114) (lf 108860308766788) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139105067180253) (lf 8781325797102559870990) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99516339626131) (lf 9297978751853001097240) (lf 135256305746036) (lf 99516339626131)) (node (lf 16980091037) (lf 981894682412531784) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961290) (lf 630578716367486984) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211543) (lf 1107966880112656404) (lf 3211543) (lf 3211543))) (node (node (lf 846764701413179532) (lf 9297978754052024352796) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 113812943986823) (lf 9127862280) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105565) (lf 9127215112) (lf 2105565) (lf 2105565)) (node (lf 3293515) (lf 1071939182068793366) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 5829873768000938803216) (lf 9224317884044176670758) (lf 13355835527)) (node (lf 4228243495) (lf 9298059819944828796958) (lf 4228243495) (lf 4228243495)) (node (lf 5436465225) (lf 115459526115354) (lf 5436465225) (lf 5436465225)) (node (lf 138554908508340) (lf 909804095509250060) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 9961593105864873598982) (lf 7895918115857467949080) (lf 16509747268) (lf 9961593105864873598982)) (node (lf 135801968320663) (lf 9150404811357684154414) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 945864784204152902) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578693311) (lf 78069889384462) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 47832447000599) (lf 7822347312344609701912) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 1135026965348057178) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 639585918440816648) (lf 8389369947) (lf 8389369947)) (node (lf 3473693) (lf 1062930883168059412) (lf 3473693) (lf 3473693))) (node (node (lf 105014031999119) (lf 8855337961075482624028) (lf 105014031999119) (lf 105014031999119)) (node (lf 118760746303624) (lf 945844441829752844) (lf 118760746303624) (lf 118760746303624)) (node (lf 1630375) (lf 9076689871766028861448) (lf 1630375) (lf 1630375)) (node (lf 3539285) (lf 134150485868566) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926082057) (lf 837761899331649552) (lf 137447141310514) (lf 40134926082057)) (node (lf 1071961176664227982) (lf 8043600163634562908200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948497) (lf 909818394999078950) (lf 16174948497) (lf 16174948497)) (node (lf 17114783927) (lf 108861046964236) (lf 17114783927) (lf 17114783927))) (node (node (lf 26939175854089) (lf 8855193843688383250456) (lf 134153707094086) (lf 26939175854089)) (node (lf 12416639157) (lf 7822347324439237607470) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 1157555959674814538) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 1125977980356034574) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 6420178592157042720796) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 9298086866831360507980) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 9076464691784659927048) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 9076707892761608142868) (lf 3375405) (lf 3375405))) (node (node (lf 1319057) (lf 9298239962830412316700) (lf 1319057) (lf 1319057)) (node (lf 119860593516682) (lf 88520216051726) (lf 119860593516682) (lf 119860593516682)) (node (lf 138554573168844) (lf 9003074032256896827400) (lf 138554573168844) (lf 138554573168844)) (node (lf 3285391) (lf 115454224252954) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624270987) (lf 918836588229263376) (lf 15838576690) (lf 13624270987)) (node (lf 11879653521) (lf 7896134297435675148328) (lf 11879653521) (lf 11879653521)) (node (lf 51132995625029) (lf 1157562554328760358) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578660539) (lf 6124985643284297842702) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14161207443) (lf 8043564126041450856472) (lf 130855977467986) (lf 14161207443)) (node (lf 1548349) (lf 963872587053187126) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 17248977012) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 9076897040647423164430) (lf 3211529) (lf 3211529))) (node (node (lf 155033153011739) (lf 837764099160244252) (lf 155033153011739) (lf 155033153011739)) (node (lf 4899512325) (lf 9298239993616737894484) (lf 4899512325) (lf 4899512325)) (node (lf 14967070879) (lf 891787497707880456) (lf 14967070879) (lf 14967070879)) (node (lf 3506497) (lf 7748380190965030502422) (lf 3506497) (lf 3506497))) (node (node (lf 100616656707719) (lf 7379481342685233922078) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306960629901) (lf 88520618360852) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203907735727) (lf 666609714020384780) (lf 140203907735727) (lf 140203907735727)) (node (lf 3449251) (lf 14093533210) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 1204359) (lf 3219847) (lf 16509747226) (lf 1204359)) (node (lf 1384489) (lf 7379508364282998194206) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 88520618704916) (lf 1695823) (lf 1695823)) (node (lf 1144046262788145326) (lf 8707529812508821061644) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 42333143965709) (lf 7822320286348798918672) (lf 1071986461069115442) (lf 42333143965709)) (node (lf 20535738419) (lf 9298113868637915480104) (lf 20535738419) (lf 20535738419)) (node (lf 102762089264516544363790356) (lf 115459526115378) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139654822838458) (lf 81373390077966) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 46731190542357) (lf 7379508360984463310872) (lf 9003074072938827055186) (lf 46731190542357)) (node (lf 8389107757) (lf 7822347328837284118582) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 1157555961956515948) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 7453160227091591118868) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 9371720694350722990108) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918762827780) (lf 725156514947497992) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14966972575) (lf 747672308289945608) (lf 14966972575) (lf 14966972575)) (node (lf 3293509) (lf 82467935895574) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 1071947978161815590) (lf 2617368583)) (node (lf 4094009357) (lf 1080966175754420254) (lf 4094009357) (lf 4094009357)) (node (lf 122609439694991) (lf 10805755926) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389566549) (lf 1071933684510310412) (lf 8389566549) (lf 8389566549))) (node (node (lf 918820095555379338) (lf 7895909108658213191704) (lf 1107996566926999620) (lf 918820095555379338)) (node (lf 31339772698647) (lf 7527172396562072010796) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 1318980) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872510601273245884) (lf 891790796242763790) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 117110136316053) (lf 954865385785163800) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243487) (lf 1135019268766662732) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 7748263089678137262088) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424537) (lf 7748380189865518874644) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 954865386053599260) (lf 1302559) (lf 1302559)) (node (lf 963883583378350214) (lf 725160913262510092) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2105553) (lf 891787497708224520) (lf 2105553) (lf 2105553)) (node (lf 3359055) (lf 8781541974282720559126) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1122313) (lf 7379400270195359711248) (lf 137450094542886) (lf 1122313)) (node (lf 61026049777679) (lf 9298113863140357341214) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 141303082745882) (lf 5436416017) (lf 5436416017)) (node (lf 66528440148023) (lf 1125976880844259340) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 113810124972175) (lf 9371657641756916432920) (lf 1108016358136594500) (lf 113810124972175)) (node (lf 9076653869361651826838) (lf 981886985025830958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 1071965573770756166) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105473) (lf 1062927584633176078) (lf 2105473) (lf 2105473))) (node (node (lf 10256632915856673923078) (lf 9371873814539030609944) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1056831) (lf 1144052856300486780) (lf 1056831) (lf 1056831)) (node (lf 8389369933) (lf 8707502788712033533960) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 945837291111743508) (lf 3211559) (lf 3211559))) (node (node (lf 999903581619609750) (lf 7896134290838605381660) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 181424653697099) (lf 1157555955514064908) (lf 181424653697099) (lf 181424653697099)) (node (lf 7584194605) (lf 9002920909869565952008) (lf 7584194605) (lf 7584194605)) (node (lf 3391835) (lf 91264028819482) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92919001325703) (lf 837764098354937872) (lf 1098987168514752562) (lf 92919001325703)) (node (lf 7583703085) (lf 927843789094633512) (lf 7583703085) (lf 7583703085)) (node (lf 185823505580115) (lf 11141390374) (lf 185823505580115) (lf 185823505580115)) (node (lf 13872528070710259286072) (lf 8707773006888699510796) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 82209907429036952849072136) (lf 7379472332187444281368) (lf 9224471024023693590598) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 7896161322331974303790) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 14094180434) (lf 5973401625) (lf 5973401625)) (node (lf 3293443) (lf 8781559984283183562766) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 7822131141761518780444) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515681) (lf 9372081008709192351820) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 7305586267904576503816) (lf 8523604059) (lf 8523604059)) (node (lf 3195187) (lf 134150351650836) (lf 3195187) (lf 3195187))) (node (node (lf 1474728) (lf 837761900271173662) (lf 1474728) (lf 1474728)) (node (lf 51132458639373) (lf 945844441963970574) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 5534662810227242549260) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 108856349327386) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1409359877) (lf 3342715) (lf 91264028917798) (lf 1409359877)) (node (lf 11342766217) (lf 7527091324072197799966) (lf 11342766217) (lf 11342766217)) (node (lf 43435743043599) (lf 10805739540) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132188794928) (lf 675616913275142156) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 42334217674757) (lf 7822347307946563190800) (lf 1126034055449444402) (lf 42334217674757)) (node (lf 33538661834773) (lf 9150548923247225389096) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704738771155) (lf 130852689133618) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727732019261) (lf 6124994650483552600078) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10182836931263069331460) (lf 7379517368183718068248) (lf 130857722298476) (lf 10182836931263069331460)) (node (lf 12685107357) (lf 9371900852629469298742) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905947) (lf 1108016361022341230) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457297) (lf 9076473705580984451092) (lf 3457297) (lf 3457297))) (node (node (lf 51129237069837) (lf 9297942725255005323292) (lf 51129237069837) (lf 51129237069837)) (node (lf 47834057990151) (lf 88519813054472) (lf 47834057990151) (lf 47834057990151)) (node (lf 106390194915959185433296928) (lf 8781397851398063046664) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260743) (lf 1071939182068645910) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 6420151563962208682000) (lf 108862791794726) (lf 4765048839)) (node (lf 15906250925) (lf 7527172388865490616350) (lf 15906250925) (lf 15906250925)) (node (lf 8191291231262545068174) (lf 1107974029086474262) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028053) (lf 7305658327697637818380) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1171471) (lf 6641539518842936737816) (lf 1071972167417741380) (lf 1171471)) (node (lf 30239992635415) (lf 9298122878036193493036) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470535) (lf 141303216980036) (lf 52232641470535) (lf 52232641470535)) (node (lf 115457138711704186097745982) (lf 1107963581577773070) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 954862087250813074) (lf 7600959361861928157208) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819325103) (lf 981901279482298452) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 9076428662987640897544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 9002758786880050085908) (lf 3244315) (lf 3244315))) (node (node (lf 34636696870927) (lf 1116994972639232028) (lf 34636696870927) (lf 34636696870927)) (node (lf 40136939708425) (lf 747686058225090572) (lf 40136939708425) (lf 40136939708425)) (node (lf 892997) (lf 1062924286098440200) (lf 892997) (lf 892997)) (node (lf 3277139) (lf 8781559988681230073878) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40133315338245) (lf 6198817656675055681552) (lf 111055641018418) (lf 40133315338245)) (node (lf 131404458746023) (lf 7822203205952626606120) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948559) (lf 135250735710234) (lf 16174948559) (lf 16174948559)) (node (lf 1684415537855774774) (lf 9395798028) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7600770206283894702214) (lf 837761899868520472) (lf 1126035154961088580) (lf 7600770206283894702214)) (node (lf 3825655833) (lf 7527172397661583638574) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 1157562556476244038) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056881) (lf 891790796243107854) (lf 1056881) (lf 1056881))) (node (node (lf 100615985504407) (lf 8855401009271242670104) (lf 100615985504407) (lf 100615985504407)) (node (lf 1056817) (lf 8043735289215570313288) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 9224011622776840503304) (lf 14832853197) (lf 14832853197)) (node (lf 3326247) (lf 1107966880113000468) (lf 3326247) (lf 3326247))) (node (node (lf 270367) (lf 7896161312436369653788) (lf 270367) (lf 270367)) (node (lf 113813212455051) (lf 1157562552583929868) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389501005) (lf 9002956938666584981512) (lf 8389501005) (lf 8389501005)) (node (lf 3440993) (lf 11140382746) (lf 3440993) (lf 3440993)))) (node (node (node (lf 756688309946753158) (lf 7379481334988652527632) (lf 1071967769371164722) (lf 756688309946753158)) (node (lf 11879702701) (lf 7822320299542938452008) (lf 11879702701) (lf 11879702701)) (node (lf 120410819158163) (lf 1157554857747251238) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153058410315055288) (lf 129751768203276) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 97316511015049) (lf 6715398552731947221016) (lf 130855440597066) (lf 97316511015049)) (node (lf 16711622809) (lf 9298239972726016966702) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 1098993768604794962) (lf 5973286937) (lf 5973286937)) (node (lf 3391749) (lf 9002956941965119864846) (lf 3391749) (lf 3391749))) (node (node (lf 101715094446217) (lf 6420223628153316507676) (lf 101715094446217) (lf 101715094446217)) (node (lf 2105505) (lf 9371900865823608832078) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 8707538817509052563464) (lf 6376054815) (lf 6376054815)) (node (lf 3326259) (lf 747680004065935382) (lf 3326259) (lf 3326259))) (node (node (lf 10846928735012546469894) (lf 7895963155152276619294) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 100344827939109294114897932) (lf 1157554856136638478) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438094895) (lf 7453124193896525578252) (lf 69826438094895) (lf 69826438094895)) (node (lf 3211639) (lf 129749620391962) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 4630683653) (lf 3441021) (lf 11140481062) (lf 4630683653)) (node (lf 828759099802173576) (lf 9297978755151535980574) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 100949364644900102929465414) (lf 1157559254585868308) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153054011731607728) (lf 8781325796003048243212) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 9887797121271134789636) (lf 9298239956233342550032) (lf 1071965570347876420) (lf 9887797121271134789636)) (node (lf 12416622741) (lf 9372080988917983051816) (lf 12416622741) (lf 12416622741)) (node (lf 134704470319253) (lf 135248588226610) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792886373586534460) (lf 7453160223793056235534) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86321931657363) (lf 7896026202248525037592) (lf 134156391448686) (lf 86321931657363)) (node (lf 16980091061) (lf 9372080996614564446262) (lf 16980091061) (lf 16980091061)) (node (lf 50033349713947) (lf 5239505895649074839560) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277077) (lf 891794094777647124) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 7600878299267658596380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468220762757849094) (lf 909815644542287880) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1826977) (lf 74771354501128) (lf 1826977) (lf 1826977)) (node (lf 3195211) (lf 945838390623371286) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355786375) (lf 7822104113566684741648) (lf 111061815083046) (lf 13355786375)) (node (lf 1062952877965025420) (lf 8043681222930297585694) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8781650092016033906830) (lf 17247535130) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555110105300) (lf 9076545758776975998988) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 43433863667727) (lf 7526983234382605828120) (lf 15838576708) (lf 43433863667727)) (node (lf 65425170161687) (lf 837769597926424622) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426781003799) (lf 137449758998596) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578889919) (lf 7748380186566983991310) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 17044108140551) (lf 9150485864056349065240) (lf 17044108140551) (lf 17044108140551)) (node (lf 12819292319) (lf 1144031965579558998) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 639585915622244360) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 909808493555761172) (lf 3375389) (lf 3375389))) (node (node (lf 52228882882575) (lf 7600959364060951412764) (lf 52228882882575) (lf 52228882882575)) (node (lf 118761216090310) (lf 891801246301208588) (lf 118761216090310) (lf 118761216090310)) (node (lf 1958055) (lf 1125974681821151240) (lf 1958055) (lf 1958055)) (node (lf 3391829) (lf 9076743922658138800150) (lf 3391829) (lf 3391829)))) (node (node (node (lf 22541666230281) (lf 7822131135164449013776) (lf 130849266237490) (lf 22541666230281)) (node (lf 1071953480082833550) (lf 7896017203845363302440) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432081) (lf 91270270189606) (lf 14027432081) (lf 14027432081)) (node (lf 16712130775) (lf 1107962482066489356) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842271574514024582) (lf 7822176175558769311768) (lf 115462009143366) (lf 7600842271574514024582)) (node (lf 3825541145) (lf 8043681231726390607918) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 1062960571391770698) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105585) (lf 1071934784022282254) (lf 2105585) (lf 2105585))) (node (node (lf 7896026202252887867526) (lf 9298239960631389061144) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564849) (lf 9298122893429356281928) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 81372987424776) (lf 16980353237) (lf 16980353237)) (node (lf 3260715) (lf 111060607123476) (lf 3260715) (lf 3260715))) (node (node (lf 1319071) (lf 8855401011470265925660) (lf 1319071) (lf 1319071)) (node (lf 981897982156300426) (lf 141296773840910) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139104396091565) (lf 135249057988616) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539297) (lf 1125991174495322138) (lf 3539297) (lf 3539297)))) (node (node (node (lf 900812294652559497) (lf 7822239221555506102288) (lf 1062964968028782642) (lf 900812294652559497)) (node (lf 11879686313) (lf 9150485872852442087464) (lf 11879686313) (lf 11879686313)) (node (lf 119860996235410) (lf 1107976778603741222) (lf 119860996235410) (lf 119860996235410)) (node (lf 207816020156506) (lf 9003083041655174840332) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 7674638256168252833928) (lf 7600842268271616311320) (lf 9003074068540780544074) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 963872586918969396) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885015) (lf 15973228654) (lf 16711885015) (lf 16711885015)) (node (lf 3514795) (lf 134149948997646) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161576584) (lf 7822176177757792567324) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 42336097181701) (lf 8855401042256591503444) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070935) (lf 747672307484540936) (lf 14967070935) (lf 14967070935)) (node (lf 3375425) (lf 1107967979624284182) (lf 3375425) (lf 3375425))) (node (node (lf 100617059377319) (lf 7379472335485979164702) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793849485) (lf 1107974028549603342) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194319) (lf 5534689831825006821388) (lf 16175194319) (lf 16175194319)) (node (lf 3375481) (lf 137447141310490) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1543577607) (lf 3359103) (lf 891803990382641190) (lf 1543577607)) (node (lf 2441260) (lf 927843788423544862) (lf 2441260) (lf 2441260)) (node (lf 114912858267791) (lf 88520752775190) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867093) (lf 76969169600524) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112711552835723) (lf 837755302798655512) (lf 945866977925742660) (lf 112711552835723)) (node (lf 16443154581) (lf 9371765739143089799212) (lf 16443154581) (lf 16443154581)) (node (lf 990910679573217428) (lf 111061479538756) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139105067180221) (lf 9002686725987477143566) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 117108525670547) (lf 9371765728147973521432) (lf 137455329034356) (lf 117108525670547)) (node (lf 1564735) (lf 1117002671233892424) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 630578717978099720) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227927) (lf 747678905359712276) (lf 3227927) (lf 3227927))) (node (node (lf 990879889489035404) (lf 9371765730346996776988) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118210990497927) (lf 17248092168) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810593) (lf 1062924286098292744) (lf 1810593) (lf 1810593)) (node (lf 3342667) (lf 1098960780235669526) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208417415) (lf 6198808649475800924176) (lf 129753513033766) (lf 11208417415)) (node (lf 3154436111) (lf 9371846796239801221150) (lf 3154436111) (lf 3154436111)) (node (lf 7583965263) (lf 141301337702426) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982617780) (lf 945832893065084940) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 96216999387275) (lf 8043492068447412797464) (lf 16778215492) (lf 96216999387275)) (node (lf 855785096552431766) (lf 9371765740242601426990) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103367511432038939215151174) (lf 13288874054) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445881521099734106334) (lf 891790796242960398) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30238650327047) (lf 7896134288639582126104) (lf 30238650327047) (lf 30238650327047)) (node (lf 17114325151) (lf 1144034164602814554) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 7305550239107557474312) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 1071938082557018132) (lf 3490077) (lf 3490077))) (node (node (lf 122606218043535) (lf 9298059818845317169180) (lf 122606218043535) (lf 122606218043535)) (node (lf 972891882211819656) (lf 1157540562351046668) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 135255903748262) (lf 7748542312855034740744) (lf 135255903748262) (lf 135255903748262)) (node (lf 3359063) (lf 135249997512726) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760533807327459983364) (lf 7379454313390888255504) (lf 909835981346619442) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 9150404808059149271080) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 1157536166049300518) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577650871) (lf 9076689873965052117004) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361898505) (lf 9150341748868272947224) (lf 135253218738246) (lf 44531361898505)) (node (lf 12416639145) (lf 7896134300734210031662) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 1098989368410800202) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 7453376396575170412558) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 6715326497336932417564) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548465) (lf 9298113888429124780108) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 675614712641273864) (lf 16980353181) (lf 16980353181)) (node (lf 3391789) (lf 115458653700116) (lf 3391789) (lf 3391789))) (node (node (lf 12148121769) (lf 9372080982320913285148) (lf 12148121769) (lf 12148121769)) (node (lf 1679437) (lf 891801246435426318) (lf 1679437) (lf 1679437)) (node (lf 138554573168812) (lf 9076861008551869251592) (lf 138554573168812) (lf 138554573168812)) (node (lf 3309935) (lf 409626) (lf 3309935) (lf 3309935)))) (node (node (node (lf 111060205011083) (lf 954865385248292880) (lf 15972810802) (lf 111060205011083)) (node (lf 16174686377) (lf 8855364989270316662824) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 10805084210) (lf 64327135158341) (lf 64327135158341)) (node (lf 139654890217690) (lf 666610813532012558) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 115458788458643) (lf 9150368770466037219352) (lf 134154512400466) (lf 115458788458643)) (node (lf 4094074925) (lf 981886985562701878) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 16510099574) (lf 14564368537) (lf 14564368537)) (node (lf 3178765) (lf 6124994653782087483412) (lf 3178765) (lf 3178765))) (node (node (lf 1270064574955225115) (lf 7379472334386467536924) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 5704884293) (lf 9298239994716249522262) (lf 5704884293) (lf 5704884293)) (node (lf 14967038159) (lf 9127018504) (lf 14967038159) (lf 14967038159)) (node (lf 3522881) (lf 91269531746326) (lf 3522881) (lf 3522881))) (node (node (lf 12282306727) (lf 7600842271570151194654) (lf 12282306727) (lf 12282306727)) (node (lf 1062970472298815690) (lf 141297176494100) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 17114718415) (lf 666609715228344332) (lf 17114718415) (lf 17114718415)) (node (lf 3473785) (lf 1108000964973576218) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p30024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151436681990e721cec37886f30f9a1ee42558486843306a409a804f00960134057800f0022003402382191e4a03640c28009014e02940ea80af239614741ac91e5115222d41ad835323d203fc23081df115e0c0411a91dd117615140cc873b0de61ee4245861b0c56156c46251e9830a47a28f2c1712386479408c85030602281a8f5c1db2386168c1b851e983be479e229813309f60f028f2c1db02e2470c08c811b0a0614145038a3314760b542a2862503320a5439d87738ffa1dca8f1c39d0771476e0ed91db02e1472e05781d72396070a8ecc4fb0b1b077c8ec80ac8527163414951db83b6470c2d184ff0a0604c44f48f5d862609dc1b8451d946e471c1868f5c843306a409a804f009601340578011008e086428e8f2586aa0d74792451d830a0364052807b015a06a409a80af0a3a476c1ab813523c206a405791cb115222d44598453065e473405a88b9042e16f42db8430a3c3076c0b851db946e476c1b0817111660c2c0f4451d830a147251bc1d70385147609a91c5053606a405791c72396147409a91c50536471c1ab8217146e04b445a91dd89f6476622983c0946f04d409391c309f211d42c885990a0614c451a8a1b146628dc19684630b76283482882b32165472e1ac80af038a0cc419d85910b0e470c478c925016a23c28e3c2f123b2070c7aec8b302ee286a10cc1a9026a012c02680af046208641aa8f2586ce0bc40e189e793ce0bac45942199e4a08b411881a9026a012c02680af008e08640ef8f5d239605c44548331119d08660f382191e4a06a409a8231009603740ea80af001e003402391db063e0d640b891c723ba22cc45b88af065a0ccc2a483011162231c0cc82cd0d92477e39f83510dee1df28eec359038a0cc42be8587124624ac1e28924a38f08b4111800f00220f7c8ee91510822471a8eec047042d476e17891d9038605c445951d983ae076c45951d785d6079a2adc55b0d4d474e470817714f1472e7ae81c306e222a42d191c29ebb075c0ed88a88433088c0d482190306472c10f4f25808e02bc026804b009e04d40d481850462474a10cc23104460a9c0c281a9026a013c025804d015e003c0238001043201ec8e98f371e4a087c3a986dd0e3a051c15985bb1eb9474e8eb91d306aa0d9c14b81c302560bac4f351d785e247041aa91c503be14764f4817711510866153851d0431408619682f08433141c11181a9001e00447908219048a471a650c00f1e8914760c28231054e06a409a804f009601340578011008e147417c902b23a608341aa83670386279a28ec0d9030a029c2838235046204d4027804b009a011c28e83f707e60f7465091d30d0a1a1c1b38369052e1a9c2c28131093216aa650c2f106aa0d6c19991c50cfe0a7c353451d8a7e088c15381a90096037c0ea801100023284810821f0ea61b7438e81490ac6147484891d58086002a8e9d1c503be233c0bb8a64a3a30a5c8e7c20d03cd471609591c5026147364fe81771159472e39891c98fba1d5a8e3c5b71e99471627f91c2a2a30f1c382d151043d0866007801100023d1410c875307ba1b742038705017905de0ed850302ed470e0ed8176a383075c19881c2a37f1c144038796a37b1e643d651bb8e6646e63e4880ca36f46b43c651b5a25e1e5a8d9c309234946c605e91af8e9246b63f8870689631b242b686b0895712c4255858ea35703ec00551a98d9215c435851a78d921ac28d2c6cb0a960d440cc8779102a1ce28d0c1830e621b943cd83ca90131eb43e2c7f11011147625a84ad0a3a163c3e288210f951efe41087be8f4f20843d3519fa2a20f22153c2a7009a08fc0008c0599260872153c04d009606a411f919f056a0a9c15780dd03aa003c0068223060a46840cc87390e7a1bc437a87790ec60d4411585ad001e3012649d1550ea530166498c0523470a7c0f451a18352012c000804d047e467c157800d0446061406c80110a7e15240f887470dba1e5c1e48e41014a01ec827458d8ee21dcc37886f30ef21cec1a8858d0331467e00081ef028e1d2c390c7dd0e411e463e48790a33b08fc110519b802646668be8003232f456439746ed8dda1d6a8cac7590dd3000c373c6e90dcd464e1e591510441451e8a38392a3231bb43a7518f8e9e0e5c8c6c6ed0f25458e8b181f4a317134c020815a99d312cc6745189a3020e5a8c3c0fd001546162599183872e11a48c0c78b100e1eaa3ccc7f10f3145fe1588288900b061c00980968e2b201438a517d830e06028bdc033001545e6143916f08cd1ec63e487b0a2ef1f743d75175848208728b9c2f10d0145c6234828922df1ec43e4876ca2db009c12381f4a2d71b4c3689169a28a1a028b3c8070ecd45960c380130229458e3a386dd0ece0a228b0c767100e00ac3a381f28dff201437f4caf995e341a8afc7dd0ed545761e4915b80061e648acc7f10dbd455e075803100f203428aad12f03e12bc63248af0a2a701e48a651518eb2453e3e4879ca29b00f4005514b881a45261e58397228f44ec3cb4783900a1e0a657c5af195d328e66c85af194545161ad836305e1450e01c800aa28301e4018800aa27f01e4005513d8eb2088289dc8070f1544e63f88754a26f134c23c5135848244ac899c1f522631d4c897c8070e8d44b62068396a25709041105129848233e2893c02f03e9) (ReplayFast.packedGroup 6 0x18942a0824283870d941aa80af09f6047c00581c313ee22b20e1c1f904a5066e1b3835d059604d40078011008e000417382eb05c20bbc4ac89e913ca278c4f8850302e604944f6862509d2051c17f89e102fa478c39689eb0dba150438e82430291051e36682950ee21bc43bc87f906a20adc332409d824206a4027804b009a037406f81d5001e004400680470432070c44c88a9116a07640a3835306ae0d6c1f5809d034215642ae855f117622dc46281df11560c1c1a4409d87d6051c1ad835706a606a40258047001a004400781d501be0374026804f024208640e1889903b222d445481291176077c455809d116e0d24183819b118a157c0d143498a82471c46084590c3217041f7419b81b2027402380110096013c00781d501be037402681a9024208640e188991152051c1f581df015201ec0cd8129117622dc2a088ab026a00041a48307116605f44628333065e1cb446391cd0dba02d438e88b9029215b424388bf0af219ec29a409d8352012c0238011001e075406f80dd009a013c090821903862264454814706a60fac08e81d9116a04d42ae81a3013a002c8f488b9073a011c22983baa3d30d5c05a91cd03f2085a8f1c1d90aba028c0d143eb828e0d4c0d4804b008e004400781d501be0374026804f024208640e1889903b222bc8f181a10a6e15642ae83eb1175478e0238011001e075406f80dd009a012c02781a9024208640e188af03d2051c1a981a90096011c008800f03aa037c06e804d009e048410c81c3113207648f188bb23d2068c29b855d07d70fac45b51e98352012c0e180470022003c0ea80df01ba013402781210432478c45d81471132028c45b854107d70fac8f4448789c6118c2c7848723db1f343dbc8150f6d47a618f8001116605f419683330e5a22c446386dd059a1b2438e835102921df4271856d0fa71bdc3e9858ea3cf0cbc45943eb8a82051c18f81c3008e0034008800f03aa037c06e804d0096013c0d48121043204d40008349116605f41968333065e1cb445888c7239a1b7405a871d0292138c2b686490b1e1f2c3e686fb0de2207c3d086ad07d6146c8d051e3828e0d4c0d4804b008e004400781d501be0374026804f024208640e1889903b2156408f81a30136002c0238011001e075406f80dd009a012c02781a9024208640e188b509f6051c09a88b3065e47344fbc0b5117211348f147a5860e1e920a3c1a90096011c008800f03aa037c06e804d009e048410c81c3028e02bc4fb51c78a8217341f749f7808e012c027813511320c548e347618da61b5436b88c5118623042a183070c3e13a42e5848d04561ee43fe8760828f011c0068011001e075406f80dd009a012c02781a9024208640e188a9113222bc4fb814723ca07640d083710aba157c13b88b7118a22ac18187a4828f06a402580470022003c0ea80df01ba013402781210432070c44c814723cb0c640f451db89c213d428084fb117a230c45d82d50c4a150c12147a58a8e174c1f7c22b07de1d943ea87a4828f075406e804b03520484023800d0022003c06f804d009e08640e188af13ee22640ec88b5115204d406c837104ee09fc13888ab1182473417f86cf016a22e40a38a07034614dc2ac855d0abe22ec45b88c50c56174c115869723971d8c3f48818940f07640cd8a06828f1b3c17f80010ac216142bf88c7117a0ca42f58147059a192451ec351234e28ee3bb8a2f9042207a503c44d115e16ac27084f50a0213ec45e88c3025e22ec16a800901f6189412180a90a7222fc1e6853093ef003c00086c70da21b4c36a88c7118a230c181862105aa0a543b886f10ef20d44192814782fa051c39687a3900e1c7228ec6c70da21b4c36a88c7118a230c194848b86060b54153c621054d070e0238011001e075406f80dd009a012c02781a90242086409a80af03ae070c0e2833b0b22164c2c3848b11e602d449744bb8c8a19244a8448b808e0f0210cc135015e076c0b891c309c216442cc85a309fe140c28284f9038a27a451a8a331476258c3668123140e189416a8219048615042a18a2f147a0c741b881a3063e028c4fb82ff054f0a541a88771102a1de2121c6cd091a1edc37887cd0ff2163c25d8664843309dc13889f7239a0bfc14a87710de21de41218350824306a409a804b009a02bc10c867302420d541ae8a3705ea279a090c219054e06a409a804f0096013406e80df03aa02bc0078011001a011c8e5848b11521e8c0908dfe895714043374121916a003c008800d008e12ac28e835b06ae0d4c0c281df1156048409684fb1c5a16f41de451d8ce60614095813301f613ec7268519078222fc2c9859b0a6512ae02384ab008e14728ebc46703063c963d6872f8fe21cba28ec51d03d11e8e023804b026a472c0d4804f001a004400781d501be013410c848b0f46012c1a9867305f222ca50dd1e7014d1e8e023804b2396286c3d1830b11651e8e33987a29437012c33981e904621e8e17b88b2891704d40ed91c323ca140c24583530ce60be450d473b85ce475a090c30501f6048445d854503321cf437a87630f4608ac2e0829f0e7622dc1f585d31c9a145c46288bf0aa21a9a39dc5c108a6156c30c88c10b96231210cc00d0022086472744ab8536471a245c185026a470c8ed84e109fe140c28284f913ee28d45198a3b060a)) (q (ReplayFast.packedGroup 6 0xad4450859923b6231418e81a0914311341e04561903e20844084537861e14760ec81a0856f09dc0f442b5915e14740ec82b511860b5415b84e10b22166427a84fb23b622f445d88c50c4a0c740d18243140e0fae2a091e3116d0ade0ec88af0a3a0ad446186cd089a0e6445e83eb0a6e0adc2d545378ac2161446386430a6e22cc0ec830f065a0dc229bc32905aa1b3413b827f1156230417f85eb14790e66226839887d722bc0ec851d056a230c36682d5089a22f427283eb1176189412181210a6e24ec45f43eb918622c445e8647089a07642ac85ab0b0a161a15ac44d0a020f0208fc1d9026a07540b891c302ee048c092811709c216442cc850509f2047c05882b504e227dc450833507d527de187832f23d5228657d814316350ad60ea872d15a62b5455a8adb0c4a0b5436682430242150456b8acf04330f340cac4750a61047e0c282188233071404e804f0096013406e81d5001e003408c82cb032a0ad446889e912e60b9c17781b514aa047c53b42b585960b9417582ed120e22d445082b5126d065608c836506aa0714025804d015e065444d88a9016223244f8c2530b6e0962456c44d06d20d9436486cf11c62374302861691370b9c0f3419b86ba0d5417841958232071404e804b01ba003c006819503350ad60da811f86021b3408f4293816a02cc456419b85d60b7c172836506aa0b2c0ea80af041a3c44129823f0e3a226c47682af056a0c04149419582320bac172809d01b200440068047025604cc00491dd014e388208cc1c5013a04d4027804b009a037c0ea800f001a011c08c819b11a227a44b991c3036e138427f850514de29dc2a286cd0329066e08c81c5013a04d4025804d002200340238177115202c405988c9033623524f5c32f06e1066e09a8177033622a24f1c26f046d066e09a81770336113419a88cd0286236427a839987320ee20cdc13502ee066c46789e186160bc20cdc1e904de066a4acc78b072924ee2bc85aa8327064c47348f185660ae471546198aaa1002127c579089a0f34127458d8dae18620c9c0b50166473208cc119038a0274027804b01b2004400681930012163445a80b111e627ac0f4867b04e2066a2c6c1930b1a002404e800d1c4a03644f148e7917202c447b458d813a003c008858d1e291cde3bc83508b1b0274006858d002238822c6c1190326036400480471435066e61b8e21186a066a0c9c119038a013c02581930b1a22d405888f30cf70cbc490458d813a003c0088f15023219ec04e800d008e389409684fb01b2163233dc119013a003c008812b1e29093e10b824f08650aa60a18912832704640e2809d009e012c06e81d5015e003c006867b116a228405881b5036e02cc479892f04e223c40c981df11cd064e138830503261cdc39c86fb0de2207c3bc825304b207dc2f38605121e24ec36491a705520d42478c12b17fa2ffc6fc837111df08c40f4467b8232071404e804b001e004400680470cf63c5409a80d9025a47645d58bad05360dc470f82710416387415f82af0e3b22c405888ee8cf704ac5fe8bff1bf207a413b819b84620dc208cc1c5013a04d402780df001e0044006804703b605c48e185910b32168427f85030a0a13e433d8119015e066c00280091c4201ec7ec84751fd623c438e419b826a075406c89eb238a07a400380fb1fb238847f580a7046a0ffc38e83cd12b20cb40cd49598cc23fd415984b716011c7639683a7066a3f9c33084b51fea0acc5804119808e04d40e2809d009e004400691c30a0613fc0ed817101b202bc08c89e102621c74396467b826a075406c80af0cf6278419991c30b4216444f889591c4127c68e184f90a0a140c27f85a10b3227ac0f48e21014e08d41ff83cd033527ae71089e383be02924f0d1c309fe168c2d0859103b605c408c81311eba3884052895980f623c621785b5086519ee09a91c30a060364396833d0cf51cb639680b5016627f2396ca3101622b4233dc135238613fc0ed8171023204c433d871d84e21c7208cc1db02e204640f4827723d608c4710467b826a470c27c850309fe168c0ed817102623d7471080a5000a0e9c38e84750cf51c760ed8171053647aa33dc20b1fd63f9c7e384b5047e2b520fcca3b06a107160eb8135015e071433d833b066207e402588f08b0f19847fa41c58b0e071236ec1d703890e761ce800a8cf704d40578a36890f0abc79843ef8df21f5a1f5c1f7057d07e609a80af008e07e41aa8a368693459c38e4195832a163c39c88150f9907e60eb8135238616440e2419b963e1b3458c8b1b163a048629c81f8823f477c0c9409d826a013c025804d01ba037c0ea80af001e004400081a9024202741aa835d06ce28dc0cd889911520bb446186cd02fa1cb436e871d0292047c0d082b78a6e154c2ac88bf117607e62b18486823f075406f80dd009a012c02781a902420274057813506aa28dc0cd88a905da230c000800f05ca22bc16f88b102fa1cb436e871d0292139425289e7116a22641b4835d059607e40a3861b0c4a188445d88c50ab213ec08f86a30cf611e424e41f983aa037c06e804d0096013c0d48121013a02bc09a8355146e066c45482ed11860b9445788b511320d9c1ae82cb001e0044023800105fe0c0c45588c502fa478c2af872d116e068c36e809b0e3a052427281c31176) (ReplayFast.packedGroup 6 0x31bc017836d06d20d8c1ad80390062030c6168ba123d6168c2ca836906b6190425e82b909be0b1c48b81f510f201640dac74f231a0e520cdc40f005a2fbc1288c6f191a0abc8b141959a1a16742ca836f06da0d8c1ad8079017e2f0c11b81a3188e0bdc29a851b135622040428aa2832705c468341778a2a119a0b8c6d70da617720a3c6d10b0a16aa094c5530345048619881c8823f0c841668350823325f418389b0822f1b34272856d0b1d037e22983b881bb0adc10b409d86b616540e4404f809e012c02680dd01be07540078011008e071408c809d05960da408b811f1152234405880b311922354456844d0252235c0bb84e10b3213d428088d911be050c09088cd11b60b7446586250486150446983cd0802028c0f04129889a0da40ec855909f616ac2bf88d902862334467835d2041047e08f80af06ca0d541068252823f0b7c08b82930e3a239c08f80b1028623cc47d84f50731047e08b829311ce0b7c38e82ed05ca0da41ae82cb03aa22d445788c30d9a279c08f88bb09d218940a382ff115604a427a88bd07d6090a094c44d07320a9c45e8121117d047e2ac85370ab20b941ae81d9034607a404d81c2822f07541758117036e02cc08f819b14c9047e17782e105d60b9c1b482cb03b204d42818173024a047c22682a702520e6452b8a8f150a2a2c36684e90c4a14e41ce4129828629745298a5914be14e427486250485047e0cd8a66822f066c4f3409d8232071409a804f0096013406e80df03aa0364057800f0022011c04e81171152234405881b5036e02cc46488d5023e05c436386d30daa474c46f81290b0e235a094c129181105c618a81d902e20ad446b81770b22166427a88d90286048446688db066a04741b8826f03b206540d183d3079a02a208fc1351196047c36386d30daa474c24588de823f232c468844d03b204d40b8811f11ae05dc270859109ea140446c88df0286048416a8625119a236c12183350a86150447088d3063a0f341b8843304960afa0bbc8d7089a0a9c1cc88db0242236208fc8d109f6047a0b8c44d0d921b3c47188dd0c0a09d430b411f91a211340ec85590b5615fc46c8143119a0cd408f837104de078208fc31903c1045e0ec813503aa05c48e181770246049408b84e10b22166428284f913d229545378a7714e202cc31286cd05aa0484536824314e6150410c8a6a813b04640e2809d009e012c02680dd01be07540078011008e047c0c988b5016206d40db88f303fa093c36386d30daa24e449b8bff0252161c498424f862a09c40ec867b06e107f613881d9120e19ec0fe83710d8e1b4c36a8939091624da0fec30f1241064e023800d0022003c06f80dd009a012c02781c50232047c0ec809d026a093c18a82d105fa16442cc85a309ea140427d819304e20dc419e83350cc207f448b895509763fd20fec33d066a198437d4193816204d40ea80af032623ec47f88f902861b3438e812111fa04740fe42fd8e3e0bf22c3c4e90b0d1bee0a1891f1236190c7fa46678b1e1f3c37987fb0ccd0bf60db80b1026a07540c9839911f60ad447c84e305fa1b1c36986d5120223fc2c3c61f0a860e762c791ed09190bf622682a711fa048436586cd120223fc318867085a30c540ec81d505fa09c44fe88b105a2168c27a850106e222f4461833d0c8e161a168c2d1114222e2168c9fd116222dc36386d10da61b5436b88c7118a230c4608571064a0b4432285e9234e207c37d877706a20c1c1ce48b784e20c540ec91e706e11d8651787ca8e3f09c40fd821685fb075406c819305fa16442cc84f50a0213ec45e88c311761b34090871f117d07f60fe83d303291c7e38f811d862a076408e81a08e3f0c540ec81a3032a01ec1e681df01510bf62268399117a0bf446186cd056a22ec09088bf054e1d841cec1df11550ad618a81d9056907f61ce800b03fa011217ec44d0daa19c431982a70c6222ec45f88c50d96048215ac55902520682153c1d91211093e0238011001e037c06e804d0096013c0e28119023e02740ea80af056a06d4059871f054e13842d184f50a0213ec47a88ed13fa09c40ec824f122e25444a482cd0c4a051c49482fd13d5093e13881d90286246c48a86cd05aa22dc312812106e2090c48c8541049e2442476c93f13fa0aa2153c27112060a9c476839913fa0764485891712a224a4187832f06e21b4433089550c8a3142485c143123622dc48586d1123e19843218c50921707641b8832f121924262a9893a916f0b5436682fd063a0d4448e87790c421dc6378877105290a9e13881d913fa244c1668909116e250c3668925061e0dc436982a7128924261978924920724241cc88f59216050c4fe890291db113436a866f0b720efa38fc0b1026a07540c988ed089a2284270859909ea140427d88fb11fe23e436682d50c4a048412188fd0a8223d41e68401014607a2153c303054d0ad60238011001e037c06e804d0096013c0e28119023e027445782b5047209c48f389fd11621c7c45b88c28e3f04640ec81c5009603740ea800f00020b544fb88b3017a0c3c38383710dc21b4c38f88c502920c0c31084e5028d27f613881f7042d27de16a86cd03b222cc18783710da21b4c36b88c7118a23041928645060617a40fc91a8916f076436a91e506e10ad645781d9026a075406c8193239a))) (q (q (ReplayFast.packedGroup 6 0x1fba153c20f03cd099e232916f0509093e159806c849707cc3a5915f050906e60b380f902ad069636b86d30da206940dc8b8284130a7c0f341b98b9a2aca033c007053e019c09541b7853e04c2033c06703cd069636b86d10b92174c55841a18df21c4a0b8c1710da21b5c5b286d316ce170c67a41978e72205439241938dea1f9a092c1850446172c04280ad1785046e0188074822f08d42ef406580ca002a051c03b001501b636b86d50da61b4436385a30b3a2c5c5898b1502362c0c22284ed036e065c08b891f03a60b6c0368a9f04ce172c30787e50de61c9c051812502c9028e05180810da2045c48f811b1606169c1b7836d008e016407b887a81471b4436b8b1302362c0c22286d3162e01b454f85cb0d8e099c30787e30de21d7c183822a80db1b4436b8b1300da1b4c58b80a30349049608084a281471b4436a8b15022e247c16d81d302362c0c27686d7162611140c981b9014602844cf887b04da0494386870f0de61bd4393877b0fa206840b141b980da169c2ce840483271b4408b891f02362c0c0238059049621ea08bc1b70da21b5458a811b160613b43698b170d8e082408b8101024e2bcc18182d50cd21dc43fc41178da21b5c58986d3162e065c03682091a12172458281b9036e168c2ce836f06d212840ba811701fa002c04f81928413065c0db86d10daa2c543698b170b4616743108af3024e128a0dcc6d10dae2c4c03686d303722c5a0cbc61b0da21b5c58986d5162a046c58184ed00da1b4c58b85a70b3a33d42e585c9153e2c1420280810142028c43d899f0412065a0dcca9f0b9633d20dbc6d1161e16742d3806d0da21b4c58b86d71626046c58181b9160a101404086d5162a33d42e58a9f0142028c43d899f041206da0dcc5c906e632aa08dc11b008e169c2d183c0832f1b4c3688b170612152c36b8b13089209b40ea86d5162a1b1c1b78196836f1b4c3688b170612152c36b8b13089209b40ea86d5162a1b1c1b7861f09d2065e33487f90ff61bc437987390e1a1f3c0cb80e50b1e06c4057809d1431068609a86d30da22c5c363859506de0d6c2a583090b1e0d440dc81c71431046e03686d10daa2c5436b8b130da62c5c2d385a30b3a0dbc1b4824f0b96172454f8b05054e06dc1ff840500f6020405080a310f6267c0ea826d0a960c24092870b0de21ce40cb81990202068424f84e509e22c4448f846d023645ec0ba42a78da21b5c58986d3162e172c54f86d5162a082616c82d514c6077c57941b7973e1b4436a8b15161e13a43698b170c3e1b1c33487ff0dea1d4436b8b13049e172c54f81b719fa082431f81df14c5049604080a110f60754092424f80da33d20dbc26b04da298c035887a823701b436886d716261b4c58b85a70b4616741b7836902f2470c1dc8ba1023601042e585c900162a7c582809f0809069658285c919e9068603686d10daa2c5436b8b130da62c5c36385a70b4616741b783630202128c0d0861b133e19a410c81870ff6172c2e486f3153e2c143868405014221ec1368125889203a2036c6d10daa2c5436985a30b3a06dc03684e909e22c3c48f849d093e049c31c406d836e1b4c36886d5162a2c5c2d1859d00da186c30f849d161d01b60d281010b821b4436a8b150dae2c4c3698b170d8e169c1b7836d024a267c0e8854b0612086434b834b05b20b6c409881b14c6247c37886f70fc61cfc3078199088a11240408b0310f601b407b4125834a040436b86d30bba177c2e086d10daa2c5458986c7049e19a43fc87fb10021bc437986f710261f943948125123e074c0b28047049621ec138c26d0892183a092c6d30da22c5c363812502462c3c579854306061a5a127c2db05aa247c0918af2834b06dc36b86d30bba177c368859d06de0d8c1278271133e028c0d242718b821b4436a8b150dae2c4c3698b170d8e168c1b783690a960c2434b821910260d2c16c82db0de2298c48f87e302f2183c03684451605093e36886d5162a1b4c58b85a30b3a186c30f84a1161d0866184854b0cd21a5c3fc81fd902a204a0dbc6d70da617742ef85c10da21b5458a8b13162e1b1c2ce836f06c6086453182d904d607f4080824f04e219a43fc87fb0de21bcc40987e50c1e162c224869710f60c2405081b684e307f408086d10daa2c542d385a306de0da427284ed09e22c44581891f02ea134c1db424f8da61b4436a8b150c3a2c5a125c5a706de0db412741fd8d8e1b4c3688b170daa2c54230821914c60b6412581fc849f028407b424b8c3e13a42a1866909121edc3fc41fd8da61b4436a8b15162e2c3c608849703f9086636b86d30bbe1b5410c81df0c71090e3e4878684331b4436a8b150da62c5c0fec61d19f9078637c872a836f06944cf419b84d6183a0c9c6d106c616741b781a5133e2f2c60b81871899045e2d1836f06d205d40198178818705c466c8193018616742ca8ceb033606dc08b41c588d2070e00187af0fba1b8a0dbc6d30da216742ca85310cfd066e36986d10a0e145433f8d0c822f34342978673170a1b5c36a86d10d8e0d8c1ad8c4705ee088459f8b3b16722c8c3aa87570ae210fc2a386e10dca1eb439884690306190c08b832b0ec21ac20cac22122721eb2061c6d70da61b441b6835b0b6616dc2da85dd0c0e342c1298cc5018645ac0ca819b001603f461640c3998a) (ReplayFast.packedGroup 6 0xdb41ad82f7013a096443383d10e8a09143d747458b3a0d8c1b781a318921d144be89f502f62a8a433c59d06c60dbc0d180af06da169c079835b05ee027412c86d70da606944108125848a219c4368ae115c621c4092898a90db17a443a80b31405219e54e85e9153520862ce836306de068c5e387450e232a844be808710cd17b61b1835b05ee0db405f80af0ee2096406587110bd9204e05f80af0dae1b4c1b6836310421c4403d83cf10252086410836306b60bdc05f80af06da1dc412c886d0b161d443d7c7af15851d4636987511a2121b63b880bf10d7091467c45ed8bda3372410c6d70da616742ca836d06c614d41e8807b1027177411b4771817e02bc36b86d30da20dbc2d3859d06da0d8c1ad85b70e7e1cac301807b079e0f4c07981a30bba19fc11b82f7034a1d843b8823f0fcf2b244c48acb024a21b23b8cbb1045231ba3b0c761047e2a623b0c6d30fce31f2065c0bf015e0f0c39f877122d60db4057835b04b20f0c2ce859506c60bdc29a80cb15862ca4122878681970f0c2ce85950a6a0dbc057809d08221e1c51280b7158d02fe36b86d30da20dbc2ce859506c60d6c05f8771104201e403e80cb03462eec61d916b05ee14d467287610c0a177c4098cd8909b169c2ca85b70b7a10b23b0c82100fa01e43b04821817e1dc436b86d30da20dbc2d3859d06da0d8c1ad8be500f60f3c1e980f3174a068c2ee867f046e2fbc5fd82f7034a204e11487e7954619d45524771880e1b5c36983c30e2201e406087710bbe45ac3f347fb87ca08a43f247e7878616741b1836f0346169c20186d70da616541ad82f70a6a1fec3f387e310fa268c5928125164d1f8e1e184e50a361f8a3f3c6d70da61f9a3fdc3c30b3a165429a87fb09ca1f8c28d8aa28ff70f0c2ce85a708062a823b8c6d70da60db41b18223046e17741ef91508eab1d6410f47118b4e165439f8432817f1b5c36980bf17d601f438885df19451c4603e86d30da20d8c1ad82230e2245cc03e8cdd187616741b1836f00f2068c368859506da0d6c17b853519ca17b412a80c90ea917b6672859d0b2a14d436985ed0d52338c2dd8c5f04821d465638675159517b636883730b1617b459647118dae1b442db85b30b6a181c62f8ce3197608e4017871119091d3e15181f4817f1dc43a8916b017d1d165e382291a0d1d0610781e4817f1fec2ce836300f21b5c36985df0b4e0f0c201859506b60bdc29a881316461e1c3a087af017e1d3a3a0c6d70da6177c2d383c30b3a100c0b887450e81204e1e1859d0b2a14d41b1836f03461b5c36887e309ca146c5948b3913562cfc55185e901222f1a3fdc0790dae1b4c2ef86d10c0e02fc8b5874f878616741b1836f03461b1c2d384030da616541ad82f70a6a1d3c3fd8aa11026207e33a8b2690271b5c3698b6113862d8c092888c8ff70f0c2ce85a708062f3c68687ef84522a823a7c3c30b3a165429a836306de068c2d384030dae1b4c3f1874f09ca146c3f3cb3913562cf4092888089cb1394623474f878616742ca853515460f143a747e3979e0f9468647518da61b441b1835b22e60f0c39f835b17ae16742ca83630ea11dc636986d106c60d6c8b987e300f22f5c3b883c30b3a16541b1835b0ea30bdc29a8bfb0ea2146c59447e5a33e087a3f1c3c30ec3169c2ce86d70da60db41b187608fbf0f241e387870f5f1ebc3ddc5ef0bda0dca3d7c6d70b1617a456447879892146c6884779878601fa3b8c3c30dae1b4c2d3859d06da0d8c39f80790ec308dc3afc4010bb91d5630285bb0d52338a3a8c6d106da0d6c5f98bd717f6103428d8be10b7a16e412d8bf90d520dcc2f68aec8e832f3c36b86d30b4e16742ef84031a1a0f943a0474f8a362eb436985a70b3a100461b83e302e21d1633a8b5c8e8305c436b86d316b617a455485cb16b91cfe2d385950e5616d421747398e5a2212383c1a9004a02f400191590e0d1cae36b86d106da0d6c30385b704a51ca60e8810705ae05920cdc6cf03351c9e13c80f28e3f17c41e3914f0fbd1c762bd86c48e272af45788ae88e230ac4387c1f52262086a0b7c16f025d0ef622e828101e90eee1dd85a107791c2e229854f0b551836367860c8df7116c07946f984f208da37bc15b02aa00cc17381788deb0c2434a46f38072033230ec1cf087602dc16ac58f05aa06ea08fc11f0c3a1b2c2a1862b0d2d1bc6001919702f91b9607d849708ed1b8603d83d681df00c4077821300e51b1e2d3859d06da0d8c11b8403034906d60da81f28d6301ec053467b8faa1c42327c26d0892039231fc6d30da20d8c1ad82f1168d187e2a581990c3e1a5a310c4d302a5187e40d87d50e7d18760fe87788c1f16f4635460593661796516817b167d174e07e913689db1be43a241a58dae1b4c0b885e5034a13b22c5c6d11599161e36889b289db1b441b68363178608dc276884d012221aa276c0870112261a274cc6b1a020ac464544e598760f945d644bb81222f0a0cbc1d3032d122e3fe872688db074c0b280e907d71c9c3fe870c873b1bdc3dd4399848a31ca1b9c6d10dae0d8c1ad82f116850c863ea8728861f44a463540a380fa028a17fccc119a6103467c41998612066217ec0fb08e90b662c780e505a21f4216ac2cd0f950b4637a870e859b20843a0419782ca065c0cc42cb8c9e0ade3b382b5900e)) (q (ReplayFast.packedGroup 6 0x47243b5443780f203ac0544431896614541e591bd08d1097621b85930861095e12b835704b906d601781b489d300a48a443998cf246e43ce436d8dc6000a1b4c0db01750d8e89d876686b7146423341258f921c22065c4bd072d031e28c8468818728540598878813b00dc005406d80da02bc2d3859506da0d8c1ad809d0b6e16f421a825922d60bcc065809d0b6e21ac036409d813a01b4057836d06d20d6c129916b018616d42dc80c707321672061c36306b60bcc03680c3073216542d380af086a0db412980cb8c7e2b0a061c36d06b601b405782530dae1b441b485b30c0e030c63586c7198213a416084070196129409240c386da0d6c03680af04a61b5c36885b30c0e1cfc63c91450c1e08fc0618d148c8b1b7c0014643806a002a307c09d0da61b44296867e8bdb0e5c326878f0b471f743f941718fba202a04ec06d02e216f42da8399013a1294057835b06da096c2dc8c6b1a02009c09282a303ea1d1c4038753233916762d18d00813b01b40b885bd0b6a0e6404e86d30da216742ca85ed074233e4307841119a619141ee460f8b7234042da8cf90b7a01b4057835b06da096c368860e8bdb01b405785bd06b60db42da825b0b721b445758cf90bda3402307cae50bdb1aa48b58d048b470b0409241718bda16ec32185950b3a169c03680af0bda16dc21a809d0b4616ec26c836d06b609640b8860f07ba1b443698645a28a1a0429941718b6e05c467c463f9982105467c45ed8da61b441b1835b22e60d8c1ad82f300da17b42d98399015e0db412d85950b4e10d404e859d0a662b0c1ee860e8bdb16fc1ad806d015e1b4c368836d04a61cfc39591450d0217b431f86e7047e030a2f6c6d10da64514340835b06d20b042d1859509b21b54368859d0b2a14cc59b8b3315fa17b43228d148c7f333c31f8d148dcf1b9c63c4643998233a4680460f8c86183c6644399847e0e62373cc5b0966318a363c23f18d519861cb8647a2761d4a321c411082a32ea31fc4b319e1183e2078cdc818f16e41ad8369058216d426980c71a0917a61cb85f10bd21e322f6c6d30da22cc459b8675166917a63f887da8bcb456c1e545cd8d5219e22e5c51b079517260fa85c380061b9c3a640cb805e032a0b8c6d70da205c456f406d8da21b4c8b4806c897712d41b9c02d0b0d069633c880908d1031e0d28d00817f12f42c3406d86c60d6c17b80bf17d6031c2de85bb007634146808cf90d520dcc31f8c8b00da0a8c25d458b8eb619e43ba880e89771b5c36982890b861dac67a87dd0bbe1d5c187c223043d01b636886d51a0233e43548b45013a168c2ca806d034a191c59b918709b1031e1b1835b05ee02fc36b86d50da20db412a858b0b7233e41878c6b1982088425d802f159a2b243a982a30bd2201c330878b018d162e1b6835b017e09541b182f71a0a1b4467c830f1a021aa45664587872e0dbe001878b100e1b6a061c35b06d20b0436b86d30da22b345658ac9156e19d456383cd0bba2b042e480c2817f02fc1b78bea89cb201c4ac44bb9982100e017913304410dbe21485b70b661b5c3688607047216d46358cc109d2322c017916285ff1aa42f9424f897a0acc58441258daa1b4409241a599f230a464586a9049d05c65b985eb16e1049638981250c8a190c55d41258da21b54389806d0c8e2baa08bc8070fb1032e8c781f4818f12941cb40c398de342c1588c8c817f02fc68280c30b3a165429a836306b60bdc1b680c70b7a16e412a858b0ea21aa468040c79a0a030c2ce85950a6a0d8c1ad82f70b4e10b417f80ca818716dc2d985b50186317c6718cbb005e08843a988070e8e07d41588c84818716742ca85351a0a179c1b1835b05ee1b5c36982210eb21f243ce8c430a362b1c8c983c916722cf430183df0b92030a05fc23906c60d6c17b86d70da602fc08b80c70bba177c1ef82230e0a1f7a08bc59d0b2a14d46728cdd04821eec62f884d0195031e05f859d0b2a14d41b1835b05ee169c0638d05022e09043dd80cb0c1e10b208bc6d70da6341c3c38aa31672172c59e40cb8da61b445948b2d0cea2caa063c0bf047216742ca853506c60d6c17b82231a0a087c3ac87c90f3a1f7c06586d70da61b441e28b3f16722cf42f785c91a0d02fe36b86d3017e045c11c86d70da2181c203836306b60bdc2d3859d07fe16742ca85351a0a05c466980c7024905c63698171164e19d459140c78dae031c28d8b390b9a33d2092d151043e1d643e4879d01970f2c28d80c7988e0f8461b40bf84721b5c36886070e7e167436985a70ebe16741b1836f0346165429a835b05ee1b5c36985a706da08dc20180bf018e032c0d28675024a2d0459385cd19b1069636b89ab16722c8c2e684ba824b1b4c3f1881e81972f3c1148d0c818f169c2ce84030b2a14d43698aa3154a2a843f1867519c902fe2d3859d08060d8c1b781a30b2a14d41ad82f70da21b1c0b88587018e1794272409d8dae1b4c368836f0b4e16742ca836d06c60d6c05f80af0ee2096404e86810cfe0484065807b07a60f4407981a30bba08dc0d281250dae1b4c368809d0cfe032c1e885dd0ee232ba065c0cb19a502761b680bf015e0d6c3b882590dae1b4c1b785a70b3a16541b182f71026177c2f6807b01e6068c04e8435079e0f4c2de81a510421d8412287e6813b0d8c1b7807b015e) (ReplayFast.packedGroup 6 0x11d2552c2ed0ce1053e0a7817492ff1414177817890d325fc043809110d125fe4bf8089108d13d627a850302ad0566282817482ab0554003815891f314b41ed800908ed22ae2a7855508ed01b603688f88e1701b445545ab80da1c2a1b8c06d0b550bee036837085f30be41a982fa954300e40b68a5e953f12cc1c84a9d80520e4a54dc0350e82083c05080729533141c20383dc951f05ec4d84a8b95962b3433a8ac694ef141c539c42307b9299e19586ae94c715d419583ee92bf25a409c88a6913b257c09d889c8f0f0a8c252878694bf03ac0384a07855e281a52ec7c50ced29664f78a7d0166218a26bc4d70581069635481a494af21ac05e4a559446282c09e88b294a7103c0148a3da28e0f1a51dc035041e01d251bd14f079128c610388e28fc31f841e3421b8446086a516c1a90179162e2c58220943700a42c34a19848e009c0f84a1583fa1b8a503c02b22c5280e89c822093ef01ec1fc83d893d7008c4ac42e385c619ba1a5c1d50dd61b9c168848b01ce0d2c0b249e9833e068c18a812e93cf153429a49c380fa002a4d9c319046d267e19d81c8930f088c31f497d804200ac6b2495986de0e4a139c27301ed2546331864c812b036404a4943804200ac6b3493791b61dde3bb85af126e408c7f689430f3a103449d49438b5e12cc49dc5bd212924de2d787770482202c8294925881a0f1a2e2c241081a171248dc363050924660f281e7122b088c14582c892230a7c07f45a38056168a486cc29184e0dc2485c2450b89242627c8178920f07f439b49039e16003c6b647dfa32a087a3d7c01f0f5d1dde3bb87de92030a2c15348ff85660a223f3c2230fcd23f63bf821e8eef1ddc2da85af212a00bc46f90528eef16dc3bb417f86da1c040bf48fb838e035a47cc31304de0dc247acbbf177a0dc2476cc3f187a0dc2473d19504391f3e2d787ce87cb0ac414243e187ca0f8471648e38516079a46fc2b122fe1d9c31f912f04461f9c0f945a383ce18ec103866303e619342d1874a91bb3af41d78d3a91b716bc85548d784460792469c02b03e523461d78d7e919712cc3f947d180421f42461c51722e123060f481e501da22f245fc799079122f61728216904f11ec23348218532079a3f0c8210f3d174615182888b8b209c2e285d10be2087437687e09177004400f8644916f457c1b648b18d0a1a0419c86d086231a1c33f83110d4d165618b86a68593087c2ca8286858b0b241aa82c4915f03ec24a8476915b141c25284789157148c29485aa91431a1435383530d891e563ca8468911b007c007836c90fb0f2c43dd1bd08cd21d6011839490db0074749479d8a2e1e72435c1250eb1219e0e18464909b0ae401581f4904f0f1c38f879f0b8e2086376821c903f091410e4815881a0e42409c7a30299202e158859c8e671ccc1a84807880e069c06b47fd847e009c0fa47f3805e0e523f8c0130dd11fa611f821c8fcf081c0f247e3841e078a3efc5af21711f7611c875904391f6e0af800f003e052c390836c8fb31ba43b682848faf1b543eac79f078d1f4600786d48f9f16b485d47cd8b5e414a3e5c299239d1f262d690808f8f0a1408584648f831e6c3cf915f0dda1dd23ddc505025d1ee614d81e88f5f003c37447a1805a0e523cec3cb237a1d7a3cad1bd07911e2e00f86e88f0f120c14882668f03007406d800d0c8a1bec04a477f844607a230ec3270c391df63e988268ef740fc3bbc5af20451dd610f82870ee3088c3b7c28b03d11dae1b183948ec7003c272c4e508891d6e014875a86930a141a4814a8ec3145c1e582890e621e7a3afc51708d11d6e20783968ea3182c3a3c1930dd51d162f7886c8c3f074430f42198d9608623a1c1d12349032e01680ca85270a4c473473f83a246ca394c4eb0e511bd636586f4833307440cc46698d9a19a2356c6c90d591abe36486ae8d571b2435546658d9a1992074c1d501d103960ea80e482cb074c0b2416183a605820b1c1d302c51a4e36586928d2f1b2c34b46918d961a4234ac6cb0d29182e367860a8e6b1f543ca47338faa1d0a36ac7750da91cc63ba876e8e571dd439a47238eea1c8a38dc7750e351c0e3ba87028e4f1f2439947198f921c6238ec7e90ec51c5e3fe87c08e271ff43dc4019902a0062384c8150f8d1c1640a87a08e031f7439846fd8fba1c5a37dc7f10e011bbe40386fc8b1f1f5c2c746eb8fa2163a373c7cf0b1d1b8e3e6858e8db71f2c2c743518efa0d4236cc77b06a10066377801880071b6400146d58dd6000a222c6db0005039e0ea80e68377073c0dd419b888a066a368c6d10e3912ae36a84aa8daf077439346d383ba1bea327c1d50c9d09c6367827081bf13ec06f412983b204a2090c1d70241186622986188ab71b4c2ad40f783ba03da078c1dd01e103d60ee80f481e70774079419f83b2067a0cec1d90339068e0ec81a28397075c0e541c783ae071a30bc6d70c2d185636b86148c271b5c309417983b605e20b9c1db02e505d60ed81748d4f1b4c35346718daa19c2362c6d10d8919be36a866e8393075c0e446c38da21b0a360c6d10d811afe36886be8d4b1b4c35246a38da61a8a350c6d30d410ef60ee83bc8dbf154c08e46c78632478a0dcc033037118fe1448595043d0fbe1a8858f07de1dfa307c77706a1169e1a887810efd167614482210b2b)))) (q (q (q (ReplayFast.packedGroup 6 0x15d455281db125607644d581cd0c3618cc3188b2f167a15142758b0e8d27075c0ec85a906d61b3c3648b390c0a17d430a468f8e2e1a3434781db125607644d581dd1102038c2d28367039a0d4439b832103fa1b9c53480570e522cbc34986708dcf1c5c346868f03ba22040718a8b0dce112459c471783ae28940ec832b0646181432a8afe8d1b07644d583610b3e0c041848af90d1a2cf2373c1db125607644d581d7144a16940e683510e6e0c840fe8aa50d262cbc2a284eb020e0fbc0d681608d27186c3178b3d0a961a4a347c1dd110209b45458b388ca716941b386530cdd1a3631886a68d0716941b3866e8cab16941b386550cdd19961b38359058117f61b5835904a917ee2d4836b0bfa1852260c61b0cd10d0e3418d0281c7165c1ac86730e661b041a186550ca6038c0eb81db0b3e0d8433986a503ba07340ec85a906d628944408b3d135624ac5988aff0d96152c18484e70ade0b3c191858d167209b422483ee81c719cc2cb83590d821904361859f06c21a940eb81cd03b6143428c8513068e2a3c36580e302f622cc52a8a2309ce1b9c38b84c081c71b2c0eb81db02aa07740e681d912c221144ca89a902720b3c19184e7098230ac3e187bf0d1e078430786db01c6058a1a1c7330efa19cc2cb83590d82190436181dd03b226bc1a18665116605ec4228449088226b42fd89a48ccb0d1c27882db0b3e0d8433986a5151e1b2c289850d03ba07340ec85a906d61f4c400858d0cca1a341f78a2902f6211413689ac945307740eb885304da289a1a1c59f06c219cc3528a8f068e165c1ac86c30bce1b043208c17068526be0eb81d9145205ec4d74a8f83ae07645474c1783ba0764459817b064e21144c484490bfa26b2459c1dd03ae214c2248441144e17ec50f434783ae07640ed889f02f622ca1a1c34506860d1c289850d03ae07340ec85a906d613c43e988010fd61634332868b0c16289c0bd89ac8efb19cc2cb83590e661b0c2f386c10c82167c1b086a503ba075c0e685a906d6076c2c687ed144a220459e892b16762ce4365830905b613c413684490efa06840f085a7035e06ac401c64f030e05823f6c1d913551df640187ed0cca1a2c30546678d9a0b6c27886668e67167c1b086730d4a07740eb81d90b520dac302867511021ccc3be826d18511df60ec89ab0b3e0d8433986a5167a152c18481d7144a15d419586c9039a16a41b5877d0b4e20a48d38641182e30a62c68b38982f07340ed892b03ba22042d2836708920fbc278866f16751df60eb8a250aea0cac0ed892b03ba220436485a506ce073416782db05a62bfc59d8af915162ce4224866f17e6190432c8b2f234e2cc4271877c951716a41b5858c8e67167c1b086730d4a075c0ec86050cea26ac59e8309144a15d419581dd11021b242d4836b0bce185459c85eb04da112454581db1256077444081d7144a07341b5835904aa0964057873315fe07dc534805705ae039c16886d88e6704e41678733037519d60eb81d90cea2a3e5478a2a9823090440543998a36172c354839898132fac017879307252ffe19e860104b616ec3624bfb85ce049c5fcc4ff02f117c612285f097e70ba4319867097df09e407b4beb805e1b5205ec411048e02f252bca5704412f961ed844b07b92f8634c868497af17dc2278616979f0db48af82869797007420885e4978f1e7c1e54bc38ed21eb41438467051611ec0984ae18b121b021e0c5910b260f041d34acb865a07a457081e69157112c4558479159611da5dfc48108cd202623388090ced2ef62d4859f07fe2d6a5ddc25501992ec61d48b40975b07740ec80a7176d135e1b381d706b2076c020815109ae054a5d2c1dd03ae0dac1ac80d3019e00ec12a4ba1896e45c25cfc15102aa010426c4a4383ae076c45c813d14852e1601c80ce970732442d88c7e96e712d4157917096e333bc2d88ca496cf0edc0384b6583ba075c5b1c03d0846033a5b0cc350b5e31125aec1dd03b202925adc1dd03b2029a310c1d703b603f43104b4786121a4a5a2c5a50b2e16ec2de84de968722dc1444b4183ba076c103805700ee2e1a06ac23503d1034e069800501a92cfe037807508b61b5a59bcc5d0572309259ac029081e161a599c2dd03cd2cb616d84f102c60fae1f580e6965702c419381ba9653110c2a086e6964f16441db49fd85be27f2592c2db0cc9072e2c481ca963f00cc0ad4b1da3820cc40e484cf0afa11e2118c233045e0bea116c22d04620bea58dc07d08460f6258cc42907b12c5e25a8464962b11442bc843491370fe411a80a88da700d444d806f0da628ea589c33f0b1207222a8c5510d492c462bd867d0d81160e2c1899e90fb145443e4b0f942a1a4a584c1e905ca0792582c21503cd1cae395879e9607116430b4afd862e2b4257dc20f15e12bce83183af20a52bc60f2831303cd2bb628a846895d7057c031479d89661e72574c52d08f12b9620883ca95c7153c2004ae185be2b8205ec3cb237e02f2570c277061a0bea56fc51b0cf11c6e38d87b295b72e3456bc1dd03b600d4107806e95ab12748d1849e95a3178c2ef84550c2d2b3e2c186dc8e4705341cb87230f252b2e2798ac98afe0dc2560c52d07b52af6198857d038d2aee03c80eb086e029c18c851c956b01f41ed4ab389ee19ba558c4f308d61372554c0fd09aa) (ReplayFast.packedGroup 6 0x2d921a1c33f15c1072e19f81ca82b30bbc0ac432b86662c42180c2eb02e90a5622880f284e30c6c2ab86a4843312f41ca41cd84de094a0d0c2e7024e0a820c8c27f17ad063e11a81e482333b8477a840d1dc904162c781a101cd03862a586968093310402481dd03ae07340ec81db0686186c5f080e1020a2cec3668219144a24ac440811909e218142ba818f060a0c040c8818906122a8c57c8b3d0c6a176c5978b2306fe2ca4132c7130919063e08281d7144a0764620804906862f8408c86050656038459d81db12560b6c0ee888104321b342e081cd031e2a8c13280850db21c74115418f820a073462081d7144a0774440821903b624ac0708b3b0d9a0b6c0ec804906862f8408c8605065613c40c78b390aea186c2e085d70bb22cf4591854b0d2e110c50a4219820a1fb208cc59706b21b0c2d986c0820b038402483430c3631042e081dd03b20d1c4d784f105b6041442281190432268c33487f90ffe07f40c98271135a1754547853d0d2108660eb81d912c215a40ee8845068e0b6c27886cd039a110c29d82188233075c0ec810512c215a40ee884518820d1c07089af05b613c436683430c36073428681191346110c10cc7d3100219a208ccc410a1a075c0ec810512c215a40ee8845068e03844d784f10d9a0d0c30d80490b82073410c87f9100207f43e98449135a17542ec8a8f02321a5a10ccc41068e03844d782db09e213041a1410598820d1c07089af05b613c436680490b8207740eb81cd02f614fc4298105151e086428d8513052a28742ea8a2708921d1c13842958886021c371870507d908660eb81dd10a601241a18be10c3617040ec86690ffe064c1388a270baa175c0568a1d13ea02245e6410598820d1c07089af05b613c402483430c36170410c40e180920d0c5f0861b188217040eb81d903b611b41a3853902f614fc1a8860501c22a3c33a83090d22205c3b981051442041c60d829f0265041630d81d70c66281408282d3052903860eb81d9188201245f0853902f60d4430285670d920774429853f068e186c0e681db0c5e18c40998a21140a13ac08382d301c114e6620834700922f8430d85c103ba075c0e681d903b621144b083510ad2181436485630c5e18c409989a7132214e427582d30216038660d851b0a32302c24481af0f7a1edc5d381e10dc603840b2456383ae07644b0832b0ad216941b38a8f0cea14f43488811145e1ab4320866e88db158c59c846d0d05158e2d283670cde075c0ec8c4100920d0c5f083510c0a16cc1b5835919ee17ac56385bb04a911b62d4836b07df16cc30b43518b2e0d6432886c0868b145c0e2434399f616c4653432380f60f6a136c4d108f107de21483dc83df0dac1ac89f0836709b430541b184da11243a841af80f60fe41ed41aba30211920c6c2390199038e20882450fc101265b081dd03ae16a41b5804910a606bc545818d068e038c4d784f1039a075c0ec804912c214fc0d581b10c0a159c3e987eb10020b6c0ee8853144e19a42d68270836306341a380e3135e075c0ec804912c214fc2cb81cd06b206c40d986c50c82199a0d9c5a906d616340eb80490bce06ac0c6834701c626bc27881d912c214fc0e681b10fa61fac5138a290c1906c60c681d70092158c2b28a23143e17fc2cb83590cb61b12071c1ab03ae01240c681d9036206cc07185630ace288c32986048357075c02485a906d61b3c0d541b383ae01240ec8961031a0d1c2d2836709d6139c5108a230ca618145458a29036619bc3388bf30cb218bc5028a0b151e0c0c08282d3064a1d0a0d9c1d703ba214c0ec89610b52167c0408087080a28720d8c1d703ba214c2d4836b035f11240d540e3831a075c0ec804912c214fc0e687d30dc6206c3db80e28357163451340e3831a075c0ec804912c214fc1a380e30b4a0d9c0d5861b0ce106ae0eb81d912c20d842cf81db168e28ac353862f0c6228840998107091a16bc609404986c2167c02481ab0d0e1a920d5c04901c60d0a024c1d9031a05ec2d4836b009216344d64049831a01240d581dd03b205ec4228989016207740eb85ff01a62fa20d5c18d02f60764024898903ba21142b483470b2e0d842cf83590d8a06ac32089af09e206bc29e89b10d4e186c592865b0cba1fdc4d48995059a050c5954049809206342b4817b068e165c0ec83610b3e0dac1ac86010d8a19040d589af09e206bc29e89b10d4e186c592865b17fe19743fb89a9015e26541668143037506be0c6834703ba07640bd8845089215a40e6866683570d640ec817b068e0d9c0eb836106d6076c32a8653132a055409c890c809307740ec818d02f621141a380e303ae0d1419581af03560c9c1918605131226542fd8655135a26bc2248b2d0092015c02586e912e21d340fb81ef0bfa31ec3598664831b16a41b5818d185106b62ba8a66831b076c495868d167613c416d869303b226ac0ee888103ae28940e6826d089206b40c78301060a06240c68af9154611b402b81df14d106b60ed892b03ba22040eb8a25035e06ac1938323165a2b1c57f804700ae27f4534418f835a112413683ef06a2062c0c7867b0642193c0d48160835b09b40d981b1035a0d4433d832110051a3634981db125607640ee888103ae289407185a50d1a1a3c16b82cf05a629a457f8af91516195459c86050892)) (q (ReplayFast.packedGroup 6 0x172488c4c2d855e342425b8c2d1a0e11ec1c28d0b1eae168c6714d0b8ebe17248014d09958e4462461d037208a0acc25b88c31f9d341e25b8465185b0abc6164d05870a0e0c43d4d0387c638c2680c3e31c6533f62d791128c4318842de85b9206e43cc599cc11166533e62d790ec8c4333ac24085bd0b7216bc2da862119ee401c158900304821672310cfcf207e21ec31083e3051603547184cf78a2e33d65888bbe99d716f42dc8cea99e30ac400880210dd21d343b68a3103e533ae2da8743180a30446144ce9853a08d42ae4ce58a620122671c5b121e133762d88dd499b316bc81f45c980560abc12085c899a716bc887478b80221e2a667c2af0c7d33260d48182998b16bc87d4cc18e6202a265dc5af1ba121ee28b887b0c3d32be8d182af130d32ae2d88ca38b5e4442646c3db00920fd41b84a2b80560abc5a148bb803e22ec1b681c5027f1cbc8af8a2a81530a2409f818280d7002411a818f00d602a2645c5b120093216122822098fb16c47b34c798bde19e2639c5af1f7131be34485e298d716c48834c638b62443262fc5b121f1316e0138bc68f831f041e54c518482464a551c0271545163e2d88fd285eb0d642cf836105ea163a3dec5b10f7931362d88fbc9893145c81c4c478b5e4002621c4fd093d2bfe1598afe987f00940d48c17982e0db261ecf2f01f23e0a61dc2a302a928a601281a914520db261bcf4101f23e423bec77d1f1d29de53b8bbe985b1eac3d9912f0e62234c518ca3107c930ae00a86e88b470a7c2d14c299f7e03e47b44c178e42053252bc2450352009452b4c059e5203e47bf430fa2720c3a5ffce9901f23a1a5f9c5150fc92cbe1b686e9165d20a625b868311fd13b68d381bb09da20a25e3c2410dd21d343ac87e696c30a7c5b091a296cb0d6c588c7ad16221eca5b1d0730b6641ba5b0c1e7168f088c1038c04967b09043f3c21d0fce07c259dc51b07912ce63ac876d0ee909c613886388d3718ec31c869b093d2cce2da90ee96630ae40f94b2fa2be1d643ba476f8ede0a1a596c1a923412cae33f8b2986661b12575c01f15d52c9614e81e896470ba45594b11a2722c3e398877495ff3ddc1578fd495f31a2457c495192a218ea57cc28b0c792b1e0158ac695ef44e445d4ae18fca2b2611191a2958f0abc89a4ab180560abc2e44a69882229a2552d12b00564652359c0270d652a8e8ca919c95330abc3ec4a8f894a0532545c29105091b0e1fd86c293fb088c4fe4a69848a1c1a533c3710e16124c2394a6381d6157220fc42b083e0dc252fc3c90e56060a455c8ab0511200628b83cb237a2efa359c6e910011066359852b0a4a106252ac02511cf09144734a2b8306050c1444a298e02060a359c3dd0d660f6a513c2af22d928961209162944716642d083ff1575288683b80fb1e79287e20787f7178d28767c580f91e6d281683a80fb1e7513a620784e893fb0f7c21b49f193e203f407c8f4693e33e5c07d8f0293633d5c07c8fac935f3e5407c8f44935b08e440349ab896a1d7a0e5d1c103961a1a3dbc15d07521eda3d0c7a11ee92696016836f0db1268e3cf8924932b08a410f48538352214a4c4c15d075201d24b8c6d923022c5a3aac68d0ea90a56038807504fa0a52495c92b002a004c781492b9c22005c6fb48bf917e00540098f4a917f394400b8e06916722cc00a80131ea122ce72c80171c1507860f0881c90270ea440948ab83061c9c3b6489b89f613fc52f471780121c5c1ee4539897a0acc29c4881804600b46b94853897a0532422c02d082a09140d48a568e8f008c3a3481381b201ca401c48f08e520063ac87e88bd3091420a85e88fff0ac47fa47f990261d9a3fbc0290da91fb607580a483c7085414b81e28f87462423247bd9f7a03e47b347b781b201c22fec7930f6617f23d0c0f91e311dce3b98fb88f0b3e3407c8f3a8efb03e479f477381f23d8a3a8c4b307291d1e0168d628e873eec07c8f648e6f008c1d783928e6704fc8b842cb85660b2a391c731101d14fe28b853e86030c0403945038a0601ba38bc00700121c5a2adc55b0d091c5e07587050afa033a382c007001203ac8ab80cf0deb0cec0e346e7917e1e1236cc4b50f411b4e25983968a0747840ba850300e51b36279849e8abb0294054855d0a391b0e1fe83708d8315e44f3441980f60fcc1b8841907b11ace21083f28d4f06140c0469389e6128a347c4b5005a460a346c02d0dd114f60e7853c8d171a2c33b4683a2de119233ac6df015519a601684e487ef0cb417d43f387e60fda333c3af10e919961ee8be51591197657b8a050276241232cc57d0db919567548ead081a3a9a319c4750c6611e2329c60d0945193e0ed81d9025518ce2a684a28c630ebc6a2462f8a2e119a310c51722f1187e28b83c88c1b15342aa83da8c1703f407d8e7a8c0b01ec20d83f307b1180626384748bfb0e5c2fdca9908d117ae2968ac111560f722ebc51722b90fde1fb83708b1f14cc024458d8a3245e22b3c07b0a5a2b040d783f70621158e01684b510cd14fe0e184668a7b1b2453141b183aa06c229cc02d0e45144e10786d28a1b0c2430f42df85be2cca278c0f922f506ce22481b289d701f45b144c180f6226a0a7c2e1029d12362bb8ab088db00bc0f844438a961bd20ccc54b03310fb627e8bf286a30104310434780fa) (ReplayFast.packedGroup 6 0x2ce412186e9071a0e1a0c4c5af031606242dd837b020201ac00484610b622c4486c8bbf21ba141c34c8be10b6e0b6a254c6990bbd06260c5837b090201ac00484610b5e16c438e90df031240ba16dca770cfe0c2c17886bd165506261bd8481162211942548bbf0a1e005c414818b0ce60ac48bf8c11101633c431f87670eda098411e8223056a1c640f4828b22ca0454089818904561d743b28a2f06421abc0b182db0c951c7608085b3134a436c86e90d922561c7434c87591cba29dc38c8cf48ee7141c5df474385322c121bdccaf0e8612cc1bd8b110ebd0dee1bd87728f7b10343ce4773905226c21bdc82906f61dcc2db8c048ee732bc3a187bd031612cc3208829001216bc588877308ca11a41c285071e320f74595842717fd0dee6578743005e12cc341917f0bf60dec3b3913b11951d0e6578829187a30a42d989010e851ef641487bc987b30f46024f25805e11948c083949e3312cc01485fa995f01ac4148cae9d5b16bc86c4829855a20a273bc2b90ff917ee00486d50b0e1ecc2fd47f98ff223fa717d073211227dc7224829831601ac2d785b11c5e20a423d90df096e437486c906305661a6415b482980d638bc831882921bd38be2d989a521b62b1c8314cf58516459215bc63d0c6e0a2c3318285056e193238ec9f707f21a642ee85e304f62f5a0c5c18b0e3a3f7a480c02f04821f9a3bac1d103a6044238ec71d0eea12040c58cf51f9e16ec80384b308ca1eac3d9913b0e62199c14389011afd33d601786830fce090480185b3200d1f9e5a3828b050e1d9c3b4912f22721f9a5a3c1e7168e07a2621c1e703d2083411649a58b7640ba3bac18b0f42062c7ef871d0eea1db40c588ff05120abc80385bb1f9d1dd63c887b10db20de458b471d83160a960358ff88317062c38e82a5002e310a152c18b210a0a9438e818b188612043ba89a51622119425985bb224126960c590468eeb0a9439ec02f165d1a0e259868322fd1c7615282ad855a16361c2837d12e10ab62b1837913490a960c5806b21c10666145811483171dd40c581990f0a16c467a41998a32118409a84b5005a03fc06381010f5a1ecc39791390f8a22ec0c08221043e19dc130830503321cf438e85af0455062e3ba82ad054a38bc240858d0522062a717cb11018e12cc61ec5bb1851069625981a4854b0a943ba42ad8eea30f430d82a5055a301467ac481031716bc0c542ad855a1dd261ec775054a16c428c82ad19ea30f2156c02f05591cfe0e18bbe855b14645888467070a2cba152c51908c204d425a802d01fe11a48b881c502021eb415282ad002a1cbc89c87c50302088410f867704c21cfa45dc0150da91dd60358775117639dc79a8e2f0b6e4042717c06b01f23e2428c802b0b62419c8d18223043e1d643d88e2f0dd132be6578fa49cef01ac3ba8ead195e146423080ff2346088c10f87590eae1ec473b84669d5b01ac753c5b121b922ee035877511763cd483280f91f123a9c80885b120ce468c14f8223054e087c57b8d989d4f1464552912b0eb21ec4717c38508cd22ee0358775117632be07c8f54917701ac28c846101fe32bc2d88ea71f4a38bc00888ba9d4f01ac86e4e2f853e0a9c6dc4caf80d616bc2d88ea71f4a3aa400a8caf1c5e40c2754ca2b205d38be62d8e2e9d4f43947d48ac7206539de23d8af9a2be05c41438af90ced38ce8af80a897430acc5d047758a322efc3d987310f5a44e4035877520c5382e0178bc6831714641ad87ad10121cbc89c917d0302088410f818b0312098434b91cb045501ae230806a9bef1a642ee4c5b846a468a55dc59b1575168e28b83ca80d716e42de85b500d617cc2d89017210641fc8408241057212dc426874d0f62119423d84810b463cea33ac1af07f208d433a80d4969f09f407a46bf8b021afa3dbc6ed225501ae03585b51ba217cc3c285bd1fbe120400b8007001241b483f9017178e316c0108ec51b3a108c58d83dd13ee0f7c2838e41177e061c3d687a90df61c543c1809302221edc1c346d18d322f843408ad106ae1b42055c6a90b1501ae6e885f3001237dc00b84810b7a3f7c28b853f10f616c41ef83e306ea390480b9081046a0354055802100d6178c31a86df169d01ae6ce806b1c81381e11187de9bef17cc3c24dd18be61c8e2d7907c8cf31c8c33c4d0b8d3229da461c639160a230a45bc8b722fd17ce68585f30b7216d468ad101182243f2688c5b121fd342e2f985bd207533ae06a818f0516081c8b0828498873f0407c8f6a95930cfc3624a778c7a18e43068c4291a70db4310d15f11fd17ce2f985bd0b72188456388d2944b00ac51248d38be616bc2dc85b50b7a188409a80ff055e28ac14480150ece44bc469820703ce0a7c53b8d0708fe448c0c78e7694ef44940c78e788c4304d407f9045056616c431f8ac9208517ce2da86210b7233ac2f98a771a15170e01385c322d929de00b8009178e44ac60880270eb23be43d88a769a17002488c917f10161db411f87b114ee3bd22f9c5bd0b5e40fc7e78d0b090200248228d11080e108c75c8245044216743a98759022e1ec42f9864908c934461ee89f70a0e38c45df8d0d9e4a45f2685c5bd0b6a4102595c69916562f82684c6990c7930b60d4824713f52c3e3768b0e918713f433746218b7216f431085b5118630b400b84811a0e))) (q (q (ReplayFast.packedGroup 6 0x11ec797801b000a165c1b085a906b20bcc646846b1f062e440218f3c97233cbc1b381d706b2076c160815517221ba43b6828518ce0abc6134f839e5e16e479ecb9b070e1b543c44709853e001c1b383611f063cf438484750cae3aa27c1c5a506ce0d841ac86370cde19448b94f3d800a16942cb83610b52167c1ac82f30a663232100c36706d6080410b44ab99e6088c56b8f3d1e9612ac0188c670d662fa2255cc8719e60d841b582370bb616a42d2836703ba076c038806f03be0edc2dc84ab0c713d9e1b0835900160f4475d4f5d847e11b27a5c017002a2e9a79ec067190f16c467d40678b4a07740ec85a903b60a7c033864f00e201ac07d83b70be6321a17bc04906c20d6417b4b919722315401087de893b16940ec859f03b6193c096829f09392e6e5cd83af197d3cbe0088017171533ce11a85af19e51ce6396873910de02dc42a473983ba075c39c42518b2e07740eb85a900760334067825108593c661b083591d751f8678c8bf117b2090420687e09e33103c07187e1047e31c275dc2f100911c3e000870e9d6b0bb413b8216938700c44e14eb39c5205d2754c66f156613f423a46a18d42154467b86a49cbf155c33f4e2989f213fc23a4c4989fe3122713c4f902b509f613e80f69c4b3ad475d840d1d6537e60ef863c9b7b01ec29a4d91866e055c36e41c7838e072401c81568e1318dc150453b8066054228fc3c50a761b8c384851e9ab301ec005419d8346067205cd1af017134b615f85bb0585342e10981e482470c5409149b384ee26ca683c07b09e133de249847699e3004c22243f785ba0fda675c24103e132be0198167167d092e0f481e50516081c12541a3825604bc2ac81a29893049c0ba4c3d987a312428b85192151312685a851b213d30f67fb8feb0a2a3fa261bc03f02a130a613f81e4980b301481e8fcd0a3640d2602cc050a3214547e54c0598923f5a332c60d0cc92ffe2a783cd0a690bfe08b82fe96c70b9c0a84aeb807608122afc45d0c2d14762af81a28247048c28e4a99850a1d9c89d821894ef18f431b850105d219ba089c15f001e044a332c4f30cc928762a684f30aee0dc23ddc7bb0c75232e1f183c890530cdc160414797ca051c1ee47738a0a0bbc3374369a35a0da22c6c8cb0ee628ac2c680150b5e0e146838828919728ac00882af005601ac3be88cb00f61d740058037134a26c611f9162934b16bc6a348cb9456005409f8e248ee701ac5158015002204fc00b877311961d742c68eac919728ac00a813f002e232a3b9c2af005607ac465807b0eba002c01b89a5048207d43a49139043a16c42d782230ee6468c6ac49a58b5e376a465c02b1c4e37e412085b116c238a2414c5b321c61d7472f461d8ae618722f4c0290bd106c636781b0902b003c575451386ca144a286c6cb0a192006075803100e505160ed81d9025a3002072c67b01c904fe15681450b7a20540a2813f002201ac4148d8d2282027475c807b0352200481b4829902a051409f801100d60abc414800b00f601e456385b521de3bd40d48800905300dc01e87851a8920560a2813f002a38c456385b51ce1051609f814521a2145c40a48018a2e200240acb391622453c23383810c3d200652f838123ad1e862d78ee2828b04fc00a800100d60514051880100f637b40d485bb0f42397a400c06b027e00440a280a30002002c01a8d3f035216ec6de87a1896e0acc3fc479d8e4e2ce20a2c06b027e0054008902f1cba36e4157914102891e1611f859c8e6708fc50341458b3a08fc770413f8f0a04fc0a243458b623bda09fc5bd027d0c6e13b831b046d04fe09f8344861b0c341784345945640da0a2c13f0f0a43420a0c6990cfd04fe28b8141068a191409f836c8283145c0a081830e5e1da43d68289028a1d7a0a0c1410e651e163c285bd0f3a437c25b82b3187e1e1403580a31dc11e762dd87858f3a28ac7548785208a12dc1598c3f1d711e762dc8ea88f0b01ac3bec07d229914fe29f837f0bad1dce6968d911bba1d761578cea8e3b470c2cc81a28e3700ac54c46bd8b6e400a152c40d102a0dd41e3418b8d32178a035c06b1fbe01ac00384610316040424085af0b620a9435e871b200e400425984650f561eb489d91390cce03fc62090051afe1f2c1078741044608c410e82bb0472081238dc6bd054a062c240806b1f9e1a0c80346bd854a01ac2d985bb1f9e2404801438d8f661dca152c06b05490b6e15887fc831701ac41487a080d716bc035418989fe01d2035c2db071a01ac0c5818920da200420685fb8b6e41fa16dc38d00d6062c0c48829143a0b6c3ce840d0b6e1df21c6c5fb09020e322fdc06b031606241c680170bf614fc01790168bf7404c0178bc710ce12cc5b142db8b7630da0c5c38d090204040c585fb0b7601ac0c4800908c216c4840908320fa342c25986750516119416d8e408ceb002433a45fb80d60e3400b81890e3600bc35e85fb0b6612cc841471b8312405a35ec02f0c972f1c83f438d831220a43c2406b80d60624831437b804e3a520c4c38d03120dec240806b0b761af4868864b21e50e3635e838d031240dc1bd80170e791af667b837a8c9712cc5888464871b06241bd806b16222efc28b90d0848717742fa867e831306241bd8481002e002412142db8e364592121cb11177e119428383db07be) (ReplayFast.packedGroup 6 0x6d461b442d83b20d841ac81db05e2241457a810713210efe1df8c0d194a17cc79e8b70877f07bc65283bf17ce0a2400b876d0dd2007456b8b98877f0d1c21942f583b2076c09641fb8b2e0bd20f7c4d7036b17cc652410383ba076c0378071040e0ea40da404d81f2303400780070012008c2d985bb19da07740eb836b06b231840268bbb17cd013602684150fc21112026c2470b6633b2025c04b0b760bdc025804d15ae165c0ee81d706c216a41b5835903b607bc00480790b7a0bc411b85b7085a1b1457b868101a6176c10181fb186e2d14359825115b62ea4610810307c63092128c1d703b6093c48788b5028624ca127c24f160204ec506424f827a04e451a41ef809601342de8250820707740ed8a6b125a015c441404d80960134081803f230e10ca081c04b0b7a07bc2cb85a9085e012c56b810317d2093c2078cd0849f165c2d4842f0b4a137c1ac836705863224613824f19fd01361b3836106d60d64026890d0866012c0f785970b520d442178ad706a216942d482c7877e1acc0e6c70917d1040e2d285a9077e2f7c3848b9b193501361b38359026a0b0c644804b15ae0134081804b0b7a332a081c2b3130d030e00780518dde1112026c1350b4a165c0ee81d70b520e2421784df009a01442078ce1056612f406140518b4a04d42cb838909be290c1278c4e809b169409a85970712137c00481dd03b62e245fb82b3097a245c43c87db00ae2f4452d81df0c9d012e11180510096315460e804d18ee0acc31f404d80a2012c60e8c5d058e31640268bd9081e3c646188507165901460818009000a0d9c0eb835903b605440a982c109aa10ca025c103058e088c2cb85a906b2012c6128c23183e00bc5588c2f009a07342178bd3047e103c301404d858e165c0ee81d70b520dac1ac85b3085a0954069404b86ce0d6415f82c7020600142d2836703ba16a41b581db0096079c5b3821680970134111828b03be322465f82af03b600140ee806f00962e2c10d8b8900f22e1c009875480970abc025404d8012088c327828b05923222025c71b03ba076c026885b00962332026c1dd03b6014402688308d672e6c6534603800a07740eb81db043a23dc43889ff0ea644ec54e83970752016409d80711719086e3f491310ff9040e08181dd03ae1acc10d86f30c061ce210dc1030446086c60e8c55043e1d5c8af85b311fe31da10dc2c70436308c1118ccf1901086e78c86b30436040c2d98507044607740eb821f0ea61d64897914f0796101c0698239224e1e0442682af1929086e35982c703ba075c65c8c5d10a2086c11c80d3019a101c0188b97000e30941b381d91572302c8e28c8305161c6c0088c9e9573003c60483af193d086e35982c7197231744288c2504361d4c8979127055e320a428c22303ba075c37987390472101c3f0875304391f8601781d703b644ec8978397224e129461d46b38d6633423a2c05d00b620ba359c2c70b2e16a42178359039a1acc3a283df16b62e8c1f18bdc8e8b088c78c85070fc91ace11181dd03ae0764359840f18b21fa411f8759229e1d1442888410fc20f240bd8c388fc30f7c5ad8bb707c6326a3a2c7e90eb2453c11f840f03ae0764059895d0e1e0f241ef808717591c3e2838f188d67088c35991510e1e076c0eb829304460f7c5ad8087175e2edc01787e9047e1d4c89d912f07262ec4236470f83ae07644c580b112c91ace11181dd10e208fc8a883df16b62ebc1f18c568a6b00cc03841038e1e08d42cb85a9058e10b45d2836b06b2095411181dd03b2040c3598535198e31c45f88bc5081e08fc3f045358d660dac1ac825503ba076429a874517b22e8c12087e19316021c438474586d60d6412a81dd03b2076c122821d131623dc4388753010e44ec8978baf176e11b45a083a91539040e2cb85a9085a040c66d470f86d60d843a246b38fc22f7c0718cc6820707740eb81d903b632e462e8be3082a091c359898b11ee21c44ff870f0206012c09c8c0b172e13c461242c7858e088c2dc85b518e2323c6878ab1856218fa163c43306a20d642f382c706d6095411181dd03ae0d8455880d305e2101c024850718ce090410e8759229e0f2c6684ab197b22f6c5e98241055e1c3c558478186ce0d841b5835912191d165de8236858f16e42d485e706d61d1430b82c68e8b0d44219c59706c2167c1ac8780858f0d642cb85e70d8a09142d480af08660dac12a836703ae076c163874511ee27fc55c8139185e30741588c1e8e8b0d9c1ac82c703ba075c208874519c22cdc55f4a438352075c5218a1095ef16942d485bd077d029e0ee81d90012029a29ac40d08222f7a17bc5970b3e14d417b478185e2339239cc1dd03ae2e12299c28b0c9d0e962cb85a9074a12ae2d98434840316a42cf8cf3080208041e68f1884030804255836106d633cc2cf85a90802088c1ef836703ba075c1ac8739001201ac1ee80cf0a6614b45cc8be70f0223d2299c5070b2e167c29980fb01fa3cbc5c78b8917a62bdc10f4b8f9ece1e045c78a2917193d9e5d48a2917553cf614f864e9723017441b47398402167c2d48cf31ece1002100c3df19e6167c2d4840106c20dac11b85db09560804643470983ba075c39c420186d60d8411b82230b4a167c1ac820103ce0a2c14f8709093e2e44646c52d1d752e462cf85a5093e)) (q (ReplayFast.packedGroup 6 0x2a2053c2f706c20d6417980490a0e005c101804d1ece2e8a045c3d3014e0d841ac82f305ee022c0a28bb5175601241c0822104720efc59c408b86a20f4c053859f06c20634351835905e601242838433196230d465b808b0d1632a432789150bc510ce17b835106c20d6417980490a0e00542d88c4b145228ac5fa80a318e90f4e0c68b82814f06341b0835905e601241b380a703f603ec238846f054210cc2508c911766300c24283d3164112862508bfd0efe02a2250c0490a0e0d440eb81db0cba0a446258bc90f3a45f2219c36106ce07ec07d82a106b20bcc024847106a2075c0ed8c7f1962301c148865c874b12141488af4831b07ec1b0835905e60bdc0c683a508662eac1018c34886707740ec84330d622ed2219c1dd03b202a411180ad17810efe283835103ba075c393878b19922e1c5d1803100fa03321c0c3510092141c3ac87270f1633245c389c3174502a61a880490a0e076c10f863f0eb21d5c393915f030602a409c81430dd2248c494838108d6249a1d2c2f718fe2ecc101c07b0405063617b818d06c20d6417980490a0e0d441d28c7f186600545148bdb068e320401691991e7a300a1d2c3510092141c1d28c3518a600545158c31077e1a2433b880d0b7a1a3461c43bf86a200545158c3101020d842d4836b077e08dc2db86170bb90efe21985e318890e96024850706a20efc65b84a101160e9463786768117203440787270dda1cc40c0821f0152022c37444a18446087c79e8759180e1c9c8be43bf85ee0d44024850709420efc111821f0eb21d5c3938e3318550efe024850706a2178c34484ab0102468c1df44ab8cee20344078727198230aa250c0490a0e0d4400a8a2901020d841b5823708662fb41a38cc3005a46648d18c1288670fa43f743a586a2075c0ed8ca9045218fc4fa813911c90636004836106b20bcc024846f01f6029c0038507009a07740eb83a517662ed45e68f4b15f23d9c3ab8ba3031a08821d2c0fb00120bdc1ec836106b20bcc024847106a2075c0ec81db0866300c6198187074910ce024846f01f6029c00380090a0e0d440ee81d706d60efc57c8757043e08841118229047203345eb85e1117e2fb45148c44877f141c1a888b318a6306c1df91990b7a00b466643d383ba076443f8087134d0efe1a888b3145631ea1d2c89f12c204ec4d44351809a1e0217ac0290dd101860268c3517ba28a4610405180a20182163c4110b450af6525885900b22322133ca51150202dc4f9425b8d3218e212ac0170da9080e6798b5c839b17d430b404d809a32220a2c07b16b5040e1b0835919190136081804d06a232fa081c3670b5216940268351076e135c1b58103007e085c01c801b028a1acc0eb81db039a12940aa82a30406238c3ec420386ce0dac10b82030ece238c1424203a2760e4c6538011172e103c5c441cd8b5216940268351076e135c081801b0d66075c0ed839509ca1e3c8af81cd09aa17440aa41cd820600fc02683510b5216941db84d70d663c6407e836703ae07641ac81db05820554235812d1e5e080a081c5a90b4a01341a883b709ae1acc78c80fd03ae07640ed8153094a11ac09682031e5e139402680fd001616a42d28351076e135c0a286b30b3e008c0818079009610040e68b8684072e4c60380230ec505160a2803f009a03f412a810306a21acc78c81d703b2076c1018155094a13542358395025a1e3c3c9915f0daa3cbc659917f18ad080e1b58359009a03f412a8145007e094c78c85a90b4a0d441db852d0d66165c5f4870917fe01341b38145007e0d64160800501fa09541a885a90b2e12ac1ec4145809a03f412a810306a21acc78c852d0b5216941db859706ce075c0ec859f06b2076c0a98151094a135423582c1025a002c6de83d30406051212ac1dd03ae0dac1ac8039014601f406786f3085209520e6c1dd03b221a44da8883010a2a9a0dac23f101505ee02580ac828b0e54384879317ba3d2c36a4103804600a45c4404d809a2dc40818033007200fc0e681b5071216942d4836b06b216cc1d2825b058d040e219804d0b4a0d9c1b0859f020603e403584a10542301c241829102f630d2081c1b508660efc0e681d703b6054415e8153054612940a282f5005e040c5a18f2f180d05160a282671801135e0ee81db0a6910ce0268cfa885b103451e41cd809a06d41c485a50b2e075c0ed84d902aa0a8c26b80f9085a01ac658842d039a2a2c60341cd86c20d643b687b103de0732216c36106ce0a842cf85a5094233bc60682910859073623484670966344c2418c18809b07ec0da83890b4a165c0eb81db009a073426b8b9e839b06d41c485a50b2e16a41b58359076e10cc01f803900661acc2d9843504b60732219c1d703b607ec02681510cbe054a026c5a501f206d400383890b2e0d9c0ee81d70b52076c1db80710d66013426c866f02aa1a6c151828b050a1d9c89d843300d6339a219cca5172632cc2598874809b0e2400381dd03b616a42d283b700e214cc0268b98836b06d4219853380d6329a219c433197d135e2d2859706ce075c1ac81db09b20b0401f8152886716f426b442f845218fa17ac2f504cf11ec29981d703b605440a982a3094a099a1dfc1d703b605443c3815283df141c75d417b83ae07644c98a0902f645e20dac1d703b632f40f783bf0546) (q (ReplayFast.packedGroup 6 0x4468c46038c06354c0068dfe8c07004c0078d208bd70b0c1a982a08bb700bc8cc45d180fa29ca2d5c5a10b3210020b0c2cf027a05822d4c18d03de2bf40f4437183a60dc2116c07b04590b8618582e08af315e422581cc8b4b01ec101436384920812129c35306be094a065c0cb06c623fa262c47708ea148426281cc8b3f12443004597903e10543238a9c8b1710441f183c68437088c10d44338de610cc06b445b91a23fe203ac03302ce01d4037845b076d15d64f4812c8ae714b423b4571801a0db225bc56d096d159618486c903a20d5c18f860f0b4e28bc40e86af0886179c2e0861489db09fc1f74263888e098a1a7c575016e17bc276434d81f2450a137c9e304de0d4c12c434b86960d341a783eb87d6059229ac70d05a2122c375834d02c514ce176818c8a3f125c17e40e186120382273c571087a1f4a215c1d10a96285422143b9877210ac1e044dd807203e489f41c98afa0722131c0b104c6039a26bc1cf088202cc266c57305a90bbe1778505238512ee2aa8453039912de32486ac895712ac25b88d90286233225bc1390276296a255c9ef115204f44f2426584ca205a250c3cd080112762668478890f132c07e85d30afa054a242c671042e09dc8d1447186160cbc0c6446fa2be45dc0b8828708ce18ac33b4451881a3142219c45104f90b2e16588fe883f145443e84670f5a44e43e28c7904411066159848687ff0acc1578d9287ef0abc1588f0e87e73d0c7a98f051e6a04fc78b43e99ef63e142598f7c87a736440e443bf87c621ea1d2c75907031c9c0c040e980b603a21b9c5650876147a1b8c4e70dc50dbe1af836505410dae2bc83c086d300140b38caf013201ba0cec00902ce04ac04d831903390d9e013884d035246c20bfc013030e05fa081c15302b613fc08143618ece1eac3e343598d5209042c5435181f2059c0a9434788ea1b0423c433586ba0b940d142fb8012001c06842f78c0a14940e64049809219920a3c049028d0b8602483f6857f0124621429180921b0a128c04914cd08c6024841e845b012420c4203809217aa100c04907e507de024822c83df012411841dd80922b2a036c04900d9076e024870a83b301242d541d780921bda0e6c04906e1063602482fa82f7012401e807d074e28741ee414580fa07da09bc0a117dd043e207802906de2a72081c2e102f102a619a80d2811b257c4cd408b95d214b400483dc8107085c0f240678a2a0f22030c5b909b9012e8a7892480933104030804900ce0fe40258347194e2f045f480150206061c6078ca7009208048d18c8680cf01840248ca70b52167c033404b80c2012465385a90b3e012c033c2030809013644686fd021d012e65f8c4106a200b4030804907f2329c100804d002a00445c38ad71766012c5d7404d86a200b4030804907f22f0402684e5194e0db437e8066809b329c1a8802d06da1bf42d485a5076e129425e8cff009a019e5cd8049194e0804643837900ce303c67a81e8809b0d44026836706b209442dd82be80c3329c2d88ca70b3e16a402483ff05ee08041b0835919f61a642ef91730b520dac0e6404b855e092a024c08d009202a41b0835903de0d440468c3500962f740d4804d06ce075c1ac8c7f00c200345c98ad718ae0afc1578083141d0186046806100970234024808b06a201f41a382f305222ad45608c9b080e141c3478ca48093012c024410386a200941b6870103b501260468103176a327c0ee81d906c20d6402482f10e2101260468c7f06c20d6461a82f116720124393914f0a0e0f24048c0910301023609b8015011a2f04081c1dd03b205ea046c08b020604dc00b808d06d22ff2046c137002a0d9c1b0836b06b20514046849c826f0d441b08359031a009409b86450e5e0bc4024850719910da61a88c03027e303209bc08b026e040c1a8818d004a0d9c1b0836b06b223b41b9870f06d10dce1a884b7096a313c2dc8c3886d30d641b0836706d60714476418d811604dc1a8836706c20dac1ac818d17aa01f41a382f305222b0461c8407097623b20c6c08b026e0d440c6807d02060da45f3418d811604dc5608ce7026e0d4409f818d068e2f6a0c6c351027e063425a8c80831b04dc1ed850707b2101c1a88373038a007c0c68ad717290da609f8bda826f04dc62041db835205f209bc13703b6022c0258c870316468c02581d906d2302c66a818707d208a44c0436991761e7c1b0835903de232a0edc13703ba076402580ad177207740ec80ad06c20d641b48ba303de076a1b4c35106c20d640f78a28826f04dc1a8801f00562e5c56b8c5c826f07740ec804b015a0d4401585a906d60da45d7818d07c604dc1148c6d0bc216d430b436986a2007c0168ad70b7a2e52179c07d16310a4603e8ba483b707740eb86d503f61e7c11c83cb080e034a09bc35103ae076c10f88e913f21d6409b86e883f71ba489e418d86a200ac0168c5882ff00940d4817e811b01ac47a408383ba076404680831085029e1b48644811716941b383610b3e0d64179818d07a6022c15084a3014e07ec0ec81db0b62312c60a8187134e227c085899083f707646588c35180e0a440c38990814f0bdc05380a9828a2ed2053c2f7031a16942cf808b09460d841b382a107a607ec1ac82f30152029c03e8b5b074a2f22054c1dd03b22ff45d380ad0446) (ReplayFast.packedGroup 6 0x5fc1688f711e02466c70742d18036118414391790ece1db489787b108d23dfc25f80d109023e820bfc4f70a0214142708197059e05fc8b8917912be03a636880e882ff0b447f18e2f02fe3b2a168c4690f5644bc5989016859f11843578ba11e750a0e28285910a9e14c41fc857484bf062c34c85df08aa18dc684825f0a9e15ec0e6866b0655097e0c586990bbe11541748be106160ccc0c6861104be1944595425f8b221a8a042c6990c6e021434286810ca20caa042c70b010907e608386c2832f138428082d0810b062c68486990c6e177c386854f0a6e19f41858085094a1154174828b0b82186c33981970b22138428285010cd607442f386110bee16dc2da85f9031a0b84198815503ca081c10b825f0a5a11d4200870501020b447bf81f9060a0a0c16743059226265c5858b07020e1432141c2831d263a54748838f116e005c3054283804e07cc3a5915f05063e2c2078f8883f30c7c1fb8305039e15bc0fc82cf05623e2c7c4840f1d210b3e7d58fb3081e3a820fcc31f0612272c4e688a31306262c36584b1059e0c1c13081f886130c244a28947088615842584309820e0b3c5b68b6f15ba2aac1308564860b0c1445c8965020e2902182c30512ce25ac4b6895b1132258c2a18649060e0dc2182c305148e041c46243058ad61b2c221842b102210f451784b7147d0b461688143027a22e445a889904ea2312168c89d05a215bc09d852f121e244c48e86c9087a10aa168ca11141a285c13ac56b087a1b2c215425f8a9e141c29880ff07f20f444e1800b003609d416890b31ec2005c12f42d1897a424c830902d07e6005c45b427587d23e8c7848e131ee624ac2ed425f9de23edc5148ffe83a311546148616832f062c68486990c6e177c22a82e9032d02160c586990bbe115431b8d0905d202140cbc66f09da0792042c18b0d32177c22a8d09010a0d7c18586170bea1a02042cd090d3218dc2ef870b0e1a1a6431b866b09ee140428284e10316153c2ef84551a120ba42e0861b0ce60cac3408537010a06345eb82e108e2185c19885e703a22de45bd8aad15ce2d344a489cf16d22c34522830904c2152c0cb41d18da20e7407489d913b626ec4538985131a271c4cd8969060e09840cbc43d059e14f2074c1d1020e24cc4aa8953127e1b2434884e71035021612f827f04ea0a042a486d101d22d5c5578953152222544ec82d700ba02141828107032d03a63658691102e206440e871305a2122407488a7130a25e44c681d3060e0b5c2d3832913b503a6083893311d620e446c8085088e03a22a4cb790a922dec5568a8515ce25244e786cb060e0b5c194890708851c36174814117c20ccc185818d0c221944337859116551c2e14f8d088da315142a189d8873b12240d6c7b5073a28bc40d8691149206b45c0468b8d16185a195c6990bbe0cac2fa86d08e13145c5e546798cf223fa37bc52d07a90bfe642824505fe1d4a37ac5191a1a0d6a173c2e71891019603d818f0cea019426046f380460ebc20689588dd700bc34a46db847e1fa40138c92809b003c0af804c8d83008c00686e88d632864898881e8d2b33ac898917481a30ac40f940cf819e1bd4068452f923e050c46344bf9e0a1ac4787441794de29ec3608a8486e310f41c5856b03a61b2c1b886db03fa1e9c3df8695082e12fc33983c308c214ba258c6490961105e1c5843d082d1b0e09d813d14251b061c58fa48d6726644e7864913a91ac62598f088d5f3d3c7b08f411e1e04fc78e454983aa074442545478a8e15242a18545138915262a389c10a962d7a2a3c5410a8e15244e946a38d6a1ae433783650c2d1a6e193834e87ef0fdc780411b823603ca177c2ef1b5915b62b5856d15050bee0198072838f0bec0e3468f8d1e2e44443468f80b6015c49841399126215c41b8877065204e41a7468b86ae0bc2344ca65119e016442e4161820e0582258c325096119c62b68a7c89b7164c2d084da8ccb16040a0465d8d321a0432886368c4b0a7c8d182091d6a18ea10cc02d0431080e03e82028c2708d41fd818a8a77059c29d45ed8966119218cc4b30bda0e5c3e18625123507062d785b11bb905f628a9178813f16c404f412d863204a204fc12d001218ac04f817d053e125c37283ed0c7a04c418e8128813f00446ea8011002a34a43158209041604b400487cb053e468c03c807b057e08d404c809b013e04c48e2812b08f613fc24d82bb025a001400480110b7a16dc1dd825d0c26117c0e681c102b612946e58011000211943d5837d0b5e44ec1ca8dba87db00248d1829f092e026c09843bd8a0e13a2096c5b1077a18ac096817d23460fb411a80110b5e37321f6c62b02fa0ef48d18235002201ac8ea83ed007e19746cc8d67027e35f232ec0110cba0ab46b1465d802219742d78d6e8cbb04fc6bf43ed80d6002a177c06b1b9504b6315801101f6002c01f803b025a19746a5412d8c560ef409682ef01aa0fb432fc4970c750fb600885af1bb90bbe315829f02fb00446ea412d8c5603ec005803f00220bbc32f828b053e36846b983ed025a06146c181a902fa1cbc3b482868cbf03ec177812f092e375232ec29f092e18ec177812e8c9f103c48543bd802a004469440f5877a03d4323c4570bc118ae00b80111aad18564fb83f9046a130421483bd0bc1180e3018017002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3c24441379e16141c7bf80211c2a466c7ba405d840e1a6431b805b02523424042831305d209ec0c686bb0b661dcc03b866f0b3205045918681053e08d4301853702aa16d428385c10ce604dc0048ea900ba35d46a88d651ad6041c24086b2826f021468483130d3218dc174805b04f6063409486bb0d0216cc337859902822c8c14f82070ee601dc2ec82350c0614dc0aa80d30b6a141c2e0867307b201746b48d35143e359a02ec2070c6e1dcc03b80d3032e01746a6817f1a7504a6103808500b6342434c863705d209ec11186170b4219bc2dd85b90cae0a7c090812880bb081c03b81d11452093c02e845b1af504a6069820700ee0554094832b00ba07447628ef5158e3ae202ec05d049d04a66b68e991f323eec7d283af0b2d02361898077011a011436f81290136002a090c15905f625fa079c57d024103862c08b288167073c0ea884e816322c419682c080db0cbc036405b8d3217746848085062618dc17485c10c3619cc058866f0ee62c8c53b85a10b22138405982d1027a06441fc808b0d8e03cc02d81df00ee0aa407085e716562b24362867d06720554255829f0d12041e6af8d1b030e354202dc6c7040e01dc09b805b03a601740b1813b0362066c2b5843d060a041c44b419b9392066c5ba410783a615ac18289dd15de151408380b5069506c64eb8b7f03371ca40f08442827722444e88b7d16ee2dac22386cb0275058e02e82d70336372c6bf8d9d1b5a1fac09f832102c5016e103807703fa111c02d88a5129625344a4893d0d9e04ee2b5842a80b7111c0ea805b12ae253c0d8894080b7016c223826903aa1b3c0cd8dd71b9635fc6d687eb08fa19ec39a87d301ce0ec428780290826461209bc6c7027607f44988939126624d449781d5036503ce13c813701e60634018807d067e035a09dc1d30d8e071c13a813b0b6e2b220e3c1d30d8e09d409d833f16260b040e3413b84d62d444438b4d16922d4c5698a330d9e152c09d426b8a8a041c135888b16aa2d645a58ad914721b2c09dc3270276135a135c6cf04d621bc4428855087e0c9c05b888903a615ac09d82d484d709ac16b80570e5a11241f54275908e26f44db89bb137e26e40d9c449036315ac19441939a52061c6bf40e18552038442f8a7914e229d4536854b0361038613a8291088e1b2c070842b1032064c0d98a8d0ad629fa13ac86310c209d443242a992ea25cc41f897712f225ec2b5843d03aa0c12148ca8715222a0454a8545036104e62b58138836315ac0d841fd907220ac41a883304ea20ea09ec6990162342431b82e90cde177409e8685079a064604282350b5504f605986990c6e342417480b10cde164419985ff0d8902ce34c86371a120ba4058866f0b4216642ee8085028208d42508699010a1a0418480b2827310f419440b38166342434c863705d202142ee80b1164619bc3408141046a1b1c28387730626198c14585c10ce60634170833102aa0a7c2d5808b07a203fc005801b0272065c046817f027a064423487ab0f5a1ecc15a872f0c9a332415c81fd117645f479941fd9bd200ec71541919c7e061c79c413d827a3f720bfc2b3056d04f65d08fde827304e43b682871f1904e649586e88167342434c863705d202142ee80b116461a0436387730626088c14580b306120634170833102aa0b247c840b38d321a0431b8d0905d202c43378b230ee6177404283090d321a040a08135157a1684684808505c2023411a85ab01660a7c045813701e603fc4e140b38d321a04684863705d211c40a08abd01a60b842d5829f01161abc1af8df5030e3aba058c6990bba0f7c6848085062618dc17486410b7619ac059830b031a1adc340814105c211c419885070a9e15e436385b303be04f429881d90522073455485b908ae0a7c32b815900ee02c409c860303220744514824f08b63c520b0c823104a07f42458325152205fc470816114c107e654489ed149e1a6c53d413d9a121a6431b808506260ba42ee866b01660c2c0c686b70b26021434c81410a9e37e40c784008273034c0aa8223046a02c43f28e8481670fc41fa81cd0a561ad40a040b181a607e409e81d1027202c4083834f016507e6069808d03f20d7c32a8e25030e37cc6f784511bd907e60fc893f055222e20fcc1f9020e2da2058c1d10272041c4b288490162262a059c95d016621021afc1d1020e04e21a7c1d1027202dc05a810710790cae6dc8dd31afe21146a2430b86161972194c4e306090c962a18690860b1b2c2a1830486170214184c35706190c1e198830c860b1b8c0fe869082c3138c0b042d1867a01b2149c6810d761adc141c6170b4219ba12fc54f0aee073209cc13904be29040588adc84bf02cc05a8a008273223c09c887283a30a4c41a882d016e20ba09ece971d3a3a3c2288e94811b023444e8143027a22620c8cf0d1dfe3c142288f06810b062c12f80850d32177c22a86371a120ba433783ef06ae2784340417f9396277c4b5898f133a0c941a740858316097c68486990d020c2c04284610bbe115431b82e90a0a13dc0bf868b0c220b840c6833102aa24420bfc6990c6e19ac0c5825f0282342434080850c3613dc2c8854f0a0e0c2c23085df05d20a2c2e08673050614dc0f281d1040e064413f85b70b6a0b840c682170a620cc458f89c307860fe41e8800b0036) (ReplayFast.packedGroup 6 0x16d47f844ab9fb616d47f041d9876a0762250c13710163b6a19ec47b08c60cf2245c7172281071625981c4891300840138d3c890f00dc264816d0761116e211859104e60ed422d44859df23bd46088ec488fb00846d342cf804e0b3a238c021116d117660890ae88b72a84382426d95d209b426584c3060d111e296822d0ace06bc1918591088d1146296845107ba2f941d0842104a11146261880288932c7434342938a5a1bdc14985ff1cbd016e343867f0baa016c30344478d8a0d4c199855a867f1e847674273806e3562136c57315d214b413684cb067e155c34282730cfd110e80185b51ff110f621e900b0b6e3f5221fc6bd1f9d10f62dd85b31fa110e628385d28867125c02c432d81fa0cb202ec6e50a3e129402e4431881a02fa215c587084f22b42f2441d881a44b420dc8ad0795105e29188ae88270acc01287d883870a1c8bc87690c4e29720bbc1c302ed1006206843087f3456c46543f7875220021fac4a503710fce23d805887df05442c18156866f12cc33341e38372065c19b82c1052e06740f1424f8566093a1f5c57d032d01b610780350e8201b410243e9852e2c12180c52319ed01c6180807087a313fc27d8070879b11ac366411982320f34877840f21b50f3620a841121a10ef66958daf07c6370a1dcc2af1f410ec61e98152809311dc0248478874b09140fd439d8c5218b4404438fa37a05da1b8c0290da505ce7148172863b0c7428e4363898a149c23b429387aa106c14942b7883a0ada1b0c0fd23150d7e0048ae886a303f401c8102862f18ec18b8636869f00dc1d34317862e1a92189c313046d0a5601b842308420f341fc8307076a11cc27f82948697114c1db42d18ba20b44275433f86220384450433d8d4e04c2139c5b5067903de06780f704e60d5c47d433d89a2038219cc5770afe0f52197cb1b0a9e1742196c1cd03b6133c23c4133826607a2195c5b120850ca600a80111a350c9e740800f1a790c9600a80111a2d0c8611f8b60863f005400b8e02861716bc635426b8a4e09aa184c8db21590c1e1fa83f103990c1615c8c3e85f73af411f900e85ef34ec11f8d8685e3082c106818c857f082c10682bf053a0632108c2770a6506b610881ac85d300a420a866119090b8e25985fc85af12941de4281848e289c8d7828080eb066c03a40d981b202b216ac50703e5067e0cf855319ed097e27c825e85a3115c12f40618b42164c03084da81e3115c07842cf847e455422242c3882209148c942bd97ca0f6c1fa81cc856f109c0e642b586c2052a154c00f179d0a4e21281cc852321ac05d4281804a28b213dc281005609ea140c2811d1e008469a4281804e0094140428386ae0b0a140c01d1ac109ee012801f1a7109e6009836c84eb141c0a24161855e0582099c6c70265015e3a2886f00ae23ca09bc275026e3ac213ac23f048a409a135c5210399094e31c863d09fa0b8a0cac0050012055a06fc19501be00f41294267807210ca129c5930771074e0e98534849f00b454c41fd805a214a0e8c4990f7502160e88084817f00b405f41f985ba17aa0f9c0130bb50786176848482f7108c0bd41d1826a2bfa0e3c52b05ed06ce0208486817b009c05e41b180562cc20d6c03b06c5066e07d859e832f00cc1a8419589f612ea0bfc5891591058e11f840f08da46d41e34161856640a202ac0230f66015436a414980d6408a05bc06b1fd901563d587a3004612d489d805502c21b640298149034e0e5c20a840700d606440bf8163016e065475840b7800e002405b80d6832b16ec85e40b78472065202ac7ab2276008c25a912f0f46011c0038009016e16dc58881970fe60e5c02a8053080e07c40a48239034e06a406b88dc832f01ac80741638f4644ec01187f3055e058a0c8c06b20a502de2db87ab096a02dc0358fc6816f44bc3d1913b0046001c00487f3072e0154029840703e607c40a482af0472069c05b80d71d4505fe3d1913b00460e54159816380a6052a0b0c06b217105661d28220827b2fec31c413b82a2137a09cc45d0c8d04de1208ed682530ac41598f80824332ec6d6411b8b623682083c2810abd03a6183868081670ac47d04087847e091482040859ede0ac47bb4077a2761d6a02ec5072295016e197825305e10166042805b04f62f5c684808500b609ec34c863705d20c4c0c680e905c20cc402e805908ba0fbc3b981df046a046c5f7405d810a1a6402d827b14ee16cc5814059810a016c68483130d3218dc174827b031a03a419981410a0e02342e0861b0ce6017406980870b6616dc2da866f0ee62c8c0ef859909c212ac03b8155053e02cc20b82350a6e24ac1548107057a01640908a5904ce02d409c885e824339ec74a8de71d1e176c746405994da218402c88d4810f1a646848085062618dc174805b04f60634046805d01a603a4199831f0bb2088c2e0861b0ce6185c141859b087219042dd81df0166195c14f82350a6e0484255815503f205840948087026e1aac35685ef0ce104de5498a970ada0ca2043ca4d12de021c42c41299c2e379c3588e0c81d31a64149408d867a0cbc340405d840e021402d85d91a120c4c34c863705d209ec0c685c10c3619cc06981290bce1aec34081410a0e16cc2db85b50cde1dcc591859909c2055414f82350a6e151c02e868f026e065c04681ad01d2)) (q (ReplayFast.packedGroup 6 0x53404282c30b1d0536000814d1efe0bf611f87e6829b16d407d800103520bf422587530eb21e8c3938cc90a0e11e4252814d055e02e4243444b990a467482542fd8352105c07d80370566167c23c82fd0a5212440e683b3074e28342258377141d167e1598001094a1fe21ffc25704a204dc1ff84d782c20f041618fc687ff0e2426b83d38c4e3dfa1e0c161035227ea0e4cacf0237196423c40b98822295a027c12d04a2013c1938247023616f405c411b81fa072205cc9030e6606e2027c12d04a2013c33880b90b7a197205cc251064a0f4c05c8e93158e16d476b40b9802234d43ae89a4809f04b41e9825102360f047c386191fb206a42de8d97009e185417d8001017221321e9c5bd07a50f0608d82510b7a0f0432a8f7e878303ec0b082c302c200047e383c12051046e0968251013e0f4c1ff86150022027c00082f716c2046a1ffc0fb0b3e195404f801107fe0b0a2cfc09f002200046c98d771efe0acc1e0c1a911fe22ac3b385070f462a3c23c42c3800226c2096c5b90259091e3158d97001e3cca0dcc62b1b12003c790412d84a200040dc85bd025a3b6c75e88df1d61078e31f8223049504b6128812d03c6065c0dc868483c706e4128812d0082134c1e183270ce2147c3338edd1d4a2ce48a785cb080e174c17e83c113cd06e6128812d058617bc12385bd008203f400584d3002e078c79d8017026206d478e41978b7a134c0cb859f037117be2de90230b7a010407e800b09a6005c0f18f28858716f409682c30bde091e33d85b5048d19ee09881b51fe917be128812d09a60b0c008862b0a3e046c0088131036a3612161c2510bde19ec0088fc70a360b0c344c5b5204d19ee6bb851b058616d46c74131847e167411082a30eb20d8439381a70872060a096c1311d3204c433d85bd1d723b14128812d1daa1a1600b8e86825b0944096875d0c1603ca096c12d1bd2005475e412d8cfa0004157824b025a15aa33ec67d1bd6004c740467d802e00546f2467b8262094476a80111a8919c675e80111a75199e00886638b62352a192c3251bd6003469e465d9a720044758413182623e3409885bd0caf3dfc0da8fbe8cab189c314cfa1002235d2313c001056226c2194c3291c2200346b2413184a204c4313862920a6005c276860b1e7518a6098862904a1191e82d80151c8918a631490528c5b04b48d14629802a3902313c13104a2367400890528c33416c0088da28b13162400880151a3d18566c38011201d16266cb800d1c7104c609885888c1703ec1f6809c8263094400082af136104b607d84970dca0a7c09681308c0f00542d88e728bff17fc6db80151a6117fe00680111cb117e624b86248bef35ec00a8d1c8be317c46da80151a5d17c600680111cad16262c485bd208d17be12890bf0022027c6ca45898b1216f48224589856616242de8fce8b1306a428d88aa87630ac412542518b7209442da81eb0b120ec405885ee8b1316241d88ef90ba6141c2c485b504a23bec1ac8ef4876316241d88e988bdf162476a85890ac917ae3a687591679176e11a824a876309442c48a2b1d8903ce3e78ef28163134c07e80410ba614a41d88e2907a618cc34c80b101e50f4e07e85d30a52010426983b108ea0f4c2ed4253824e0372058c0b104a517961238f868bb7049c0b480dd81ba079a2ecc7071fe917562d8911c8b4f3ef42d68fb8848f415c21c80bd848e009c57280bd0f2e069c897874f06c1168e3e790b68b3f0b7c414459ba19616b48614599804e0c8479f458ba18a16b48604589954609422c1c1e7136607a22bec7c920f915ee376919c8af30ae42e145779cfe104479f457589da414a128c5bd04a115be3e6907c8adb0acc61f456b9dee159e2d88ed48acb16bc779454d8b5a447a276c5b12101094675c85b90a9a0f0c276801b004a00747bf8d8d09a603f42e9800b204614a419a84fb0b5e094481f861300fd13b681186d50f3e16bc81f85b52082162c2768e3107be16c411a818b2085153682390450b6a410420883991f9d13ee195902281e7174c1b08b1301e61a02243c2b30b6a412a136c5b504d90a4e14988f8866b164424342d185a22c6a175c2eb06690c9e315832681bf13ec06f436b8aee0daa1e6c54d079914ee07c853a8ac3019430a40b185ba02c2266c1cf0999157e00886f287a321b46b240918122087a060c3d101820e9a2add14f11950ad63c7913b0e420ad21a5c34b15760eda2a9c2af0a9f145c2ce8761135a22aa2a3c54720ad152e23d91788a9339048a08d9c890711ec24180592149151e2d9905a8a8716cc6ae453d8aaa127a29cc41706590fde10383f681c319fc07086848a6f3e6c3bb8fa08a6b12cc25a8fa08a67062c25483df0c121c7a297c0590d3218642ee451d97c203840a0450d8c1217c2046c6990119141675e85af1d8d13f620685a289f33e8407c8f4e89db10441e3442b881a10aa0e4c0410ba6134c29484750762040c5fc83550391139e74985af1d350b5e37282d70a3d13862d78d9e89b7040c23a44d79f2616e47d0428188220a02268d06d15ca41fa1e9c0370ba6134c0b381970a520f4a0cbc4d3032d131e0d48538898b1e3489c881e830b061489c8bc2897f120423f8f5a897715fc1d08434888f01ec2da85b908a2111a045c08b0dee131c2678306896f12cc79244b19fce) (ReplayFast.packedGroup 6 0x16d422c84531bee040c0d383a908f6141c2de85b906560cbc2d7900114be0f8c737432f865e1fec727432fa1863044860432ba0460cac373838686570f8468041298b7204a2182c01500263cca17ec5b11bc10bde0c3804c81ef03dc22b80ce858700846b2426d8baa42f2094c5b50251095e15782c2825304a47c6812920fe04a4136825720a61754120802b109a1d34374804f08c2005c00a8e41140a454a12bc26d02520bdc82d8aa5002e095c7a042f7848221345018748859701e4531426d8b7a405c094c1291f7604a47df85bd18223dfa094c5bd04da44640949041058700ac0f1426d84da16f456390450566289427d42b9809e01f4211852d07b909b62de82b905862b1c7e788ff0ed21f141369037208e1aa456f42c5891a147215cc2b905872b1c82242b985662894159877b0c7e1a6411184a903ca0a5613f8ad084db013c01e807d0846174419783d908a2149c067845704d6130c24783a7076a140407b89f7062d095e02780fb22a618b20e5d0b90b62445a0e4cc471fd904c66398f98823732ac2d1404f8b72013c2de85b5013b121475c40858d520b2a02bc3a70a4e0762027c5b9009e16f40428057013a3f7c2da811b036a401a08dcfd51fae10647e8409d9eee3dc40da8f6e809f16e42de804f023603f40208d590262027480d86471545027602b85bd013a046c0988041009e03f46ac85b50392009c11f81cb0832088472187590b621fc42cc908a839704c402b90848393406420c901c8263046c02b85bd039204c482241c98b6a06d482384192081046e2de80850cae3e32078c02705f902762de808500ae16d409b85b9013a03c482b905b201e417421c835881e303c4098902881e306d481583ff204d02767bc8fa1036a3e1a042c5b90b7a021404e80250b6a03c407d811b211a406c7a081a9802e2f1a08dc0250352005c08d41a98e663cc2078c5bd010a027402785b501e2423480d8aa50c8e09cc30c40f1804a16d4078811b94560e9482540f1809e004400a87331b2609cc71b409da0521ccc82d40858b7a013c2da805708c20e2404e808501f616bc012811b002e005431580f1144201946fe40f1856603c403287851bf503c60da8f2a810b0e2402785b500ae16f404e80f1052a004400a826d04e602143998d7881e316f401285b501e2046e374874d06ce39dc1d2901881e306a40e48389009e16d402b85bd026a0274162825705f2004400a80f1023600dc6ac8e408237185417b82b9156d03c609a82c505f20acc0e5811b01e1072e027807b14161b7432c842107b907261c4804f0b6a015c2de8135013a0b1412b84a50986132c56786bf060a00dc1cf83a303920cac1598367058602120e4c1a90396080437085071452072415c82b30c290cae7f28fc509560ae411f86a9157d0c162da80570b7a0e2404e8135009e35642da82c5094a2b3c0e5826d002a0e2414ac2951f8a15e42554295804a104c374828b0e9a079c10381b11f9d09b670e87331c3d072e01281a901e20054615856d060a1d64642901881e30be44788a0a813b04dc09a82c504ae0be404e8343159e2b3455b86491589015e02785b50b7a111c29682570ba616e422581cb04da002407d83db07ba2f94495839b074211cc30684a3080a13fc14a827b01e20f04195823f059e015c2f2c5b11ae50f067ce8bc71ef1072e0e58025009e14b422385b50b7a112c136800901f60f6c1ee8be5080e0e84239860d080a0a5430183c1065617665e39118878304dc2ec41cb809e14b42e984470b6a16f41c48641058a112c0e5809d04da002407d83db07ba2f941d084730c1a101414a862b065616c42bc911684db14b4574826d07420f5204ec257026e190404e83c11f8e1794258444b809e14b422385b508a2002457485730a3a038431a81e7063607a2027c04f089514a62d885af21ed013e2dc8529009e43ca2f7c011002a3492294c04f20da06d429445e58c4e17222cfc5b7206d163e67190a08aef16f481b45298b7a013c81b44d799f24282243c027116d112e0278ee4883309141ffc43901550f4e0da90c686cf009446942fb801e36b2128cf11002e3f1a05ecf2d002e409a027c5b9009d02167e380111aed013e1288085009e0bec00b8e7f1e8216f478f8f1306ce3c042e985b50a0e02f479f43679cfe08fc1b385b50aed0bee0278ebd20b616f417d900f1fb20f4c2da85e487a70d9c20883778b6a415a140ce4f029b004c7a4412d9cae004c7a740b19e42004c716404f810a04b42de804f029a16d41288017016239f47458c111d1102c6128801701623c3c79881311e3902c61288017050202c42d78f1b02623caa140c1b51efd0536128804f0b7a02142da814c8393283c1bb8a0c829b005c7438419029a3db479882811e3905360a682c31e2105360da80b91e59013e2da8251025a013c2de814d07a6072474943d3806e134c07e85d3066a141c0ed83b3074e101c3e041c987a63e820a6c1350b7a0b1412b81370392135c0a641c9962619648e08686810b094404281c90c5a181c82941c9810a013c0cb85bd0b6a03ec30581c904ae15ac1628f8d202e08fc84182b913f606a47ef409da0b63f6482b900f057230b2042c04f010a03ec3bc809c810b013c0cb85bd058a04b430580850ad5053676d813710163ac2042c0fb039216d4128860b07fe))) (q (q (ReplayFast.packedGroup 6 0x504340850703ba0cc45a3853b048216cc87e8b731f75157601785b11ce614342d991168a9b24042a64483890614ce75690948907046c14f84830aba33f42998cc48abb331403591a30446082410386db0b5e3bcc2ae84d70b1a0cbc098455d8b5e0ecc2d9910e89070a7c2ad8483061214ce01785328ab700bc5b082410a9b16cc85c454b802a2faa2a4d12b1de9130e2618ee48a7f2c44317453385621a0c259819708f61fd44a8452383d604dc5b0451d81e606d42cd4519804200445e341858482145c895818502b10ece017840d0bd61e448a783b307250b8e017819705c5143600a8bc68a0301f417144ff8b623bf21cdc02f082a17ac2218791073513c607987330b4d134e1be810e89a3444c2d6911c899b30446a444cb804e00846a641e3805e078a261cef30b8a3bd225fccaf03c909fe13f82168957153488a437b805e00ac1bd44a9804e00846a044a3801a2cba24dc46f004215c2246c6c1167112160f481e70446081c36d4451805a11421a0c1bd0681120e67e90bc883300b420c44778062226a22cc04f1ba10e0e1e1806885b3013c2f941d583aa0b62087ca530706043a163c01707b5036e014873701b60b1a22bc07f0c85114e2c984de855700041558750880310046a04451897a1dac47f43db881e00a41a34201896a031a0e3c07b038e0f6c1ee842504010e8620780290741112e703818a852300a420a82450522207a223c4150e6d110e01483a488733b64777813f1d3d10de0118d34885b103c2e544278052008c6a74421882a029a208c03f01f2356208bc35b067a031a071c411048a14cc111881f01c61d4c1ef81170a1a37da20cc025003e34fa076c0ed0ab9104e4588204861f145c02c847b10f6119c1ef87ad061e062a205c47b00b212fc2418f44856f016424c849b037e14ac15b43fd805a0ff21ffc3af13d50ff625e80bf100e305a055c51901550d0615d824d06810fe601a8d58865703f419543e18a360f66465872b22f90f5e00e83a487a745f48dd85cc8783090401081fa814f007405343b386ea24921d1c3e308590e862138b34873f03f4197439b86fa0e4a1ccc10f0daa0dd44d141a58a3206921c0c4bd01090de6247860086e311e423b851d01c2155c349436b87be101c1eb4367882a0bfa152c4b308ca1eac3d6913b0f320a921b0c029082a161a1a8c6d50f2612cc3a8837910cd0d1e4ac83750fad0cbe03e91428123145c011800d0ae21b042eb87010eb20242195c4d508f10b1e8db80ba814f003405342c5932a00348ca42b780fa0adc1ee42c18a3245f215ac02f055e1b6425a82b4857310541b842aba30217b20e2c5190389094e2488362846346748988f5c837f01f415b830707b10276035907480d302740348fde8253135c3ae8e4a813b01a4094809c83671f943cd822322be1dba094c3890b72401c6088442823b00541fc40a981e23a4a04ec5bd1f9e01a6034906d00d2027459985b921e502762bb80698b6a02a40348129013a41fc2de806b0a2e011c2a4901711961edc3cf409d81520272052c00901d608d406a8437014a0ff408e4129a0a602a62da80a900d204a402785f322a616f40d985b9046206fc73842318a2e08c20dfcc111ce906ce28b82311c6104a603480a90b7a145c05790230b7204a465690c716222ce4129880b05622e8423484670e4e453c3b084e30302187c2a2861c8253145c5638b1104a60904608846908ce16748c98159196a138c155840b0a8a1332054c5b5009e16f481d85b91a2901a603480a9025216d42de85171a0a405c76284d1004e456a094c06920a502a6034809d809e41d2034c5b9025200dc0d980a90b7a01a42da809d004e0306682853e80d3013c2f9800b01820a2c2da8eb90a2e13ec0df9045208201a482341bf8a9601620d9c5bd015204a42dc8ed5036616d40df41978e6246440cb41bf961e1e7c16383d283673ac481486890a2e01a4163902b0f3613ec8bb882700b104a62dc80a90b7a04a42b28cd90b6a16bc88982b10b5e34142e1910e825304a476a419794620342094d023036a42f206fc19d09e102a62dc804f1dd600dc02780a90be6002c2de80df0182013c688829f220240ec7af8017090d037e0278cc48183035403f40a9809e42aa034c4110731015e1628058809f04a407e84d3009e00f402b806908462c6c1d380df08e901a60cb805780ae013c09484d3007a03f42dc85bd00d1015e09484d3009e00f421185d100ae2c6a034c0c10ba611d41a389e7074e06fc0d9836102d601a405482c08463156c59c4197818204a407e84d3009e00f42e9847506d6279a0a9cb39030e146c1c040c1857208c42c78231018213b482980c18462013c09480fd09a611e428385bd007a16e42da913f0182054c0d3832b032e0cbc6454343802217da197c18314be1cbc38083e30ed21d5c8bf912b1cf10cae27d8fed04a7060c39787010ed21d5c8bf912b218d065e2de823109f5054e027803d025203f426984750b7a0d441b0815305be094a060c04f025203f42698475007a16e400581970c660ed40604231809e04a407e84d308ea11e429182b9007a123c1968231074e11642298df709ae04a426980fd08f2148c23a848f065a013c01e8231074e11642298df70ade04a4269804f007a03f489f84790a4611d4247832d04620e9c1d9851f0c06) (ReplayFast.packedGroup 6 0x3c4767421b807a03ec059852d0dca080c10d824b89da03c41a2421b805e00f405980fb0ae6124429686e50406105c0f5821b04da15ac11f84030562414a10dcae9094a080c29685b3093a196c09b81cd06220fc437b8221080e198209dc581162604ea0dbc507065505be07d8497036d02ce10d81eb007a02cc2d9816f009e157210dc0b3043600f40f585b302de13b40599053043700f42d981eb02de04a6094826c82df03ec24b851f053e18ec312816f156502ce01e804f0166086c12584331d59092e10d803d045b013c753421b807a071e0279094816700f405981c70866338c1d981ca838f00f408d80fb03d6125c8d18209053e37e4312831b090a450426140b3807a03ec05981c70866072c03090a0838f156c08d40b38166413c0309056816702cc03090c702530ac40f140b3a14630448534061805e17ac3c8914f083900f6030803d20e901860598061007a04a42dc81eb0a9a13b2094c06b02521df403484e10a3216bc2da9086816700f483180610166071c01e81eb076641fc11684ec838f018401e80b30436071a116c5b30a99086e27682b720d9071e030803d01ed07062598eca81ef13b407b8ec481b7105406d4197853e07440e341298b5e15f476380f7853e1212059c03d0add0186829803d832e00f40f581290166018411682d922a616bc18591091dda468c158821a80c302cc094819701ee0e0c01e81eb00c207042a685b1221611c46e741c1870616bc2da81c0845b153468840b38252065c07b8383007a42cc6d58021045a06d476984dd126e02cc856422d807a065c1c18dab0042393400688b6838339b46e69105004214320bdc00d0fbd04ae2da90ae81ef04ac0cb803d025203dc16c915303d633142a6817a825700f40cb812901ee0b64095877d1cc601a48758dbf002a11c2095c1eb032e04a4095854d007a03dc0bdc5b101e23bba095c197007a04a466280f7a16616d422e4061802a0044693403d832e01841c181eb007a0b6407b91530b7204ac0bd818f0a9a081c0e082cf0cc507060c78207046a0b648a9802107620b3c27f417b8b720b648a98383038216bc0bd41c18b7204cc095c38303d60004008812b046a15341d882fc82570e0c16c9153025505ee6a381b51bbd04ae2d78001002207041908d4681ef065c01e8061070607ac094812b0a9a16c407b8dd502670084597412b80c2065c16c83830b5e03dc59780211b0216d40c28dda81ef34141a1403d832e01841c180f7007a04cc26e80790b7204ac3ae82c3016504ae09585530a6d04ce0cb8061070604040f58129026615346d68257004205ec07c84f9065222da0bdcfed030a16d40e541439b6230446da4133825201840cb80f7007a04ac28b8b11167204cc3af8727001203e40c1854f028614da099c1850a7e2c4459c875f0e4e0cf42da829f0b1504ae7f789371fe904a62dc8196816708d43ae80b3049503de0cb806103d616e407b854d033903de2da83830912148c28e4061832e04a42da812b00c20b642c6877d01ee09cc2dc827a81ef16d42c682d90efa16e407b801505b6009c7508c111d3903de6f381b51c3501860948197025607ac030807b045a164419a8b1b007a108c22d80cf01422302030c129032e04ac07b8335163617442dc84230a0e14ac0ec834f00c205ec252825f026611a414587b30e620a141f283b8866b07ac2da81370b72281c1cd419d81e215aa07bc5b5033a2c6c03e803d0ba2108c29580f6833b16e40ce4129832e01a4095812905b2121c8a985b9066a0044241448780d204a42f785b91ff604fc6b484711f65120e879848714563a5a094cf951b5228ac006812884f707ac13d82db002218a40da8d3487373e840da8e92866b37240da8d4085b71ba43a685eb1f860b6c74e419d83d604dc13d819d0562458a0cecfa10be21724863412b832e03e4020800b0256454c03d8069095206742dc90f3036a22dc0088d40833b3b440da85b9214d04be0fb81e48257065c07c8041001604bc0ce877d0b6a120c1cd85b9066a04ac145829f0baa0ac41f287670ed244bc89c87fd0a910e6e07c877d0b720e6c73a8487116e008468b4483832e010407c812f033a1df40058015090616e419a812b053e1754243856a8907005407c819d0b6a1df42dc8483090e22dc01084cc8907005426585d883eb44ac88c419d80d217bc2dc90f3116e304401085b51b8904be850819701f20104005877d03ea16e419a812b05160a7c13682b107ca1d9c89787fd0ad504ae0b380f9033a04bc095855915a907d60f580f90efa16d409b84890b720e6c374874d03ea0ac485e439b8be206d41924309998a0c22108c2eb042d065e0f58483032e15341cd4197832e435c0cb848303d60e6c8d18209053e1a6402c8223046618e423d84990422078435b81410d02141c0ee833108ce14ec3d687b322721cc42d9917505120abc7d3455d9d4e42521cdc1971d4e065c84a41af8ac227dc2608b15035d065e24181eb073615340cb802f04da157415885da8abb09b4688860706a1065e13690ab056200bc2598683032e1fd4326862321751536104829f0d32016431c8499118607821cdc4830a9a15b414f8d110aba1d74626839b0b66072a1cdc06b0b620ecc1cd90f1065e15aa2b6c02f03d6079c0f480d50466157434c80590c7212640f082110d6e)) (q (ReplayFast.packedGroup 6 0x3d642258f5a822b118c1bf83c908163d62085c03d0e7a3cec0b7807d01672a8c762408987be0f52031c0b320ea02cc01e862b0266372c73583af005e152c0d787890dd21db467886ef051207ec3ef81ed00c601440858089070d02ce0f08115005e00f43158f3b090202cc094854b0f6607a45df8da50a2a366a0f4c481075e152c0bd87b30f122efc1c383c520d902ce240803d0c5636741d7816f096e01f42428519016616cc765416f82de39020f0c03d0c561cf20d8c34707160e1a0cec3e300cd05be240854b071a00bc36a8789075e05ec1b58386822b0a2c01e862b022a06bc83a4115805e18ac0b786d506da1ecc37e8f3b090204547ef818706b6391a0b7c62b035d04ce01e8f5e825338f40bb8e4681231bf48b2408f82de06c40f4831c807b04cc01e81c7011d00f609990530122023c07d803d025245040f48919046215aa094c19d02660244047862d04ae3e64047803d03c204a2118c20704610676048808f01f6270c316819c826704cc01e808f049607a4276424b811e04cc31684ec826700f4047813303d2024407d9141049504ce047804f026618b47534133811e04cc3168c4d0c0e28aa099c08f0c5a02440178133011e00f40f08607116e175211dc1e515e21be403741e983d20a7c37281b101aa15420f0c32b155213541f589e68267024404780fb1386013c01e813303d2031468386a109e206c624b829f0c7904ce047862d012203ec4e1824a8123024482981eb011e17e42768091836209940f5808f036204cc07d804f09ba42540488dad005e03741458e4f001a2f3a0d8c1eb011e17e40d88257189906c60f5808f0bf204cc07d804f09ba024406e828b1d4e181c0d7c02f179d05ee00883af181104ce0999053011e07ac2fc819c8267023c0f585f9049503de14f858302dd031e0d781a281230a5c17581e6805700bc0158f88811f0244855809120ea024404780c700fa0d3412b8fb4818f0244063829f090a3baa063c0911a2102a600a80111a450246047803d018e468c14f8223012204cc06f80a920ba3e1c0158fd9168e087c120875906ee1ec4100904c8153468c14f813301be088c0548ab101ed02a68d1829f01be02a403e8209040e088c2d9823b03c2240401585b91f2504ce10482072346088c14f803d03d605ec2428ebd00fa0d347c381331b2e00842c486950dd2415c3a685b30362416a0bdc29f007a07ac0bd813381aa0a7c1048133234505ee10482072346088c0bd807d069a25f40f0c7e7048208ec2da85b303c203da11dcccf1f39078606882e30e9618847c940f784ae3e82048c0c7011e01ac0f08091138603da048c06b0121078603580c7053e468c047858d03c2037c4e184851d31078603580c701230a7c01e81eb0122035414f82092346074431281e104e1031e0639053018e08ec132c2571f3108ee04780f9065e06720bdc48901e2045e1928b2e818f13b4047858d189a045c0358d590082031426e80c6822f1634626806b065e181c5518344818f03c4079408f822e023c8d180c7046a0c22099c0dd0c4a0bb413840c7822e41d404781172346088c063823b02f639ac1f181331ff905ee8d18223043e1d4c8978209040e05ec0349093005e1bac06890af0b6642ca0bdce4d2346088c6d5802102f508ee01e9103022f031c04791a30446045c11d8515043e1f943ac87b106fe119a11dc117011e031c8d182230c3604040f190528437059c0d141e38a2a087c16487e50eb21d5c3d8817108ce2bb433b854109c6173c18182650d2d045e01e9085018e086c108803d201102460358209234609dc04840c7a1d2023c14f811703c641b403580c683c700f487a4117807a040482790a904ae26bc063cb3916221c9c08b8ffa811f023c68881e2811f078c063823b011e16c465180d5051613b412fc515050e45e43b6914f06fe019a11dc1e3011e08ec06a828b0b6241c4143876922724674774875d09ba3ec211dc52903c5031e0f1803d18c6078c063803d0b62423c80682118a7e2ce428b837f146d07a614d88ee83c74284047821b0236035414590ab0102414c0d9c515050e0b243b68769229e44e43e280670796088433b843b04761e92099c51b0fc9031e01e8c5e812307ac108408f812213b40474091811e031c0488d11026639cc1f181e30a2a06cc03341e3807a439c0348de30042070e6158b38826743547348069002a04cc6e34185804e12a40348ede818f023c6888091011e338c739803d0a960f8c3cf8067223d02462d8808f811e024482680691b2e16241e083768123023c06380f9000e002404890b1214a3e7c7f982af0e66153c21c409181f2001c0048185012239320c2c0a90122392c70885531c4102a612b80a8818f414c04781852132395403480c71b6506160488e491c96393471081850b6a394a048c091212601a46d580c78042128a048c091018e14542378757043e088c0f4828b0385031e01e909100d236a461e849a812300f484e80691b6e17fc099408f811e416485890a51caa00f4866851516e63e7c7f981e31622024406382a307ea36b2047d0531c9e42ac01790a1011e086e01e90be811f14541ce846f05921e6c1b6808f00cd06be38e91c4818b06bc33a8d5913ee031426040b3890a3b22025c02f009617aa01ec03d016614b437280fb0406013c10d8ea7209a) (q (ReplayFast.packedGroup 6 0x22f4762817b86ae03b2062c40f0f261e7c20d875a809700040259062812307bc592817a809700048368001012206c406283e3009641fa048c0bb00a207840178e4103761a6402c847b0b66230c14580911fbd06ee0d8803d025639041f1802f210a06ec7ef41b1836207a482b41b183c238e402880bb0b6600bc0d8869900b23f64461847b051602420f0c0010add00ae71d90651d7e14341cf802a817702ec08d806503c107c622c915283db413c035906a833306646d3819d801e2cba05dc0bb0b1d058e897913b005e0e4c1fb846c824b03f406cc039227d02ee0f0803d023603540c78235040e0b94150831503da01a40fa819d0ad6009c11f8aa303e2005c3a68125212a08fc013840f02c602ec1ef80d883f70b648a941f580f21fb20f6c0d5007a063c1b781eb11790296052914083d300f401785eb02561ba20f0c0010ae904160c3801307922014049850b044a0412062c3b31c85019603280c483b318ac6d4862b194106ee3228799167505d62d08174827324240ad40c58cea0314260818f046a454c09c8b4e836f00bc0138e82835f009c0108d32834f00bc4a1419d98fa3d220ccc02f08f9024604882788307013c72e417b831a07bc6854153802e2a8a0a6c00f1b4d03b603c80ec828704641cb40ed831a07dc076412d831a07dc685410b800200f4085812b860a37f400b8e3882170144000810b0256000483a802f00a22fac0008aa3025a050c75e850120b5050e035835113863b2a096c02f0dd217ac00085b320fd04ae826906100d62a8c4e18ebe8217000401e810b1c8e37f471f8e3b1c7a00bc0bb84811c71042e01e80010216000401e8beb0f3e41d4095904f03623cca095d06d033a4212085d04d20d23cd4830813320bd0396240887a800300f4072810b0b7204ac00088df025904ae02880e50256042c01e80690b7216d40278aa302862ce4393814d0efa108c2e88b1b01fe141c29581d903060d3c0d384c905a105360f584a08257039408585b50256394c60881ae825716d4027803d02862ce4393812b182216e40a6412b809e432409582c11e99053685990cf05823d3a0a1c389096209042ce85b90ffd042e02880e500d200f416c89c30b72042c00a80170cfa06d4704410b8b720b642da89c315463bd46088ef881cb042c017803d01ca05ea085d09501cb053407280150e79039672e814300a2042c0a98015145600f47fc8b3901ca1c9c8bf8f551f4a437c0db917c82a716cc00a803d1ff22ce438c8ea71d5a06ec7aa8059030e11ec0cc88c2821701440a1810b004e054c7538ead21ae43440e7c30f1ff103963b4913901c906ee75386991d59054e86b806b13863b82085c50d21b600540854143807a050c0a98e49005e05ea0a9c143029b3974017803d03762cba0a1c143029a054c017803d02f70a045974153807a42747a1801301e228ac7678f93073e3f9c0a99090829b005439e805121c20054515803d1eaa3e9407e8ff907c205ea0a1c1431c9e00f40a1814d0377005c702414d8e7a05320b7c06b1385053601e8e5b1cc238042408b651c45050e01e8143002a05320a1c1430e7a42520a1c16f028504a61f1812882df01ac028816f0e7a05ee5518ee1138643420b7c03d07c60844094854b0f3e019c8044129a1c204a47aa41438e7a435a028c16f00a2365c0b78051007a180c0bd8da70b6a16e40a1417b805e1ba40fd876d048245fc6d885b31b6905be0bd816e836341747ec851b03e506be2dc8e5682f7008401e8603165d05be0289052821f01f41ee4051821e367408780511b7216e42da8dd31822375a099c3e3025312041c78066822b14b4195410f80a200f4315810f20c616d4010864a821f043c01e862b0b6a008437487590b7222dc0fa410f80a2008401e862b021e2f1c86d410f807a18ac010810b8b6622dc86f40e5a256436a044c5ab0a79018e240817680a3014469480511b3a00f4315802f0a1a00bc374875900c635fc51581870fbe07ec5e7919d03e61bc41138225047a0a340e7856903760b345ce860e80c7356c45b854280a3022401e862b00c639041d7802f007a39942d78e05068e043c37487df03f62f3c204876d04c20a3c144822b03da1d94072805080c70ebc0448063007a18ac39e802f0a9613943cf8789094a41b41f188cb070e141c23d8472811302240f08d9c811300f431580890e7a3902044c03d0c56018c39e83af005e05ec27284071e763f7c044800905aa0f72044c4a505aa11e2031c10b1b9600f40858063011234a401e8d57090200bc315854b0b5e16c44338789022a04a41c3838b0faa3702094c3df07c6112c6e341159b860ef40d840899b3a34a42c68d57090200bc315854b06da191443387b30f121bf437d84a7095e2efc283808907560dd46bf81fb030e142408880930de2074c131408998120e1c20380888217042c0f09074821700f43158063021604a408a81e91c8104561d7802f1bfa3cdc2a585af07c613943cf8789022a0e1a094c3af005e18ac09484810b6216bc09987d102f61ecc3c48bbf070e0f7c1e28e67089639a2099c3af09023c9425382b50ce600bc2a5836d02f61ecc3c486fd177e0e1c3ba83df078a0f9c099837303f6061c30e86f08267335c2258cde825338141d7802f0a9616bc0bd85b109ca1ecc3cf8789022a119c1c383df078a) (ReplayFast.packedGroup 6 0x40dc7188c05119502ee1be8385055502ce03080a1016602ec03580510b6e033c016802901d73dfc068c32f1d71033e2d985b7208a01ac2db84b3019e1b543d985af08ca0fcc81f40cf8b6e005400b8e31032e3ca205dc5b7208d02ce2db90470b6e40dc05d85070b6e336402885b30b6e016434c81410a9a02cc2fa80890bb902ee050806100a216cc2db85af208a40fc259854d0166340c3ca40a18b6a020e2db902e80e316cc2db904480c316dc81d40518b6e00f600084fa806f008c0ce4025805200947bd403181f60d8c1298495039a09ac24e402b85ea3ada010c07d037e148415e4001805600dc0108031000201942b2403780420142015c0f10055008601880bb0002019401e8037009e16d40f8915300c20bbc7a490b90042003c5e34037805600dc0188001017600f40f585bf00e2020c01b8031000201ec032853319fa0b8c66240838062000401b807b212a42ac17190bc80c3108c075806122ae0cec2754071824a01c4214848a80e3049403d80650c0a051421482f30a5a149c290826b091e0c5c33680dd1d520a7400380ed019e0d5c050808280a3043482940378b7200ac01885b300020194299803700620004032890119a500de48090b88057000401880650add0006000802b017600c40f085b9007a014401b810b004e01c484180310b6a013c068824102423b34761812d81563a8a090c04f006217443be850700d60d6483d4071804e00c42da804f20b6415c828905d1d7a09043be80ab00e100de0488357006e16e42da804f0d3201640668ad1118614940ef849f076a0622085c1210056014401e812b009e16d40854121807a00ac2da812b178e415a015c001005600f479d40cd82820ccc5f040918e860242015c02b03d616fc0669063002e00c45518e411fbe3b1416a8144819b00f4095904d1c7200bc5e39057005e3f643f88759006246740f982751d7900ae0f08051006202ec320802b019a012c090802f004e41840b78ebe821700c45518bc701a341e40b78ec88097016434c852d0096124c0a081470cb60d7a015c10b01a200c42d9802b0243034400b85b30c95034632080cd807a04ac8268e0b0a8d030673785af1c9d01c67ee806b1fb1012e335848f0c6d00ae0178027005500c6018804b007a3d5a025c0cd00d2013c025812d046a07ac01e8081006202ec0388121018207ec0d783b10b72058a066c04b025a035414581eb007a020401880bb00e2048406680c11ed6097c7af40c1807a3d440608f46819b048401e8031025a012c0c7820702a606dc06685b302c603443a49139233a3a1a066c03d006204840968f55007a03341d98f6482c700f40188f6882a704b40928121007a00c4096804b0eba3c2a096c001024300f40188f3a819b118401e82571e0627c406c8e810af60312025c031007a3d8c01e80310095030605d861b03661dc40f1404b8b5e3d22018c121007a00c406680c10096063c03481eb03b202ec06a8299053a0a2c1c488bd06ae03b40c28bce82430304025818f040e00f40188069019a076402781ed22a60b3c76040cd809600c4034804f017600f40f580c101aa01c414580cd0242008415441219b96376412f8dac819b013c01e824720ea36748429053090200840bb40c1806201a4028404b8ade00c4034812100420672018c03121a200bc02580cd046a04b41d8803121e6012c09680cd046a02ec01e80d5053a054c2d982cb0181054e0258031019a04b401e802f01aa0a2c0ec8bce818324040604071816601c2096c03120d9033601884d6818300c485181531dcd01863a181f7164a04b2018c0bb009600c40f58061018201c429940c180c202ec0258031007a07ac29980b38d32016406a823502f6018c2f18555053a0a6424f812d0b221aec298814080e31a6406a818f046a02942ef829904fd018e34c8059046a184c2ef848f0bea076c0a04061805e0304018804b017602cc030807100c60294066801715461ba42f58ef4819b42e476a864f216d029634c818f046a184c2ef82130c2d018e03880bb007a018c0b18cd300c642e2038c02f014a043401780bb007a03342d98071002e22dc67e4071a16e42ac3bb90bc80c302cc060804b007a01c40d881a91546005c85c806101fa2b1c7cc41a9805e3b540d48ef4836300bc2d981b1036a22dc00b8ed483633be40a990bc816702cc06041998d32063c11a82950bbd05ee34c80d5031e08d42ef82990c22085a060c0c120c5058e34c8059046a178c23b853c8183030476282c720a5030605d804b036200f4066856e80c7103412081630ea61e5c10e89fd078d00c6060803100c603c477040c18062012c03c8063017600f40bd80eb018214ca0bdc0bb007a07ac0cc80d5031e0a7414c817a83333ab40cc417b82f622f2018c03100c600bc5978017021b03c476a40c199d20352018c03d009606ec038802f00c600c488190bf01824022066c0d5046a0a741654031806203ac03c802f010202ec5978257002e1f9c11c9157019a101c0f481b3021a21f20f4c74311b63e5c85681bd01aa0a7409641bb80c602ce059800f0e7902ce0178dad014b005c5974063a0c6414c0528017005e42140319074814b06c4829804b007a01c400b80b280e304940758031014a288c1a580708363414c02580bb002e00f40f58aa30e4603540c7829d0532))))) (q (q (q (ReplayFast.packedGroup 6 0x17e0168b2e809b04c40c29017026203ec0d08247140a0694098804f15e600dc0af802d088a1bbc1b686fd0daa1e4c32291390432030c02f820704d207940f3822305160874089804d0b7615141ca89591fc6325c25c84ad088202d417b81d4834b36740d0c131140a1d0411185bb0b6e083c1538007006e00b407d813500120684322836d22721c8410e8239040a0a8c0fc81a501c20ff484141a5806e29547f081fd2119068600b9052830b06140cbc04f20c5061607d804f030a3c8c02780fb006e2ce448c820f1aaa1e2c7a14185830a0626027902e830b2464107804f006e2ce43d78db882bb013c29941318262000481d4131806e42ac098802d0b7641d488084bd030a0ea41d78dcb054e28ec145815d00e9061683a8451006d04c686b90ab05b241d207ec3a902ba28ea01bc001026203f40c28037207506160008037029103e6000901e813b0d941ae8237161100de01b813101fa02748294037806e01ec04f80f9026203f409c82ee81f300dc16c806b026203f486b4037927604c407c8919041e36b401b8f48826304c47c6818500023de40c4891902de083c4818c5b065106260c48f8d165e2464011820f1ad9061603581891f1a05ec7da80fb030906267d280010b7a3dfa0c2c919041e240c09c8d6c82ef0bd459c40cb82ee032a0bdc0011efd030e00f80c3102905e622680d282ef02bc0148419003a359a0bac08f023503ae014801d1b4d022623080510112034600a8e308113118427d80eb1fa2022403582ad1ede3f4422180d08113387481b83e3081a0224111915081d713ec02c847b1c6203ac1df903681d74104035805908f6158c22180ea82e716c4440416f989a3e620b5c20b03c9004e00980151e41022602c818b234602220b1c5e30bbe1154571415395f21d5a0a8c1a70e8e40420a1cf8d2106367479d906d001e10c20a0c0170273008c597412d8002404208bc28720990296289820f006a0a9c3a085b704de0c4c2dd82830409015e2de80570ace050a02bcee10b760e242db80a5025a159c02b811700ca316c0a8832702722cbc761413987122cbc0e08140822f0e242db80a5025a045c01184271a92350c6a681a51a6d045e09681170271054601184271a92350c2008d4c82730e242db80a5025a3b3469d8ec31bd23b2c011800d038a3a8a096c56700ae16dc01a820f054e1d04410818f041216ec145822301b601b40678205047204e41648ecd1d923b0c0968eca816747440f780b303c9029677085bb1daa3bac77c8151096616c402b806d1a8a06ac19b406d8d3202940488035041e0a9c2898357011a01b4209415188f611fc02c8056819b0334048414789020a920a2c5ad0287038402b4141888a44ec0a18b2f1d7d0386027801b011e038407e81391d8a0c9c0658b2e827303840008eb9000e1f2c07e801b011e0a9c3a0820f0516088c06d818f05921412070c01b011e000475c80e102720a9c3a0820f006a0a6400580db0132140a09cc04f1dc2006c04780e1009e0eec76a8173003618c474c8e871a8a057c17c892081c33b14755804f1dc2000475c804f0036023c01f8e8701c2011c1dd8ed50c6216dc77a81390abe3b9209cc01b011e35640cf8df1030e0be44d040e180023ae46a2807b854e24543a0407585660d2202bc3451db1006e09c8057003616dc03a852d0b7601ec07e857315d213cc0708145041e08340ff813b028205e209dc0fd009e04ec2248c36828b155c0f281e715e218d42ca81a1019e0fbc102407b80ea14b42db80570036013c065820f0e820a9c08c807b06462f941ee8a9b164e10d208cc513167e036c17380fb0ae501d602b801b028e083c3a080750232144c06d807f2355046602b8075028e083c0c78145005a139a03ac1470e82088c153820f0b6e015c00d804f01fa190c03a8151031e026403780731c5205ac1d483b703ee164c15d82050472267c0eb84a5043a013c3a9913b028a04641c8415181fa115a0a3c5b700ae006c02780cb01fa16ec2b5814700b21a642198371079a136c0bf8b1d0d01051e0278057067e008c6a24145809e0cfa065c419086e3a5202bc057009e3b8202bc147028a032c09c80570e820a9c111828b1dea10340a882c91d7905467438017068d015e0658057009e04640a38ed50c620e4c74382550f25051e76a85af1de610cc2b5414580ae3b92065c5b70271015e09c85b7009e3b8476a813900ae032c2dd852d02820dc42b241418dca15aa065c0fd1d31015e09c85bb009e14b477c8057001203ec5f283dd080e10d425d85850b2211cc33f86530d32032c2b74057826a013c29685a50ae62ba427980e109be155c2c98339080a015c2b5413980023ae2090c3af2141001600480051c4e0542086c25907de0d5419d813882170b745b140f18f960afc09740ed81fa0de206dc503167e05d436b40cf85be0aec0f740b385e207bc3dc40a18e8208bc107818f07d216a410784bf02ce0aec0de8c3680db0b840364071848a036a028c00100a1018605d835080a316dc8118061014202cc03880bb00d601442d985b701da17b406787ad0f660ebc1ba87990fee36340338eb9138640da076c06b08f61204794829f041218940e8863b042a19ba067c5b700c202840598071017619cc03585ed12e21eb43d487b31efe1e643c187f7070e3ae41ef82f301b2) (ReplayFast.packedGroup 6 0x15602a804f00ca14ca02ac02700aa013c724804f000601540a48ecf00d63f9c001802f009e02e42db909680df083c01a8191009e0a9c3a085bb013201cc037873b033a061409383b708a602d2035c04f2122015602a80270305015602a8003009e083c0c78eac80ab000c0a48055005e027c0358075009e000c02b81451dc501d60178003009e027c86d8a691ff101ae027841921a60e9476f40558b6e000a013c027045a015202ec249049a0632013c15d00aa009c21980030b7616dc0d98699010214b40b1822f0446016c00a802f009e1f2c0ab81ef0c7202340ef805d15d610643ef405d83a222c202dc5b7041e00d43a087430412036c0ce8503035228ec11d81070a5d0156001802f009e16ec84d805500f6369a02ac01f001a234a018c04f21c1009e02790e1000616ec2db802f009e00c401390da8063013c86f4027810a1aa4252806b0cf1000e000805d005e0624001802700ea38c402d80b11f9e0e0401688451d7201f402a90290092141c2938521038a06fc2d0803080ab01f40168015179e13ec145804900aa00862938020816300b40e1902680b70f0c0eb90471d7203fc02d84a5002a0d848204075804e01740178189000602c4339802d1c6202f403a80130eb102f601680150fbe08a481f40b18786075c8238eb901fe129402d80b11c6a211470e40b1802a16bc1b0904880b73f1c4229026804f000c02e8189078600bc02780b10b6602f40eb9047034e14b407f84f309be009c35c842500b502f60168673017a0a243b68e3100271ba40858012817b0acc82240b199b2017401785b3204a38b40b0842e80eb40944ca8e2c80bb000c0d2810b005e06240169023029a2cba001c155000213ec03a802f005a000c597802d206e02f48138d8900ba02c409a8eb901723f1a05ec02d206e005400b80bd00ba18ac6fd81351d7202e412840bd802a363c05e8e3505ae04d40704075805e00b4004803d0006000403a8047002206e402e902680eb00b40d89040808b00b425e8074805f07547d68f99005e011404f804f02de032c597404582de00bc02780451f32050400081ab1d7235847068071036e3e020b7c0a302f500be0ea802f02de06de00085b71efd05be7d780011f0206641078035054e1d040db81cb05320a7c06d402f809e3e940008f7f005e07740ed861b02dd07760ea8fac83b7083c0db892b04123e7c00a8e1883af40dc0d49046805f00bc0008e990052239c11187411efd00be0ea819903ae0a2c0ed87df005e0a9c81b41db844600043f1903683af0b245e78223005e1d0481b41d582f601ec0ea81410272075c7cc83c31ae2000c2f241d79f3205042af8d6c829300ec0a441d582f63e640e6c07b013d05060278fa4824b0a7c32f4025800604742db80090282049407080250002013c0dd902e804b0094000814d802e3ca20a0c1410b6e002408e80250002179c66c843f1e5238c41f083d9208e033628380cc828316dc004811d004a00042f38603031210fc7948e311b1a008c1d783d9039a139208ec0010b6e408a082c2fb1e91020e315814d1e85000e000859f0002000c2db8fce804b125c14f82090b6618ec1768156800716dc000902301060094001800119b1000e00085b31efe000481180af0002411425e80031c6204d462d8d8d202e0504794400398ca31a4016801507c6047445d8003068e19a428385110f3e1bfc20483ad075e1b940828f28810700040278082804b16dc0128155809e02fe000902e804b000401280e10b3e16dc16b840f000202fc0dd8f7f098e16cc7988017205102fe2f38f6f04a202fc21e40258002167c2db8001009e009475c82d7201e3c7c00b86d501890096012837b1d7104b6027812c82631354554813117f205520e8c2e103b905a61ae816902bd0736252806b8a0e01aa0e2ce2d23363c82085c08f09f5001e003810a821b001c08640a1800e0282062c0070189036600380d8818f001c06341c1800e086a0ddc007074106de00383f8836b001c19741b3800e0dc20d8c007085506be00383008093001c024419f800e067a0d5c0071ab106a60038202834f001c2b941a5800e16920d1c00723a9068600382ea8207001c081419d800e3aca0ccc007138506460038642830b001c714415f800e068a0adc0072389055e0038ea88293001c89f40a3800e028a09ac007228104c60038b1e81ff001c57440fb800e13d2061c00703ad02de0038156816b001c23a406b800e11e2031c00702b5002e003800a80ab001c247863b09ee11d2026c0070ef900de0318198804f0a4c0284025804e0092004c001206d001e00485bd009a001c0359094800f001c004c0010185001e05b80070b76013423080fb05de00dc05a82b3009a12d4016806b00120154234850721760c642038fed13560f7485040fb809a01ac85e4007816e02d4153820f0b760a2c003826c816f03ec05b804c81f70134230806b006e04d407f8209041e0bbc02a8201217e013401b80b5162e11ec4d584b5005a002402c84d7161e17f2061c149009902d60c8804d800204c401b8185005a013405a80c3165e03ec00b811380f636b207dc037005a0672003c037005a001c25e824f131201d2061c131030a02d40268037005a03ec5978919041e027c7a440b5826202d407d8f28816b01340988185016a005c81140b5806e)) (q (ReplayFast.packedGroup 6 0xc004815c80070054016803100360084009803d20a6000c01f84430016083c3a08223005f0a444098596801700fc005804507da00ba022c009011900f6004811a806300240ba80210b7600c40108013001215bc08980150012004c0168ed5082a0914010856f000600fc02780470072030407881ab06ae0aec17c825d021a2b0a01cc245084100c6016801500121344255836701e500b601081490026002401690551ca201ec2468dae805b00242b780210292004c004807b018236b401182c48043004c04a4015a172004e2d7800100260024887907d1cde40fc0018149007e3bcc0d5802921da134c1d240138b5e004c00a8021001241f2010c00900f604e465d40198002002466c4013800240fc004c01300120552009c0130012065a009c0190012000c2dd8013009e00c403d802d0042052401b8e5d1ff23d541f090d0805b00240e3401380f60024027801300ae01940108e491b4e03ac25140218012013c02b81cd165e00746dc40138006002403e81c7004208b4004c019005a000c00485bb002600e402b8037029201ec30181391b5900e6016800900f6004c00c803902ee00f406a828b050e1db48a790bf008a0764047858e808b10b47f6403d8b7601ec00c8085007900e6004802d00f6002403280130b76006401c803d807a16dc0e5403d848a10546d680a71cb20bfc72b403980ca00a40168019010a2cba009c009005a000c2dd8019039a004c01b817700ad00de05982bb0b6e00fc05881bd00c5004e0168009039a004c01b80230006001c0bb8057029234a46ab80a31b820f846bf4037839a2cba009c003000e004c2db80030032446c6ec855f0b6243d488f807d004303b401040138006001c00c80570fee1e4c2db911b088e3762003c03f041e1d040c880070446033c02b820505ea1f72004c02d001201dc00080651d72004c0bb802580020342009c001005200647168013167100260168001001200dc01c802509f500e60008081026e3ae411086ed018900de004800109f600940408eb909a606ea016c02d0bf600ce0009016805b0004016901680430084024402d8066008c014802d00ae36741078191000e3e32019c0190066019401b80391b2e38e402783bb0aea2bcc0478f3305f2067c7ec8187134100e60328019041e15d4047812b00d500de0198065006e1d042ba8e410446028c00a88e701c100de01980650146015c72080711b3900ce8369053006608d40a4874100ae027c02a40339c82103400a83a307c60ea41d787d50e06367401a820f00a61d0200cc019000200e40198037046a1d0427d4039803200042ba90170b6e016a019c001009e000c019800b007206a401e84fb205e0094040403d841e001a01cc039009e006c03f811501fe022c01e84a5080e3a9c3038a1a803300e40278019008a0694025c5b109da33740528ea6808b006400080450b6e13ea022c0390032013c2c78cdd0396157c75340198072000421986990c5600642dd85b3009600dc022832b02c608cc02f868120420c341aa833102610116001804480bf1a6435b865103de0a6431c4019803200f629680ff0cca02d200cc433007a006401281970032050c83f4045809e40dc80c8151036204b201ec059091e1a640d78433009e0cb42c98613016a00940d9846b02c616fc01f80cf016e1dcc09e4039823a00f42dd805f007210cc02c8699006e06cc301846b0a5a058c036803f008a05fc074406d809e00647c3904d20ae413c01681b0807300f42dd80390032414a01cc11d009e01b484a803920a501b601e803f00160474027805f077616ec00d806d00ca08d40c780d504ba05ac58481ff15a203d434e869f0542066c29c83fb08be02b43048123032a04ec2528507212a13a42f490a280db013c02f801b01d600f401f800b023a01fc07f808b094a133c20383cf086a113c2f08223043e1d4c89d83972129017e01e811d041e00d457d82a70e82063c005805b00be01fc289811906d20a8202fc11d007a016c01a800b041e063c003805f0ae9016e01a800b041e063c2dd806d000e016a01ec11d0002013c80f90270b7e00f4025903701c63ae4037900e816b01642478699086614b41838243036500e6040800301b200e40058007041e36b42468e4e81630be435f8340800f00e40f28af103ce033c102805d0192001a052c48d1ce502560009022810301bc02785be80ef06d4001406f800201bc00185bb0656141c1cf9037081a1f02037c5bb0002410202ac0290731014e03982230129011608180b48007000c2dd8018805f027c082402780ca429a00cc003004e017c03780550006009c02f8149005e027c00c806501aa015c14590bd097a0acc022824f050a014c3b380771b510066001809f004e017c040802f014a12f415980b1051600643a988fc803300b489d87a3072a052c02982d3021213bc00c872502c902c60178003004e027c022824f00a636b2052c003013e36d40078003013e13443e58f4f02ae049204ec09d054e1d04052831306ae34b40d6408d81ee180a02fc0030b76017a042c08f0c05017e001802700be00bc042808d0162027c72740b180be003400a802f0006009c6d6808d854e0a2c02280fd049d0216001805f00f617c203ac0151ce900ee01d800a80bf009c02ac05f005d009e027802700aa3972035c8d70fbd) (ReplayFast.packedGroup 5 0x16f400780390b76009c72b402180060142006c1490b7a003c011801b01460484725800d09ca12cc2dd90a6803f000c00080170b7a006c6d682a70e8201442dd828b04460b24007801920ae416c02b801d898a0ae200dc003213e000c051805700ca393400e801b1b550076001807b20a1006e0019051003a128a00bc003215600042de85bb20a63fb400ac00f0a2e2ce4588914f08d213f425985b7218d004606a80c68003025400085af003640fc00090370022000c00084fb207600547948481002e0f7c1f18e31046a035480b818b051605f4823401598b6082414f81a101b900460018015000240dc27d809100d20d4c007903b055a3dfc1ed8eb9026a38c41f1801700223ca200bc003207603947e74015800213ec2d78017004a005462d8f28803700042d7801b207e000c00084fb00ca007c010800f20763ca48d1829f055a3dfc0b480df01b900862dc80030b6a000481d9041208a013475c808701563f3a00fc00300ca000481d8e3109021bd47e7401b800600042d79047002a019400d800f011240ea00dc003000213ec82385af002a0194012801b02020164028904120763f3c7189017027e061c7bf8041003e3ae40cc8b1b084617448ee83cd074d007e0008fcf048a0f5c0ac80cd1b19006e000801b001e16e42a68f288037000c00080650112405479382b700562ce200ac001207d004614f81c0801f003c72e8011003e424400d801f002a03e200fc01b0002007c27d8021208e000400f8011206e006c27d83e3026614545708f228043000400890370a660c3c7e4401f8036004400a90d08037000c86b40158a6600540e7855c802b1574001801507c6427428a801b083e014484b401b88f60f8c84e90630036054c10f401ba13a088c8d18f430b6e16ec7f3909707a6426a00ad0630a66170400a8c99193a427428a80670fca1e6c3cf8225044e457c8bb81710dda0a2408b84670cee047c11040158252468c1118bf321c1003e0078f550a66316c2ae400f8036003c00a401b8a6602fc0c7820f1b71005683180bf165e00740a48ee08023418c00d8001003e00440418b2f1b7200747704011802200840658b39165e027c2998da700ca005472440119b163ae400e8b390dd2004480f402188223b842db8021015236e41eb90da8043369c7249097001a0f5a00fc07d007640ba00dc001205e1d04153822305160b2483140198036006401985b720fe3f7c83690830f7a418a00dc00320e9006605181990002361a00ac00d0dd2007c1e840138b06056a004c09b02b5000e00080030012004c00c90248027000c2d78094800716dc001400b81a6035c03c827c8007))) (q (q (ReplayFast.packedGroup 4 0x11c03d8018800b000c00480b3000a011c01a820f0b7a0a9c3a080510b76063c104800f0516088c050800b00ae093400c820505460a143b68c4d0c0e1a32005c00f005e072a002c0090022001400580572346088c04f85bd001e087c17a87588017316c14f80b306a616ec0af877304b600da002c003001202cc00882bb007e16ec0098149049a06f42de820504ce018c00284d90b2615fc00540138012004c03285bd0095004e00480570b6e027c00185b119ba34440e58ce30e124012008c00923a202cc1a98011053e0a2c00d809f02e62f3c27640098012004c00a809f0236468c11185bd001e32ec01187de8027046c00d8209041e027c0048149082216bc26b83db1de50026009811b0412468c1078223013e00240d1814901961f7a009c11b04120a7c3e5820f0025005601f820f02ce08ea004d1a3053e1f2c004400d800200342b785bb003a005c2de8015039100760018308803716f40074017802e000c02890b8802f135c2dd90b7217a006c00b8e4f0eb208a449d800321561b0400e8dad03323b5200dc003217a42ac0d58149008600fc76a800f0a6a00742e385e8802f42dc4ca8e4e801b000400b801f0b7a003c00d8021001a12cc012400d804242e40008017003e003402b85bd05d2003a012c0250b76431a012c00d00ae) (ReplayFast.packedGroup 3 0x64c0c08d7e802301f41ee8d7f0017141c8be40098046002488c8f690abe0ffc39f90f3080e141c087400980460182003c007001204d4005836506ba08dc3a0400b801204d40518069000a001c1078035013a2bec3a0823b00ba08dc37c816d040a03bc1db814f02f10026003811b0322083c01a80050f96079c2de87410b760024097809900e6140c00182bb040a03ec1db833b0b2613640614009800e1594107803503ce0a743a0800713c6081415185bd001e16ec1458005005200243ec856e8013000c18f80bb00e9001e01a820f000a16f40c782a70e82003c14582230012144c06d8007059204aa004c5bd0b76)) (q (ReplayFast.packedGroup 2 0x246e590fd1cd63d7c01183af07460db487483ff0e0201f420383dd00163ff2004c00d0002001400381490b7616dc00780af0c5600246eb8d291aae374c2598481028e11941568dc10f561eb43d4913b0df61cbc38a8011080e2a7c1d583ad06ea064c6bf80130222025c04985090a1e074c11280e68027) (q (ReplayFast.packedGroup 1 0x334a005c005000e16f4010800f00ae18ac221800300ae003c3fb87931ba643f419b85bb2231002600085bd0006000400685b702920014003862b001e) (ReplayFast.packedGroup 0 0x120034000800300a2002c2b285bd001e0014003862b0886)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30024 : (runProg 6 (evenMask 217) (s30024,get4 s30024 0) p30024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h5 h9 h21 h29 h50 h52 h66 h77 h82 h85 h89 h98 h115 h116
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s30024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R (R (R Z7474 u52 52) u77 77) u116 116),(R u1 Z3 1)⟩,⟨(R u115 Z972 115),Z5228,(R u115 Z972 115),(R u115 Z972 115)⟩,⟨(R Z1972 u98 98),Z6182,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u115 Z2831 115),Z6908,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z247,(R Z4854 u29 29),(R (R (R Z7720 u52 52) u89 89) u116 116),Z247⟩,⟨(R u96 Z1247 96),Z5395,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2145,(R Z6498 u89 89),Z2145,Z2145⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7043 u98 98),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z459,Z4977,(R (R Z7821 u52 52) u116 116),Z459⟩,⟨(R u32 Z1531 32),Z5666,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),(R (R Z6668 u52 52) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3375,(R Z7177 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u29 29),Z5093,(R (R (R Z643 u5 5) u9 9) u29 29),(R (R (R Z643 u5 5) u9 9) u29 29)⟩,⟨Z1730,Z5862,Z1730,Z1730⟩,⟨(R u112 Z2433 112),(R Z6788 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3620,Z7328,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R Z7589 u98 98),(R u1 Z91 1)⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R Z5261 u29 29),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨Z2014,(R Z6254 u98 98),Z2014,Z2014⟩,⟨Z2959,(R (R Z6936 u77 77) u98 98),Z2959,Z2959⟩⟩,⟨⟨Z289,Z4911,(R (R (R Z7742 u52 52) u98 98) u116 116),Z289⟩,⟨(R Z1356 u89 89),(R Z5455 u29 29),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2185,(R Z6539 u98 98),Z2185,Z2185⟩,⟨Z3206,Z7066,Z3206,Z3206⟩⟩,⟨⟨Z495,(R Z5002 u29 29),(R (R Z7842 u52 52) u116 116),Z495⟩,⟨(R u32 Z1577 32),(R Z5718 u29 29),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2326,(R Z6721 u98 98),Z2326,Z2326⟩,⟨Z3427,(R Z7217 u98 98),Z3427,Z3427⟩⟩,⟨⟨(R Z720 u77 77),(R Z5138 u29 29),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u115 Z1808 115),Z6012,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u112 Z2481 112),(R Z6836 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3672,(R Z7360 u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4754,(R (R Z7619 u52 52) u116 116),(R u65 Z129 65)⟩,⟨(R u21 Z1161 21),Z5285,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2039 48),(R (R (R Z6326 u52 52) u77 77) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,(R (R (R Z6986 u52 52) u89 89) u116 116),Z2999,Z2999⟩⟩,⟨⟨Z330,Z4933,(R Z7759 u98 98),Z330⟩,⟨(R Z1408 u89 89),(R Z5533 u29 29),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2212,(R (R Z6580 u52 52) u116 116),Z2212,Z2212⟩,⟨Z3260,(R Z7120 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z530,Z5032,Z530,Z530⟩,⟨Z1624,(R Z5748 u29 29),Z1624,Z1624⟩,⟨(R u48 Z2359 48),Z6740,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3460,(R Z7246 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z769,Z5158,Z769,Z769⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z6078 u52 52) u116 116),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2734,(R (R Z6857 u52 52) u116 116),Z2734,Z2734⟩,⟨Z3719,(R (R Z7387 u52 52) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z164,Z4791,(R Z7698 u89 89),Z164⟩,⟨(R u32 Z1203 32),Z5361,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨(R Z3048 u121 121),Z7008,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z366,Z4950,(R (R Z7786 u52 52) u116 116),Z366⟩,⟨(R u96 Z1445 96),Z5562,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,Z6622,Z2242,Z2242⟩,⟨Z3322,(R (R Z7139 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z588,(R Z5062 u29 29),Z588,Z588⟩,⟨(R u96 Z1650 96),Z5807,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,Z6766,Z2401,Z2401⟩,⟨Z3530,Z7276,Z3530,Z3530⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5193,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1930,Z6136,Z1930,Z1930⟩,⟨(R (R Z2783 u114 114) u117 117),Z6881,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3825,(R (R Z7440 u77 77) u89 89),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3869,(R (R (R Z7478 u52 52) u77 77) u116 116),(R u65 Z28 65)⟩,⟨(R (R Z1015 u18 18) u52 52),Z5240,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1978,(R Z6196 u98 98),Z1978,Z1978⟩,⟨Z2840,Z6915,Z2840,Z2840⟩⟩,⟨⟨Z263,Z4862,(R Z7725 u89 89),Z263⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),Z5402,(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2159,(R (R (R Z6510 u52 52) u89 89) u116 116),Z2159,Z2159⟩,⟨Z3158,Z7049,Z3158,Z3158⟩⟩,⟨⟨Z473,Z4983,Z7825,Z473⟩,⟨(R u32 Z1535 32),Z5681,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2302,Z6680,Z2302,Z2302⟩,⟨Z3388,Z7181,Z3388,Z3388⟩⟩,⟨⟨Z677,(R Z5104 u29 29),Z677,Z677⟩,⟨Z1765,Z5958,Z1765,Z1765⟩,⟨(R u112 Z2437 112),(R Z6808 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3641,(R Z7344 u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R Z7595 u98 98),(R u1 Z101 1)⟩,⟨(R u21 Z1105 21),(R Z5265 u29 29),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2019,(R (R Z6272 u52 52) u116 116),Z2019,Z2019⟩,⟨(R u50 Z2964 50),(R Z6943 u77 77),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R Z296 u66 66),Z4921,(R Z7747 u98 98),(R Z296 u66 66)⟩,⟨Z1370,Z5473,Z1370,Z1370⟩,⟨Z2192,(R Z6550 u98 98),Z2192,Z2192⟩,⟨Z3222,(R Z7074 u77 77),Z3222,Z3222⟩⟩,⟨⟨Z504,(R Z5006 u29 29),Z504,Z504⟩,⟨(R u32 Z1581 32),(R Z5727 u29 29),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2333,(R (R Z6725 u52 52) u116 116),Z2333,Z2333⟩,⟨Z3437,(R (R Z7221 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z735,(R Z5142 u29 29),Z735,Z735⟩,⟨Z1818,Z6038,Z1818,Z1818⟩,⟨(R u112 Z2485 112),(R Z6840 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3697,Z7367,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z146,Z4760,Z7623,Z146⟩,⟨Z1180,Z5301,Z1180,Z1180⟩,⟨(R u48 Z2050 48),(R Z6336 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3018,(R Z6992 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z340,Z4938,(R Z7765 u98 98),Z340⟩,⟨(R Z1412 u89 89),(R Z5538 u29 29),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2224,Z6588,Z2224,Z2224⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7124 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z534 u9 9),Z5036,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1635 32),Z5761,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2363 48),Z6744,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3501,(R (R (R Z7251 u52 52) u98 98) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z774 u77 77),Z5168,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6090,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2748,Z6861,Z2748,Z2748⟩,⟨Z3756,(R Z7414 u77 77),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z185,Z4803,(R Z7704 u89 89),Z185⟩,⟨(R u32 Z1218 32),(R Z5368 u29 29),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6427 u52 52) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3078 u52 52),Z7013,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z379,Z4957,(R (R Z7797 u52 52) u116 116),Z379⟩,⟨(R u96 Z1452 96),Z5574,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R (R Z6632 u52 52) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3326,Z7149,Z3326,Z3326⟩⟩,⟨⟨Z594,Z5067,Z594,Z594⟩,⟨(R u96 Z1654 96),Z5817,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z6771,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3557,(R (R Z7281 u52 52) u116 116),Z3557,Z3557⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5198,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1943,(R (R Z6146 u52 52) u116 116),Z1943,Z1943⟩,⟨Z2795,(R Z6890 u89 89),Z2795,Z2795⟩,⟨Z3830,(R (R Z7445 u77 77) u98 98),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3873,(R Z7579 u89 89),(R u1 Z39 1)⟩,⟨Z1021,Z5250,Z1021,Z1021⟩,⟨Z1993,(R (R Z6212 u52 52) u116 116),Z1993,Z1993⟩,⟨Z2870,(R Z6922 u98 98),Z2870,Z2870⟩⟩,⟨⟨Z267,Z4885,(R Z7733 u98 98),Z267⟩,⟨Z1317,Z5406,Z1317,Z1317⟩,⟨Z2166,(R Z6522 u89 89),Z2166,Z2166⟩,⟨Z3179,(R Z7057 u89 89),Z3179,Z3179⟩⟩,⟨⟨(R Z481 u9 9),Z4993,(R (R Z7834 u52 52) u116 116),(R Z481 u9 9)⟩,⟨(R u96 Z1549 96),Z5697,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2310,Z6700,Z2310,Z2310⟩,⟨Z3397,(R Z7189 u77 77),Z3397,Z3397⟩⟩,⟨⟨Z681,(R Z5116 u29 29),Z681,Z681⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5986 u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6815,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3649,(R Z7351 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4739,Z7600,(R u65 Z115 65)⟩,⟨(R u82 Z1138 82),Z5269,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2026,(R Z6298 u77 77),Z2026,Z2026⟩,⟨Z2985,(R (R Z6965 u52 52) u116 116),Z2985,Z2985⟩⟩,⟨⟨Z308,Z4925,(R Z7751 u98 98),Z308⟩,⟨Z1375,Z5505,Z1375,Z1375⟩,⟨Z2202,(R Z6558 u98 98),Z2202,Z2202⟩,⟨Z3236,(R Z7097 u98 98),Z3236,Z3236⟩⟩,⟨⟨(R Z510 u66 66),Z5014,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1601 96),(R Z5738 u29 29),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2343 u77 77),Z6730,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3446,Z7225,Z3446,Z3446⟩⟩,⟨⟨Z739,(R Z5146 u29 29),Z739,Z739⟩,⟨(R Z1843 u52 52),Z6052,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6844 u98 98),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3704,Z7374,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z155,Z4770,(R (R Z7690 u89 89) u98 98),Z155⟩,⟨Z1193,Z5338,Z1193,Z1193⟩,⟨(R u112 Z2065 112),(R Z6344 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u115 Z3030 115),(R Z6996 u98 98),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z349,Z4942,(R (R Z7770 u52 52) u116 116),Z349⟩,⟨(R u32 Z1420 32),Z5543,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,(R (R Z6606 u52 52) u116 116),Z2229,Z2229⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7129 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z559,Z5044,Z559,Z559⟩,⟨(R u32 Z1642 32),Z5770,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z6748,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3512,(R Z7256 u98 98),Z3512,Z3512⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5174,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1906,Z6102,Z1906,Z1906⟩,⟨(R u50 Z2753 50),(R (R Z6869 u52 52) u116 116),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3761,(R Z7419 u77 77),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4818,(R Z7709 u89 89),(R Z189 u66 66)⟩,⟨(R u96 Z1232 96),Z5376,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2122,Z6434,Z2122,Z2122⟩,⟨(R Z3104 u116 116),(R (R Z7023 u52 52) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z401,(R Z4968 u29 29),(R (R Z7805 u52 52) u116 116),Z401⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5585,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2261 48),Z6652,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3331,Z7156,Z3331,Z3331⟩⟩,⟨⟨Z612,(R Z5077 u29 29),Z612,Z612⟩,⟨(R u96 Z1658 96),Z5824,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z6775,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3564,(R (R Z7296 u77 77) u89 89),Z3564,Z3564⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5205,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1953,Z6154,Z1953,Z1953⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6895 u52 52) u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3854,(R (R Z7449 u77 77) u98 98),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3877,(R Z7584 u89 89),(R Z61 u18 18)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),Z5257,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29)⟩,⟨Z2004,Z6226,Z2004,Z2004⟩,⟨(R Z2892 u116 116),Z6929,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z276,Z4904,(R Z7738 u98 98),Z276⟩,⟨(R u82 Z1348 82),(R Z5420 u29 29),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2178,(R Z6533 u98 98),Z2178,Z2178⟩,⟨Z3189,(R (R Z7062 u52 52) u116 116),Z3189,Z3189⟩⟩,⟨⟨Z488,Z4997,(R (R Z7838 u52 52) u116 116),Z488⟩,⟨(R u96 Z1559 96),(R Z5710 u29 29),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,Z6714,Z2314,Z2314⟩,⟨Z3418,(R (R (R Z7196 u52 52) u77 77) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z697,Z5131,Z697,Z697⟩,⟨Z1796,Z6002,Z1796,Z1796⟩,⟨(R u112 Z2477 112),(R Z6830 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3665,(R (R (R Z7356 u52 52) u98 98) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4745,Z7611,(R u65 Z125 65)⟩,⟨Z1148,Z5273,Z1148,Z1148⟩,⟨Z2030,(R Z6314 u77 77),Z2030,Z2030⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z6982 u89 89) u98 98),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R Z321 u5 5),Z4929,(R (R (R Z7755 u52 52) u98 98) u116 116),(R Z321 u5 5)⟩,⟨Z1380,Z5524,Z1380,Z1380⟩,⟨Z2207,Z6570,Z2207,Z2207⟩,⟨Z3251,(R (R Z7101 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z518,Z5019,Z518,Z518⟩,⟨(R u96 Z1605 96),(R Z5743 u29 29),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),Z6735,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3452,(R Z7241 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z743,Z5150,Z743,Z743⟩,⟨(R Z1866 u98 98),Z6070,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R (R Z6850 u52 52) u116 116),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,⟨Z3710,(R (R Z7383 u52 52) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z159,Z4785,(R (R Z7694 u89 89) u98 98),Z159⟩,⟨(R Z1198 u85 85),Z5356,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2073 112),Z6414,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3035,(R Z7000 u98 98),Z3035,Z3035⟩⟩,⟨⟨Z353,Z4946,(R (R Z7782 u52 52) u116 116),Z353⟩,⟨(R u32 Z1431 32),Z5547,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,Z6612,Z2236,Z2236⟩,⟨Z3317,(R Z7134 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z563,Z5057,Z563,Z563⟩,⟨(R u96 Z1646 96),Z5784,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z6759,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3524,Z7267,Z3524,Z3524⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5181,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6118,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2776,(R (R Z6873 u52 52) u116 116),Z2776,Z2776⟩,⟨Z3820,(R (R (R Z7434 u77 77) u89 89) u98 98),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4843,(R Z7714 u89 89),(R u65 Z221 65)⟩,⟨(R u96 Z1241 96),Z5380,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6444,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),Z7032,(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4972,Z7816,(R u65 Z434 65)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z5603 u29 29),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z6660 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3339,(R (R Z7161 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z617,Z5082,Z617,Z617⟩,⟨(R u50 Z1726 50),Z5841,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2429 112),(R (R Z6782 u77 77) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3615,(R Z7322 u98 98),Z3615,Z3615⟩⟩,⟨⟨Z968,Z5213,Z968,Z968⟩,⟨Z1960,Z6164,Z1960,Z1960⟩,⟨(R u115 Z2820 115),(R Z6902 u77 77),(R u115 Z2820 115),(R u115 Z2820 115)⟩,⟨Z3859,(R (R (R Z7455 u52 52) u77 77) u116 116),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3864,(R (R (R Z7475 u52 52) u77 77) u116 116),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u115 Z980 115),Z5231,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1974,(R Z6190 u89 89),Z1974,Z1974⟩,⟨(R u115 Z2832 115),Z6910,(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z260,Z4859,(R (R (R Z7721 u52 52) u89 89) u116 116),Z260⟩,⟨(R (R (R Z1275 u9 9) u17 17) u29 29),Z5396,(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,⟨Z2146,(R Z6502 u89 89),Z2146,Z2146⟩,⟨(R Z3155 u117 117),Z7044,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z470,Z4979,(R (R Z7822 u52 52) u116 116),Z470⟩,⟨(R u32 Z1532 32),Z5671,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),(R (R Z6670 u52 52) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3380,(R Z7178 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u29 29),Z5094,(R (R (R Z644 u5 5) u9 9) u29 29),(R (R (R Z644 u5 5) u9 9) u29 29)⟩,⟨(R u50 Z1731 50),Z5871,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u112 Z2434 112),(R Z6790 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3632,Z7329,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R (R (R Z7591 u52 52) u98 98) u116 116),(R u1 Z92 1)⟩,⟨Z1095,(R Z5262 u29 29),Z1095,Z1095⟩,⟨Z2016,Z6258,Z2016,Z2016⟩,⟨(R u50 Z2960 50),(R Z6937 u77 77),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z293,Z4913,(R Z7744 u98 98),Z293⟩,⟨Z1360,(R Z5459 u29 29),Z1360,Z1360⟩,⟨(R Z2188 u98 98),(R Z6540 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3207,(R (R Z7071 u77 77) u89 89),Z3207,Z3207⟩⟩,⟨⟨Z497,(R Z5003 u29 29),Z7843,Z497⟩,⟨(R u32 Z1578 32),(R Z5720 u29 29),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,Z6722,Z2327,Z2327⟩,⟨Z3430,Z7218,Z3430,Z3430⟩⟩,⟨⟨(R Z721 u77 77),(R Z5139 u29 29),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1809,Z6030,Z1809,Z1809⟩,⟨(R u112 Z2482 112),(R Z6837 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3675,Z7363,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4756,(R (R Z7620 u52 52) u116 116),(R u65 Z130 65)⟩,⟨(R u21 Z1162 21),Z5286,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2045 48),(R (R (R Z6328 u52 52) u77 77) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3005,(R Z6988 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z332,Z4934,(R Z7761 u98 98),Z332⟩,⟨(R Z1409 u89 89),(R Z5534 u29 29),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2217,Z6582,Z2217,Z2217⟩,⟨Z3261,(R Z7121 u89 89),Z3261,Z3261⟩⟩,⟨⟨Z531,Z5033,Z531,Z531⟩,⟨(R u32 Z1628 32),(R Z5749 u29 29),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z6741,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3465,(R Z7248 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R Z771 u77 77),Z5160,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1871,Z6084,Z1871,Z1871⟩,⟨(R u50 Z2745 50),Z6858,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3724,Z7393,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z165,Z4793,(R (R (R Z7699 u52 52) u89 89) u116 116),Z165⟩,⟨(R u32 Z1209 32),Z5362,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,Z6424,Z2084,Z2084⟩,⟨Z3052,Z7009,Z3052,Z3052⟩⟩,⟨⟨Z372,Z4951,Z7789,Z372⟩,⟨(R u96 Z1446 96),Z5564,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z6624,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3323,Z7140,Z3323,Z3323⟩⟩,⟨⟨Z590,Z5063,Z590,Z590⟩,⟨(R u96 Z1651 96),Z5809,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),(R Z6768 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3531,(R (R Z7278 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5195,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1931,Z6138,Z1931,Z1931⟩,⟨(R (R Z2785 u114 114) u117 117),Z6882,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3827,(R (R Z7442 u77 77) u89 89),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3870,(R Z7484 u77 77),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u82 Z1016 82),(R Z5247 u29 29),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1980,Z6202,Z1980,Z1980⟩,⟨Z2864,Z6916,Z2864,Z2864⟩⟩,⟨⟨Z264,Z4864,(R Z7727 u89 89),Z264⟩,⟨Z1307,Z5403,Z1307,Z1307⟩,⟨Z2161,(R (R (R Z6512 u52 52) u89 89) u116 116),Z2161,Z2161⟩,⟨Z3163,Z7051,Z3163,Z3163⟩⟩,⟨⟨Z475,Z4985,Z7830,Z475⟩,⟨(R u96 Z1546 96),Z5685,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2304,Z6684,Z2304,Z2304⟩,⟨Z3393,(R (R Z7182 u52 52) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z678,Z5107,Z678,Z678⟩,⟨Z1770,Z5962,Z1770,Z1770⟩,⟨(R u48 Z2462 48),Z6809,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3644,(R Z7345 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4733,(R Z7596 u98 98),(R u1 Z102 1)⟩,⟨(R Z1121 u18 18),(R Z5266 u29 29),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z2021,Z6274,Z2021,Z2021⟩,⟨Z2965,(R Z6960 u89 89),Z2965,Z2965⟩⟩,⟨⟨(R Z298 u66 66),Z4922,(R (R (R Z7748 u52 52) u98 98) u116 116),(R Z298 u66 66)⟩,⟨Z1371,Z5481,Z1371,Z1371⟩,⟨Z2193,(R Z6552 u98 98),Z2193,Z2193⟩,⟨Z3233,(R (R (R Z7076 u52 52) u77 77) u116 116),Z3233,Z3233⟩⟩,⟨⟨(R Z506 u66 66),(R Z5007 u29 29),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1582 32),(R Z5730 u29 29),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,Z6726,Z2335,Z2335⟩,⟨Z3439,Z7222,Z3439,Z3439⟩⟩,⟨⟨Z736,(R Z5143 u29 29),Z736,Z736⟩,⟨Z1819,(R Z6042 u77 77),Z1819,Z1819⟩,⟨(R u112 Z2487 112),(R Z6841 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3699,Z7368,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z152,Z4761,Z7628,Z152⟩,⟨Z1181,Z5330,Z1181,Z1181⟩,⟨(R u112 Z2058 112),(R Z6338 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6993 u98 98),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z341,Z4939,(R Z7766 u98 98),Z341⟩,⟨Z1413,(R Z5540 u29 29),Z1413,Z1413⟩,⟨Z2226,Z6594,Z2226,Z2226⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7126 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z536 u9 9),Z5038,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1636 32),Z5764,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),Z6745,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3503,(R Z7252 u98 98),Z3503,Z3503⟩⟩,⟨⟨Z775,Z5170,Z775,Z775⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6092,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2749,(R (R Z6863 u52 52) u116 116),Z2749,Z2749⟩,⟨Z3758,(R Z7415 u77 77),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z186,Z4812,(R Z7705 u89 89),Z186⟩,⟨(R u32 Z1219 32),Z5373,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2110,(R (R Z6428 u52 52) u116 116),Z2110,Z2110⟩,⟨Z3081,(R (R Z7016 u52 52) u116 116),Z3081,Z3081⟩⟩,⟨⟨Z380,Z4960,Z7801,Z380⟩,⟨(R u96 Z1456 96),Z5576,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z6636,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3327,(R (R Z7152 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z599,Z5071,Z599,Z599⟩,⟨(R u96 Z1655 96),Z5819,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z6772,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3559,(R (R Z7282 u52 52) u116 116),Z3559,Z3559⟩⟩,⟨⟨Z936,Z5199,Z936,Z936⟩,⟨Z1946,(R (R Z6148 u52 52) u116 116),Z1946,Z1946⟩,⟨Z2796,(R Z6891 u98 98),Z2796,Z2796⟩,⟨Z3831,(R (R Z7446 u77 77) u98 98),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3874,(R Z7580 u89 89),(R u1 Z40 1)⟩,⟨(R u82 Z1027 82),Z5251,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1995,Z6214,Z1995,Z1995⟩,⟨(R Z2888 u116 116),Z6925,(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨(R Z269 u5 5),Z4888,(R Z7734 u98 98),(R Z269 u5 5)⟩,⟨(R Z1328 u18 18),Z5407,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2168,(R Z6523 u89 89),Z2168,Z2168⟩,⟨Z3181,(R Z7058 u98 98),Z3181,Z3181⟩⟩,⟨⟨(R Z483 u9 9),Z4994,(R (R Z7835 u52 52) u116 116),(R Z483 u9 9)⟩,⟨(R u96 Z1556 96),Z5704,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2311,Z6702,Z2311,Z2311⟩,⟨Z3399,(R (R Z7191 u77 77) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z692,Z5120,Z692,Z692⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z5990 u98 98),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6816,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3651,(R Z7353 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4741,Z7602,(R u65 Z116 65)⟩,⟨(R u82 Z1139 82),Z5270,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2027,(R (R Z6306 u77 77) u89 89),Z2027,Z2027⟩,⟨Z2988,Z6966,Z2988,Z2988⟩⟩,⟨⟨Z309,(R Z4926 u29 29),(R Z7752 u98 98),Z309⟩,⟨Z1376,Z5508,Z1376,Z1376⟩,⟨Z2203,(R Z6562 u98 98),Z2203,Z2203⟩,⟨Z3248,Z7098,Z3248,Z3248⟩⟩,⟨⟨(R Z511 u66 66),Z5015,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1602 96),(R Z5740 u29 29),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2344 u77 77),Z6731,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3447,(R (R Z7238 u89 89) u98 98),Z3447,Z3447⟩⟩,⟨⟨Z740,(R Z5147 u29 29),Z740,Z740⟩,⟨Z1851,(R Z6058 u89 89),Z1851,Z1851⟩,⟨(R u115 (R u113 Z2612 113) 115),(R Z6845 u98 98),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3706,Z7375,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z156,(R Z4773 u29 29),(R (R (R (R Z7691 u52 52) u89 89) u98 98) u116 116),Z156⟩,⟨(R Z1195 u85 85),Z5340,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2067 112),(R Z6346 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3031,(R Z6997 u98 98),Z3031,Z3031⟩⟩,⟨⟨Z350,Z4943,Z7772,Z350⟩,⟨(R u32 Z1425 32),Z5544,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,(R (R Z6608 u52 52) u116 116),Z2230,Z2230⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7130 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z560,Z5045,Z560,Z560⟩,⟨(R u96 Z1643 96),Z5772,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),(R Z6754 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3519,Z7258,Z3519,Z3519⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5176,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1912,Z6106,Z1912,Z1912⟩,⟨Z2754,(R (R Z6870 u52 52) u116 116),Z2754,Z2754⟩,⟨Z3762,(R Z7420 u77 77),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4819,(R Z7710 u89 89),(R Z190 u66 66)⟩,⟨(R u96 Z1235 96),Z5377,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6436,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3105,(R (R Z7024 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z403,Z4969,(R (R Z7806 u52 52) u116 116),Z403⟩,⟨(R (R Z1514 u85 85) u89 89),Z5597,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z6654 u52 52) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3333,(R (R Z7158 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z613,Z5078,Z613,Z613⟩,⟨Z1723,Z5827,Z1723,Z1723⟩,⟨(R u48 Z2410 48),Z6776,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3566,(R Z7300 u77 77),Z3566,Z3566⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5206,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1954,Z6156,Z1954,Z1954⟩,⟨(R (R Z2813 u51 51) u53 53),Z6897,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3855,(R (R Z7450 u77 77) u98 98),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3878,(R Z7586 u89 89),Z88⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R Z5258 u29 29),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,⟨Z2006,Z6230,Z2006,Z2006⟩,⟨Z2946,Z6930,Z2946,Z2946⟩⟩,⟨⟨Z281,Z4907,(R Z7739 u98 98),Z281⟩,⟨(R u82 Z1350 82),Z5423,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2181,(R Z6534 u98 98),Z2181,Z2181⟩,⟨Z3190,Z7063,Z3190,Z3190⟩⟩,⟨⟨Z489,Z4999,(R (R Z7839 u52 52) u116 116),Z489⟩,⟨(R u96 Z1560 96),(R Z5711 u29 29),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2315,Z6715,Z2315,Z2315⟩,⟨Z3420,(R Z7197 u77 77),Z3420,Z3420⟩⟩,⟨⟨Z715,Z5132,Z715,Z715⟩,⟨(R u115 Z1797 115),(R (R Z6006 u52 52) u116 116),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u112 Z2478 112),(R Z6831 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3666,(R Z7357 u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4749,(R (R Z7612 u52 52) u116 116),(R u65 Z126 65)⟩,⟨(R u21 Z1149 21),Z5274,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2032 48),(R Z6320 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6983 u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z323 u5 5),Z4930,(R (R (R Z7756 u52 52) u98 98) u116 116),(R Z323 u5 5)⟩,⟨Z1403,Z5526,Z1403,Z1403⟩,⟨Z2208,Z6572,Z2208,Z2208⟩,⟨Z3252,Z7103,Z3252,Z3252⟩⟩,⟨⟨Z519,Z5020,Z519,Z519⟩,⟨(R u96 Z1606 96),(R Z5744 u29 29),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),(R Z6737 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3454,(R (R (R Z7242 u52 52) u89 89) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z749,Z5151,Z749,Z749⟩,⟨(R (R Z1867 u98 98) u116 116),Z6072,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6851,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3713,(R (R Z7384 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z160,Z4787,(R (R Z7695 u89 89) u98 98),Z160⟩,⟨Z1199,Z5357,Z1199,Z1199⟩,⟨(R u112 Z2074 112),Z6416,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u115 Z3042 115),Z7002,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z354,Z4947,(R (R Z7783 u52 52) u116 116),Z354⟩,⟨(R u32 Z1432 32),Z5548,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2237,Z6614,Z2237,Z2237⟩,⟨Z3319,(R Z7135 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z564,Z5058,Z564,Z564⟩,⟨(R u96 Z1647 96),Z5792,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z6760,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3525,Z7269,Z3525,Z3525⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5182,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6126 u89 89),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2780,Z6874,Z2780,Z2780⟩,⟨Z3821,(R (R Z7435 u77 77) u89 89),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4848,(R Z7717 u89 89),(R u65 Z227 65)⟩,⟨(R u96 Z1242 96),Z5390,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,Z6446,Z2136,Z2136⟩,⟨Z3141,Z7037,Z3141,Z3141⟩⟩,⟨⟨(R u65 Z441 65),Z4973,(R (R Z7818 u52 52) u116 116),(R u65 Z441 65)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z5653 u29 29),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z6662 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3341,(R (R Z7162 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z622,Z5086,Z622,Z622⟩,⟨Z1727,Z5842,Z1727,Z1727⟩,⟨(R u112 Z2430 112),(R (R Z6783 u77 77) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3617,Z7323,Z3617,Z3617⟩⟩,⟨⟨(R u115 Z969 115),Z5223,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1966,Z6168,Z1966,Z1966⟩,⟨Z2821,Z6904,Z2821,Z2821⟩,⟨Z3860,(R (R (R Z7462 u52 52) u77 77) u116 116),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R (R (R Z7476 u52 52) u77 77) u116 116),(R u65 Z24 65)⟩,⟨(R Z983 u81 81),(R Z5236 u29 29),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1976 u98 98),(R Z6191 u89 89),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2833,(R (R Z6911 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨Z261,Z4860,(R (R (R Z7722 u52 52) u89 89) u116 116),Z261⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5397,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2156,(R Z6504 u89 89),Z2156,Z2156⟩,⟨(R (R Z3156 u117 117) u121 121),Z7045,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z471,(R Z4980 u29 29),Z7823,Z471⟩,⟨(R u32 Z1533 32),Z5679,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),(R (R Z6672 u52 52) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3384,Z7179,Z3384,Z3384⟩⟩,⟨⟨Z671,Z5096,Z671,Z671⟩,⟨(R u50 Z1732 50),Z5934,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u112 Z2435 112),(R Z6791 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3635,Z7330,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R Z7592 u98 98),(R u1 Z99 1)⟩,⟨(R u21 Z1098 21),(R Z5263 u29 29),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2017,Z6262,Z2017,Z2017⟩,⟨Z2962,(R (R (R Z6940 u52 52) u77 77) u116 116),Z2962,Z2962⟩⟩,⟨⟨(R Z294 u66 66),Z4914,(R Z7745 u98 98),(R Z294 u66 66)⟩,⟨Z1363,(R Z5462 u29 29),Z1363,Z1363⟩,⟨Z2189,(R Z6542 u98 98),Z2189,Z2189⟩,⟨Z3208,(R (R Z7072 u77 77) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z498,(R Z5004 u29 29),Z7844,Z498⟩,⟨(R u32 Z1579 32),(R Z5721 u29 29),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,Z6723,Z2329,Z2329⟩,⟨Z3433,Z7219,Z3433,Z3433⟩⟩,⟨⟨Z723,(R Z5140 u29 29),Z723,Z723⟩,⟨(R u115 Z1810 115),Z6032,(R u115 Z1810 115),(R u115 Z1810 115)⟩,⟨(R u112 Z2483 112),(R Z6838 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3677,(R (R Z7364 u52 52) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z139,(R Z4757 u29 29),(R (R Z7621 u52 52) u116 116),Z139⟩,⟨(R u21 Z1164 21),Z5292,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2047 48),(R Z6330 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3006,(R Z6990 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z333,Z4935,(R Z7763 u98 98),Z333⟩,⟨(R Z1410 u89 89),(R Z5536 u29 29),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2218,Z6584,Z2218,Z2218⟩,⟨Z3262,(R (R (R Z7122 u52 52) u89 89) u116 116),Z3262,Z3262⟩⟩,⟨⟨Z532,Z5034,Z532,Z532⟩,⟨(R u32 Z1629 32),(R Z5751 u29 29),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),(R (R Z6742 u52 52) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3467,(R Z7249 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R Z772 u77 77),Z5163,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1873,Z6086,Z1873,Z1873⟩,⟨(R u50 Z2746 50),Z6859,(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3733,(R (R Z7412 u77 77) u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z173,Z4797,(R Z7701 u89 89),Z173⟩,⟨(R u32 Z1215 32),(R Z5363 u29 29),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6425 u52 52) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3075,(R (R Z7010 u52 52) u116 116),Z3075,Z3075⟩⟩,⟨⟨Z377,(R Z4955 u29 29),Z7791,Z377⟩,⟨(R u96 Z1450 96),Z5565,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z6628,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3324,(R (R Z7146 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z591,Z5065,Z591,Z591⟩,⟨(R u96 Z1652 96),Z5813,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),(R Z6769 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3533,(R (R Z7279 u52 52) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5196,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1934,Z6140,Z1934,Z1934⟩,⟨(R Z2786 u114 114),Z6884,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3828,(R (R Z7443 u77 77) u89 89),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3871,(R Z7487 u77 77),(R u1 Z36 1)⟩,⟨(R u82 Z1017 82),Z5248,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1989,Z6206,Z1989,Z1989⟩,⟨(R Z2865 u52 52),Z6919,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z265,Z4871,(R Z7728 u89 89),Z265⟩,⟨Z1310,Z5404,Z1310,Z1310⟩,⟨Z2162,(R Z6516 u89 89),Z2162,Z2162⟩,⟨Z3165,(R Z7053 u77 77),Z3165,Z3165⟩⟩,⟨⟨Z479,(R Z4991 u29 29),Z7831,Z479⟩,⟨(R u96 Z1547 96),Z5687,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2305,Z6688,Z2305,Z2305⟩,⟨Z3394,Z7184,Z3394,Z3394⟩⟩,⟨⟨Z679,Z5109,Z679,Z679⟩,⟨Z1774,Z5966,Z1774,Z1774⟩,⟨(R u48 Z2463 48),(R (R Z6812 u52 52) u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3645,(R (R (R Z7347 u52 52) u89 89) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4734,Z7598,(R u1 Z103 1)⟩,⟨(R u82 Z1133 82),(R Z5267 u29 29),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2024,Z6276,Z2024,Z2024⟩,⟨(R u50 Z2966 50),(R Z6961 u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R Z299 u66 66),Z4923,(R Z7749 u98 98),(R Z299 u66 66)⟩,⟨Z1372,Z5488,Z1372,Z1372⟩,⟨Z2198,(R Z6555 u98 98),Z2198,Z2198⟩,⟨Z3234,(R Z7078 u77 77),Z3234,Z3234⟩⟩,⟨⟨(R Z507 u66 66),Z5012,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1599 96),(R Z5731 u29 29),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,Z6728,Z2338,Z2338⟩,⟨Z3443,Z7223,Z3443,Z3443⟩⟩,⟨⟨Z737,(R Z5144 u29 29),Z737,Z737⟩,⟨Z1820,(R Z6044 u77 77),Z1820,Z1820⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R (R Z6842 u52 52) u98 98) u116 116),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3701,(R (R Z7371 u52 52) u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z153,Z4767,(R (R Z7688 u89 89) u98 98),Z153⟩,⟨Z1191,Z5331,Z1191,Z1191⟩,⟨(R u112 Z2061 112),(R Z6340 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6994 u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z347,Z4940,(R Z7767 u98 98),Z347⟩,⟨(R u32 Z1414 32),(R Z5541 u29 29),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2227,Z6598,Z2227,Z2227⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7127 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z538 u9 9),Z5040,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1638 32),Z5768,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),Z6746,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3505,(R Z7253 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z777,Z5171,Z777,Z777⟩,⟨Z1899,Z6098,Z1899,Z1899⟩,⟨Z2750,Z6864,Z2750,Z2750⟩,⟨Z3759,(R Z7416 u77 77),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z187,(R Z4815 u29 29),(R (R (R Z7706 u52 52) u89 89) u116 116),Z187⟩,⟨(R u32 Z1221 32),Z5374,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2113,Z6430,Z2113,Z2113⟩,⟨Z3094,Z7017,Z3094,Z3094⟩⟩,⟨⟨Z382,Z4966,(R (R Z7803 u52 52) u116 116),Z382⟩,⟨(R u96 Z1457 96),Z5580,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),Z6638,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3328,Z7153,Z3328,Z3328⟩⟩,⟨⟨Z600,Z5072,Z600,Z600⟩,⟨(R u96 Z1656 96),Z5821,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),(R (R Z6773 u52 52) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3560,Z7288,Z3560,Z3560⟩⟩,⟨⟨Z941,Z5201,Z941,Z941⟩,⟨Z1948,Z6150,Z1948,Z1948⟩,⟨Z2797,Z6892,Z2797,Z2797⟩,⟨Z3832,(R (R (R (R Z7447 u52 52) u77 77) u98 98) u116 116),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3875,(R Z7581 u89 89),(R u1 Z42 1)⟩,⟨(R u82 Z1029 82),Z5252,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1996,Z6222,Z1996,Z1996⟩,⟨Z2890,(R (R Z6926 u52 52) u116 116),Z2890,Z2890⟩⟩,⟨⟨(R Z270 u5 5),Z4892,(R (R (R Z7735 u52 52) u98 98) u116 116),(R Z270 u5 5)⟩,⟨(R Z1333 u18 18),Z5413,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2169,(R Z6526 u89 89),Z2169,Z2169⟩,⟨Z3182,Z7059,Z3182,Z3182⟩⟩,⟨⟨(R Z484 u9 9),Z4995,(R (R Z7836 u52 52) u116 116),(R Z484 u9 9)⟩,⟨(R u96 Z1557 96),Z5706,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,Z6712,Z2312,Z2312⟩,⟨Z3412,(R (R Z7192 u77 77) u98 98),Z3412,Z3412⟩⟩,⟨⟨Z693,(R Z5127 u29 29),Z693,Z693⟩,⟨(R (R Z1789 u33 33) u51 51),Z5994,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6817,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3658,(R Z7354 u98 98),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4743,Z7605,(R u65 Z117 65)⟩,⟨(R u82 Z1140 82),Z5271,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2028,(R (R Z6310 u77 77) u98 98),Z2028,Z2028⟩,⟨Z2991,Z6967,Z2991,Z2991⟩⟩,⟨⟨Z310,Z4927,(R Z7753 u98 98),Z310⟩,⟨Z1377,Z5511,Z1377,Z1377⟩,⟨Z2204,(R Z6563 u98 98),Z2204,Z2204⟩,⟨Z3249,Z7099,Z3249,Z3249⟩⟩,⟨⟨Z512,Z5017,Z512,Z512⟩,⟨(R u96 Z1603 96),(R Z5741 u29 29),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2345 u77 77),Z6732,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3449,(R Z7239 u89 89),Z3449,Z3449⟩⟩,⟨⟨Z741,Z5148,Z741,Z741⟩,⟨Z1853,(R Z6062 u98 98),Z1853,Z1853⟩,⟨(R u115 (R u113 Z2613 113) 115),(R Z6846 u98 98),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,⟨Z3707,(R (R Z7377 u52 52) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z157,Z4774,(R (R Z7692 u89 89) u98 98),Z157⟩,⟨(R Z1196 u85 85),Z5342,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2070 112),(R Z6406 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3032,(R Z6998 u98 98),Z3032,Z3032⟩⟩,⟨⟨Z351,Z4944,Z7773,Z351⟩,⟨(R u32 Z1426 32),Z5545,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,Z6610,Z2231,Z2231⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7131 u52 52) u98 98) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z561,Z5046,Z561,Z561⟩,⟨(R u96 Z1644 96),Z5775,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),Z6755,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3521,(R (R Z7259 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5177,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6110 u77 77),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2774,(R (R Z6871 u52 52) u116 116),Z2774,Z2774⟩,⟨Z3763,(R Z7421 u77 77),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4822,(R (R (R Z7712 u52 52) u89 89) u116 116),(R Z191 u66 66)⟩,⟨(R u96 Z1236 96),Z5378,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2133 u97 97) u121 121),Z6438,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3108,(R (R Z7025 u52 52) u116 116),Z3108,Z3108⟩⟩,⟨⟨Z404,Z4970,(R (R Z7807 u52 52) u116 116),Z404⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z5601 u29 29),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z6656 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3335,(R (R Z7159 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z614,Z5080,Z614,Z614⟩,⟨(R u50 Z1724 50),Z5833,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u48 Z2411 48),Z6777,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3613,(R (R (R Z7301 u52 52) u77 77) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z5211 u29 29),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1958,Z6158,Z1958,Z1958⟩,⟨(R u115 Z2818 115),Z6899,(R u115 Z2818 115),(R u115 Z2818 115)⟩,⟨Z3857,(R (R Z7451 u77 77) u98 98),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3879,(R Z7587 u89 89),(R u1 Z89 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z5259 u29 29),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2007,Z6242,Z2007,Z2007⟩,⟨(R u50 Z2957 50),(R Z6933 u77 77),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z282,Z4909,(R Z7740 u98 98),Z282⟩,⟨(R u82 Z1351 82),Z5427,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2183 u98 98),(R Z6535 u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3192,Z7064,Z3192,Z3192⟩⟩,⟨⟨Z491,Z5000,(R (R Z7840 u52 52) u116 116),Z491⟩,⟨(R u96 Z1561 96),(R Z5712 u29 29),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2316,(R Z6716 u77 77),Z2316,Z2316⟩,⟨Z3424,(R Z7200 u77 77),Z3424,Z3424⟩⟩,⟨⟨(R Z718 u77 77),Z5136,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1798,(R (R Z6007 u52 52) u116 116),Z1798,Z1798⟩,⟨(R u112 Z2479 112),(R (R (R Z6833 u52 52) u89 89) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3668,(R Z7358 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4751,Z7617,(R u65 Z127 65)⟩,⟨(R u21 Z1159 21),Z5275,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2035 48),(R Z6322 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6984 u89 89),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4931,(R (R (R Z7757 u52 52) u98 98) u116 116),(R Z326 u5 5)⟩,⟨Z1406,Z5529,Z1406,Z1406⟩,⟨Z2209,Z6574,Z2209,Z2209⟩,⟨Z3253,(R (R Z7118 u89 89) u98 98),Z3253,Z3253⟩⟩,⟨⟨Z522,Z5029,Z522,Z522⟩,⟨(R u96 Z1607 96),(R Z5745 u29 29),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),(R Z6738 u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3455,(R Z7243 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z767,Z5153,Z767,Z767⟩,⟨(R (R Z1868 u98 98) u116 116),Z6074,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6854,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,⟨Z3715,(R (R Z7385 u52 52) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z161,(R Z4788 u29 29),(R (R Z7696 u89 89) u98 98),Z161⟩,⟨(R Z1200 u85 85),Z5358,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2076 112),Z6418,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u115 Z3043 115),(R (R Z7003 u52 52) u116 116),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z359,Z4948,(R (R Z7784 u52 52) u116 116),Z359⟩,⟨(R u96 Z1440 96),Z5559,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2238,Z6616,Z2238,Z2238⟩,⟨Z3320,(R Z7136 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z565,Z5059,Z565,Z565⟩,⟨(R u96 Z1648 96),Z5794,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z6762,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3527,Z7270,Z3527,Z3527⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5188,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6130 u98 98),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2781 u114 114) u117 117),Z6875,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3823,(R (R Z7437 u77 77) u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4850 u29 29),(R (R (R Z7718 u52 52) u89 89) u116 116),(R u65 Z233 65)⟩,⟨(R u96 Z1244 96),Z5391,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2141,Z6448,Z2141,Z2141⟩,⟨Z3147,Z7040,Z3147,Z3147⟩⟩,⟨⟨(R u65 Z447 65),Z4974,(R (R Z7819 u52 52) u116 116),(R u65 Z447 65)⟩,⟨Z1519,(R Z5657 u29 29),Z1519,Z1519⟩,⟨(R u112 Z2280 112),(R (R Z6664 u52 52) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3352,Z7170,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u29 29),(R Z5091 u29 29),(R (R (R Z639 u5 5) u9 9) u29 29),(R (R (R Z639 u5 5) u9 9) u29 29)⟩,⟨(R u50 Z1728 50),Z5848,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u112 Z2431 112),(R Z6784 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3618,Z7325,Z3618,Z3618⟩⟩,⟨⟨Z970,Z5225,Z970,Z970⟩,⟨Z1970,(R Z6174 u77 77),Z1970,Z1970⟩,⟨Z2822,(R Z6906 u89 89),Z2822,Z2822⟩,⟨Z3861,(R (R (R Z7468 u52 52) u77 77) u116 116),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R (R (R Z7477 u52 52) u77 77) u116 116),(R u65 Z25 65)⟩,⟨Z989,Z5237,Z989,Z989⟩,⟨Z1977,(R Z6194 u98 98),Z1977,Z1977⟩,⟨(R Z2837 u117 117),Z6912,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z262,Z4861,(R Z7723 u89 89),Z262⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),Z5401,(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2158,(R Z6506 u89 89),Z2158,Z2158⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7047 u52 52) u116 116),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z472,Z4981,Z7824,Z472⟩,⟨(R u32 Z1534 32),Z5680,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z6676,Z2295,Z2295⟩,⟨Z3385,Z7180,Z3385,Z3385⟩⟩,⟨⟨Z676,Z5101,Z676,Z676⟩,⟨(R Z1734 u33 33),Z5954,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2436 112),(R Z6807 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3639,(R (R Z7343 u89 89) u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R Z7593 u98 98),(R u1 Z100 1)⟩,⟨(R u21 Z1103 21),(R Z5264 u29 29),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2018,(R (R Z6270 u52 52) u116 116),Z2018,Z2018⟩,⟨(R u50 Z2963 50),(R Z6942 u77 77),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R Z295 u66 66),Z4915,(R Z7746 u98 98),(R Z295 u66 66)⟩,⟨Z1368,Z5464,Z1368,Z1368⟩,⟨Z2191,(R (R (R Z6546 u52 52) u98 98) u116 116),Z2191,Z2191⟩,⟨Z3210,(R Z7073 u77 77),Z3210,Z3210⟩⟩,⟨⟨Z501,(R Z5005 u29 29),Z501,Z501⟩,⟨(R u32 Z1580 32),(R Z5723 u29 29),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,Z6724,Z2332,Z2332⟩,⟨Z3434,Z7220,Z3434,Z3434⟩⟩,⟨⟨Z724,(R Z5141 u29 29),Z724,Z724⟩,⟨(R Z1813 u97 97),Z6034,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2484 112),(R Z6839 u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3680,Z7366,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z141,Z4758,(R (R Z7622 u52 52) u116 116),Z141⟩,⟨Z1167,Z5296,Z1167,Z1167⟩,⟨(R u48 Z2048 48),(R Z6332 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3009,(R Z6991 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z335,Z4936,(R Z7764 u98 98),Z335⟩,⟨Z1411,(R Z5537 u29 29),Z1411,Z1411⟩,⟨Z2219,Z6586,Z2219,Z2219⟩,⟨Z3264,(R Z7123 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R Z533 u9 9),Z5035,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1631 32),(R Z5752 u29 29),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2362 48),Z6743,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3500,(R Z7250 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R Z773 u77 77),Z5166,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6088,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2747 50),Z6860,(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3735,(R (R Z7413 u77 77) u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z175,(R Z4802 u29 29),(R Z7702 u89 89),Z175⟩,⟨(R u32 Z1216 32),(R Z5365 u29 29),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6426 u52 52) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3077 u52 52),Z7011,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z378,Z4956,Z7795,Z378⟩,⟨(R u96 Z1451 96),Z5566,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),(R (R Z6630 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3325,Z7148,Z3325,Z3325⟩⟩,⟨⟨Z593,Z5066,Z593,Z593⟩,⟨(R u96 Z1653 96),Z5816,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6770,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3555,(R (R Z7280 u52 52) u116 116),Z3555,Z3555⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R Z5197 u29 29),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1942,Z6142,Z1942,Z1942⟩,⟨Z2787,Z6885,Z2787,Z2787⟩,⟨Z3829,(R (R Z7444 u77 77) u98 98),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3872,(R (R Z7578 u89 89) u98 98),(R u1 Z37 1)⟩,⟨(R u82 Z1018 82),Z5249,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1990,(R (R Z6210 u52 52) u116 116),Z1990,Z1990⟩,⟨(R Z2866 u52 52),(R Z6921 u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z266,Z4876,(R Z7731 u89 89),Z266⟩,⟨Z1313,Z5405,Z1313,Z1313⟩,⟨Z2165,(R Z6518 u89 89),Z2165,Z2165⟩,⟨Z3167,Z7055,Z3167,Z3167⟩⟩,⟨⟨(R Z480 u9 9),Z4992,(R (R Z7833 u52 52) u116 116),(R Z480 u9 9)⟩,⟨(R u96 Z1548 96),Z5692,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2308,Z6694,Z2308,Z2308⟩,⟨Z3395,Z7186,Z3395,Z3395⟩⟩,⟨⟨Z680,Z5113,Z680,Z680⟩,⟨Z1783,(R Z5970 u77 77),Z1783,Z1783⟩,⟨(R u48 Z2471 48),Z6814,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3647,(R Z7349 u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4737,(R (R Z7599 u52 52) u116 116),(R u1 Z104 1)⟩,⟨(R u82 Z1134 82),Z5268,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2025,Z6286,Z2025,Z2025⟩,⟨Z2984,Z6962,Z2984,Z2984⟩⟩,⟨⟨Z300,Z4924,(R Z7750 u98 98),Z300⟩,⟨Z1374,Z5497,Z1374,Z1374⟩,⟨Z2200,(R Z6556 u98 98),Z2200,Z2200⟩,⟨Z3235,(R Z7080 u77 77),Z3235,Z3235⟩⟩,⟨⟨(R Z509 u66 66),Z5013,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1600 96),(R Z5733 u29 29),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2342,Z6729,Z2342,Z2342⟩,⟨Z3445,Z7224,Z3445,Z3445⟩⟩,⟨⟨Z738,(R Z5145 u29 29),Z738,Z738⟩,⟨Z1822,Z6050,Z1822,Z1822⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6843 u98 98),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3703,Z7373,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z154,Z4768,(R (R Z7689 u89 89) u98 98),Z154⟩,⟨Z1192,Z5333,Z1192,Z1192⟩,⟨(R u112 Z2064 112),(R Z6342 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z6995 u52 52) u98 98) u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z348,(R Z4941 u29 29),(R Z7768 u98 98),Z348⟩,⟨(R u32 Z1419 32),Z5542,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,Z6600,Z2228,Z2228⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7128 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z544,Z5043,Z544,Z544⟩,⟨(R u32 Z1640 32),Z5769,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),Z6747,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3506,(R Z7255 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5172,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1901,Z6100,Z1901,Z1901⟩,⟨(R u50 Z2751 50),Z6866,(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3760,(R (R (R Z7417 u52 52) u77 77) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4816,(R Z7708 u89 89),(R Z188 u66 66)⟩,⟨(R u96 Z1229 96),Z5375,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2116,Z6432,Z2116,Z2116⟩,⟨(R Z3103 u116 116),(R (R Z7022 u52 52) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z385,Z4967,(R (R Z7804 u52 52) u116 116),Z385⟩,⟨(R u96 Z1458 96),Z5582,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),Z6642,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3330,Z7155,Z3330,Z3330⟩⟩,⟨⟨Z605,Z5074,Z605,Z605⟩,⟨(R u96 Z1657 96),Z5822,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z6774,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3561,(R Z7294 u77 77),Z3561,Z3561⟩⟩,⟨⟨(R Z957 u17 17),Z5202,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1950,Z6152,Z1950,Z1950⟩,⟨Z2807,Z6893,Z2807,Z2807⟩,⟨Z3852,(R (R Z7448 u77 77) u98 98),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3876,(R (R (R Z7582 u52 52) u89 89) u116 116),(R u1 Z44 1)⟩,⟨(R Z1040 u116 116),Z5256,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1998,Z6224,Z1998,Z1998⟩,⟨(R Z2891 u116 116),Z6928,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R Z272 u5 5),Z4899,(R Z7737 u98 98),(R Z272 u5 5)⟩,⟨(R u82 Z1347 82),Z5417,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2172,(R Z6527 u89 89),Z2172,Z2172⟩,⟨Z3184,Z7060,Z3184,Z3184⟩⟩,⟨⟨Z486,Z4996,(R (R Z7837 u52 52) u116 116),Z486⟩,⟨(R u96 Z1558 96),Z5707,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2313,Z6713,Z2313,Z2313⟩,⟨Z3417,(R Z7193 u77 77),Z3417,Z3417⟩⟩,⟨⟨Z695,Z5130,Z695,Z695⟩,⟨(R (R Z1791 u33 33) u51 51),Z5998,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R (R Z6829 u89 89) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3663,(R Z7355 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4744,(R (R Z7606 u52 52) u116 116),(R u65 Z118 65)⟩,⟨(R Z1145 u85 85),Z5272,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2029,(R (R Z6312 u77 77) u98 98),Z2029,Z2029⟩,⟨(R (R Z2993 u114 114) u121 121),Z6969,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z320,Z4928,(R (R (R Z7754 u52 52) u98 98) u116 116),Z320⟩,⟨Z1379,(R Z5521 u29 29),Z1379,Z1379⟩,⟨Z2205,(R Z6566 u98 98),Z2205,Z2205⟩,⟨Z3250,Z7100,Z3250,Z3250⟩⟩,⟨⟨Z517,Z5018,Z517,Z517⟩,⟨(R u96 Z1604 96),(R Z5742 u29 29),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,(R Z6733 u77 77),Z2348,Z2348⟩,⟨Z3451,(R Z7240 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z742,Z5149,Z742,Z742⟩,⟨(R (R Z1865 u98 98) u116 116),Z6066,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z6847 u98 98),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3708,Z7381,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z158,Z4777,(R (R Z7693 u89 89) u98 98),Z158⟩,⟨(R Z1197 u85 85),Z5346,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2071 112),(R Z6410 u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u115 Z3033 115),(R Z6999 u98 98),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z352,Z4945,(R (R Z7776 u52 52) u116 116),Z352⟩,⟨(R u32 Z1430 32),Z5546,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2235,Z6611,Z2235,Z2235⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7133 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z562,Z5052,Z562,Z562⟩,⟨(R u96 Z1645 96),Z5777,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),(R (R Z6758 u52 52) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3522,(R (R Z7266 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5179,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1919 u97 97),(R Z6112 u77 77),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2775,(R (R Z6872 u52 52) u116 116),Z2775,Z2775⟩,⟨Z3764,(R Z7422 u77 77),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4842,(R Z7713 u89 89),(R Z193 u66 66)⟩,⟨(R u96 Z1238 96),Z5379,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2134 u97 97) u121 121),Z6442,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),Z7031,(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z405,Z4971,Z7809,Z405⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z5602 u29 29),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2274 112),(R (R Z6658 u52 52) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3337,(R (R Z7160 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z616,Z5081,Z616,Z616⟩,⟨Z1725,Z5839,Z1725,Z1725⟩,⟨(R u112 Z2428 112),(R Z6780 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3614,(R Z7305 u77 77),Z3614,Z3614⟩⟩,⟨⟨Z967,Z5212,Z967,Z967⟩,⟨Z1959,Z6162,Z1959,Z1959⟩,⟨(R u115 Z2819 115),Z6901,(R u115 Z2819 115),(R u115 Z2819 115)⟩,⟨Z3858,(R (R Z7452 u77 77) u98 98),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3880,(R Z7588 u98 98),(R u1 Z90 1)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R Z5260 u29 29),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨Z2010,(R Z6250 u89 89),Z2010,Z2010⟩,⟨Z2958,(R (R Z6935 u77 77) u89 89),Z2958,Z2958⟩⟩,⟨⟨Z283,(R Z4910 u29 29),(R Z7741 u98 98),Z283⟩,⟨(R u82 Z1353 82),Z5453,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R Z2184 u98 98),(R Z6538 u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3193,Z7065,Z3193,Z3193⟩⟩,⟨⟨Z492,Z5001,(R (R Z7841 u52 52) u116 116),Z492⟩,⟨Z1572,(R Z5714 u29 29),Z1572,Z1572⟩,⟨Z2319,(R Z6720 u89 89),Z2319,Z2319⟩,⟨Z3425,(R Z7216 u89 89),Z3425,Z3425⟩⟩,⟨⟨(R Z719 u77 77),Z5137,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1800,(R (R Z6008 u52 52) u116 116),Z1800,Z1800⟩,⟨(R u112 Z2480 112),(R Z6834 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3670,(R Z7359 u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4752,(R (R Z7618 u52 52) u116 116),(R u65 Z128 65)⟩,⟨(R u21 Z1160 21),Z5276,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2038 48),(R Z6324 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2998 u114 114),(R Z6985 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z329,Z4932,(R (R (R Z7758 u52 52) u98 98) u116 116),Z329⟩,⟨(R Z1407 u89 89),Z5531,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2210,(R (R Z6578 u52 52) u116 116),Z2210,Z2210⟩,⟨Z3258,(R Z7119 u89 89),Z3258,Z3258⟩⟩,⟨⟨Z529,Z5030,Z529,Z529⟩,⟨(R u96 Z1608 96),(R Z5746 u29 29),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6739,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3456,(R Z7244 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z768,Z5155,Z768,Z768⟩,⟨(R Z1869 u116 116),Z6076,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u115 Z2626 115) u116 116),Z6856,(R (R u115 Z2626 115) u116 116),(R (R u115 Z2626 115) u116 116)⟩,⟨Z3716,(R (R Z7386 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z163,Z4789,(R Z7697 u89 89),Z163⟩,⟨Z1201,Z5360,Z1201,Z1201⟩,⟨Z2079,Z6420,Z2079,Z2079⟩,⟨(R u115 Z3045 115),Z7007,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z360,Z4949,(R (R Z7785 u52 52) u116 116),Z360⟩,⟨(R u96 Z1444 96),Z5560,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2240,Z6619,Z2240,Z2240⟩,⟨Z3321,Z7137,Z3321,Z3321⟩⟩,⟨⟨Z567,Z5061,Z567,Z567⟩,⟨(R u96 Z1649 96),Z5800,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),(R Z6764 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3528,(R (R Z7272 u52 52) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u82 Z920 82),Z5192,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1924,Z6134,Z1924,Z1924⟩,⟨(R (R Z2782 u114 114) u117 117),Z6876,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3824,(R (R (R (R Z7438 u52 52) u77 77) u89 89) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R Z4852 u29 29),(R (R (R Z7719 u52 52) u89 89) u116 116),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1245 96),Z5393,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,(R (R Z6494 u89 89) u98 98),Z2144,Z2144⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7042 u89 89),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4976,(R (R Z7820 u52 52) u116 116),(R (R Z455 u77 77) u89 89)⟩,⟨(R u32 Z1530 32),(R Z5658 u29 29),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),(R (R Z6666 u52 52) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3372,Z7175,Z3372,Z3372⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5092,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u50 Z1729 50),Z5858,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2432 112),(R (R (R Z6787 u52 52) u77 77) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3619,(R (R Z7326 u52 52) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u115 Z971 115),Z5227,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R Z1971 u98 98),(R Z6176 u77 77),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u115 Z2830 115),(R Z6907 u98 98),(R u115 Z2830 115),(R u115 Z2830 115)⟩,⟨Z3862,(R Z7472 u77 77),Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30024 ok30024)
