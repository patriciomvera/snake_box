import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s39189 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3178773) (lf 882787994900316182) (lf 90119)) (node (lf 1425576) (lf 9371864802941729341456) (lf 1425576) (lf 1425576)) (node (lf 1486230763086635018) (lf 7822257255745224917044) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1810641) (lf 141300398080068) (lf 1810641) (lf 1810641))) (node (node (lf 1155085) (lf 3506497) (lf 107759522054170) (lf 1155085)) (node (lf 7583703057) (lf 7822338305145354944536) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378728590) (lf 9298239987019668127816) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057627309) (lf 141304022384750) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79724190736521) (lf 3309941) (lf 1126007667169984562) (lf 79724190736521)) (node (lf 4228341787) (lf 8043708243428550230044) (lf 4228341787) (lf 4228341787)) (node (lf 1761367) (lf 738678858970333196) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 909801898902110216) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 50029859659787) (lf 7822104113566684741648) (lf 134148204118086) (lf 50029859659787)) (node (lf 1564849) (lf 9150566932148176764958) (lf 1564849) (lf 1564849)) (node (lf 138003407855819) (lf 4697890842) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104127525053) (lf 9003074034455920082956) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 1062931982679687190) (lf 1006706695)) (node (lf 11879653541) (lf 7526974227183351070744) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921925) (lf 8043735278220454035508) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 111059332055110) (lf 2007269) (lf 2007269))) (node (node (lf 112710479126669) (lf 3490121) (lf 1098993765584617498) (lf 112710479126669)) (node (lf 31339638579237) (lf 7822131141761518780444) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448465) (lf 9372062995410194464846) (lf 14027448465) (lf 14027448465)) (node (lf 62129856700463) (lf 639585918575034376) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 151736094523416) (lf 3391869) (lf 1098993765584617522) (lf 151736094523416)) (node (lf 8389107771) (lf 7527046288075924013086) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571222) (lf 1157559254048997388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050661371822294) (lf 7453160222693544607756) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 120958896832669) (lf 9150287701274697891856) (lf 1126015363751723090) (lf 120958896832669)) (node (lf 1728707) (lf 8855220876281263800364) (lf 1728707) (lf 1728707)) (node (lf 14832853205) (lf 137449758998554) (lf 14832853205) (lf 14832853205)) (node (lf 140204578693311) (lf 1062927584632979470) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 9740061028098951421958) (lf 3424553) (lf 8707773012386257649686) (lf 9740061028098951421958)) (node (lf 59927477723173) (lf 9150296712871999160344) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082829) (lf 9372026953419035902006) (lf 114912724082829) (lf 114912724082829)) (node (lf 15369576617) (lf 137449758998598) (lf 15369576617) (lf 15369576617))) (node (node (lf 43432789811215) (lf 3277139) (lf 1098968476816916516) (lf 43432789811215)) (node (lf 65424633258007) (lf 9371720694350722990108) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410819158163) (lf 141303082745889) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577896691) (lf 738665108095582216) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044239291965446) (lf 878304192119652376) (lf 1098986069003124804) (lf 10256777044239291965446)) (node (lf 16980091037) (lf 9371729702649489375262) (lf 16980091037) (lf 16980091037)) (node (lf 16711885015) (lf 1062938032275816462) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979483) (lf 7748371178268217606156) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 999887088878010510) (lf 9371657637358869921808) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 7822338331541218279556) (lf 8043699245025388494892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054815) (lf 1157554857613033508) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 1107963581577969678) (lf 3195139) (lf 3195139)))) (node (node (node (lf 900812294652559497) (lf 3162419) (lf 1098968476816801818) (lf 900812294652559497)) (node (lf 1433647) (lf 7379508360984463310872) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 8043735281518988918842) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 141301337931858) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198828687) (lf 3178861) (lf 9002920925262728740900) (lf 113811198828687)) (node (lf 3825541145) (lf 7379535384781250838556) (lf 3825541145) (lf 3825541145)) (node (lf 5973385285) (lf 1062938031873163272) (lf 5973385285) (lf 5973385285)) (node (lf 139104664576213) (lf 1062924286098292744) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825410071) (lf 927848738104918074) (lf 1126007667170328644) (lf 3825410071)) (node (lf 12819292319) (lf 8043618172535514284062) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195851) (lf 82472029700118) (lf 67626341195851) (lf 67626341195851)) (node (lf 9372081034554964132026) (lf 882782500161093644) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1315079681447624741) (lf 7896026197850478526480) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 44535120453701) (lf 9372080991117006307372) (lf 44535120453701) (lf 44535120453701)) (node (lf 778321) (lf 111055640870945) (lf 778321) (lf 778321)) (node (lf 3211529) (lf 8707773007988211138574) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 1062931982679490582) (lf 1597573)) (node (lf 10920724719606218129416) (lf 9298140877041540218896) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 129206509478091) (lf 9297996781644673400884) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105561) (lf 945863684692525124) (lf 2105561) (lf 2105561))) (node (node (lf 42334217805837) (lf 3195205) (lf 115454224416794) (lf 42334217805837)) (node (lf 16174686383) (lf 8043744270026546003992) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 9298086866831360507980) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 1157562559563251828) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697043081) (lf 3424633) (lf 7382548530) (lf 114908697043081)) (node (lf 8254873627) (lf 9150566931048665137180) (lf 8254873627) (lf 8254873627)) (node (lf 65426781003847) (lf 882794047046451212) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 1062924286232985608) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404368998033204142090) (lf 6198808649475800924176) (lf 1126034055449444422) (lf 10404368998033204142090)) (node (lf 1548465) (lf 9372026940224896368670) (lf 1548465) (lf 1548465)) (node (lf 1126020867820241098) (lf 111061479538714) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872513899808129212) (lf 1107962482066833420) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 882787995034877974) (lf 4764852231)) (node (lf 3959791627) (lf 8855139800492854706200) (lf 3959791627) (lf 3959791627)) (node (lf 42336231399437) (lf 9298239976024551850036) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676933) (lf 115457378631750) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552966797) (lf 3244363) (lf 1108015258624950298) (lf 112711552966797)) (node (lf 64325524299813) (lf 9150296715071022415900) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948553) (lf 9372081013107238862932) (lf 16174948553) (lf 16174948553)) (node (lf 69826438094895) (lf 639585921259388936) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1237015) (lf 3506557) (lf 1108015258624950322) (lf 1237015)) (node (lf 4094009373) (lf 8855211861385427648542) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 88520215707662) (lf 1777753) (lf 1777753)) (node (lf 1144050111280234678) (lf 9224047653772882788364) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 17044242358287) (lf 6346391609265000529936) (lf 9224471044914414518380) (lf 17044242358287)) (node (lf 1459212463857270853) (lf 9371765739143089799212) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832804045) (lf 882795691481792545) (lf 14832804045) (lf 14832804045)) (node (lf 1153061708849987774) (lf 7231862345302922264590) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 92918464454789) (lf 3162411) (lf 9003074039953478221846) (lf 92918464454789)) (node (lf 130304007577765) (lf 6641602569237720039448) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629963) (lf 7896107285733515526202) (lf 130306960629963) (lf 130306960629963)) (node (lf 16711753897) (lf 1062960569982205985) (lf 16711753897) (lf 16711753897))) (node (node (lf 81604190059559036492267526) (lf 3391835) (lf 882795694300626980) (lf 81604190059559036492267526)) (node (lf 16577405111) (lf 7600842270470639566876) (lf 16577405111) (lf 16577405111)) (node (lf 133605361344659) (lf 1157502079175065608) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 909801896485797896) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985504407) (lf 1135014318682636312) (lf 8707773037675025088580) (lf 100615985504407)) (node (lf 4228341791) (lf 7600869293167915466782) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 1098966829294845966) (lf 14564368537) (lf 14564368537)) (node (lf 13946306041455445753914) (lf 882782497342373900) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 1318945) (lf 6862963493724590800912) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 9371864818334892130348) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070935) (lf 141298250924068) (lf 14967070935) (lf 14967070935)) (node (lf 3293443) (lf 8707745986390446866446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 106507) (lf 3309875) (lf 4698030106) (lf 106507)) (node (lf 11879702671) (lf 7379517368183718068248) (lf 11879702671) (lf 11879702671)) (node (lf 61028197556295) (lf 8855419042361449857082) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441600868428) (lf 1157560358258262098) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 927837191354318991) (lf 3285391) (lf 1062939679395774500) (lf 927837191354318991)) (node (lf 12416639145) (lf 7896044218846057807900) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771155) (lf 1098966828892192776) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028053) (lf 1125974681821003784) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84628054252200188107210760) (lf 1144046259834699888) (lf 1098989367538040902) (lf 84628054252200188107210760)) (node (lf 17114325151) (lf 9371783745845017919518) (lf 17114325151) (lf 17114325151)) (node (lf 50033349713947) (lf 88520753266710) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084845) (lf 1062926485121712140) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 99517413531813) (lf 7600896307069098344464) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101460473106039095304) (lf 8855274920576303972398) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 761889) (lf 129753177489458) (lf 761889) (lf 761889)) (node (lf 3293453) (lf 8707809036785230168078) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 106662426919044) (lf 3473689) (lf 738672805616582678) (lf 106662426919044)) (node (lf 12416524453) (lf 9372080975723843518480) (lf 12416524453) (lf 12416524453)) (node (lf 129207314800843) (lf 9298059832039456702516) (lf 129207314800843) (lf 129207314800843)) (node (lf 9445732885817342951584) (lf 141300398407748) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 86321394720907) (lf 3342661) (lf 135247849635866) (lf 86321394720907)) (node (lf 11879653521) (lf 6346391615862070296604) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 9298239989218691383372) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368015970476) (lf 630578716367486984) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7674638256168252850312) (lf 3539321) (lf 945866977925742642) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 9372080982320913285148) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804250415315) (lf 909815644810723340) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775538391) (lf 1125974681821495304) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1946378253) (lf 6862891436130552741904) (lf 9003074068540780544074) (lf 1946378253)) (node (lf 1515681) (lf 8043618178033072422952) (lf 1515681) (lf 1515681)) (node (lf 6241869901) (lf 129753177489434) (lf 6241869901) (lf 6241869901)) (node (lf 69827243663455) (lf 7231799294908138962958) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 13745036271623) (lf 3522847) (lf 909809593067552790) (lf 13745036271623)) (node (lf 163831125213194) (lf 6420178589958019465240) (lf 163831125213194) (lf 163831125213194)) (node (lf 51132458639373) (lf 9297996782744185028662) (lf 51132458639373) (lf 51132458639373)) (node (lf 15369543845) (lf 10805428294) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980976582794) (lf 3391821) (lf 137447141654554) (lf 7527046286980976582794)) (node (lf 103366442524836) (lf 7379454319987958022172) (lf 103366442524836) (lf 103366442524836)) (node (lf 50033618231379) (lf 9372081016405773746266) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946225) (lf 675614712641273864) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 30238247673863) (lf 3506559) (lf 137447141654578) (lf 30238247673863)) (node (lf 12685107373) (lf 6862972508620426952734) (lf 12685107373) (lf 12685107373)) (node (lf 5973401625) (lf 882794047180668942) (lf 5973401625) (lf 5973401625)) (node (lf 13872528070710125068344) (lf 76970511777804) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 52228882915343) (lf 7379409277394614468624) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 7822257251347178405932) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832738461) (lf 90170758578212) (lf 14832738461) (lf 14832738461)) (node (lf 1056889) (lf 9002749776382260445198) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92919001391241) (lf 3309867) (lf 9224470997635414523926) (lf 92919001391241)) (node (lf 130303739076749) (lf 7600833261072361553944) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 8043699252721969889338) (lf 114912724033677) (lf 114912724033677)) (node (lf 136354744303784) (lf 1098989367538040865) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 96216999387275) (lf 3342687) (lf 945846087204782116) (lf 96216999387275)) (node (lf 16577388695) (lf 7822230220953321111580) (lf 16577388695) (lf 16577388695)) (node (lf 8929206032956583854226) (lf 738678858701897736) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867093) (lf 1125974681820807176) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782210711) (lf 878296495940796446) (lf 945863681269973060) (lf 118209782210711)) (node (lf 4228243487) (lf 6863008537417445982238) (lf 4228243487) (lf 4228243487)) (node (lf 9150562459341049888920) (lf 88520752578582) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204713140459) (lf 1062926485121548300) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 270353) (lf 8043555114444149587984) (lf 270353) (lf 270353)) (node (lf 47833655336967) (lf 8855392013067104190508) (lf 47833655336967) (lf 47833655336967)) (node (lf 14967038159) (lf 1157560355171254308) (lf 14967038159) (lf 14967038159)) (node (lf 3416479) (lf 9224254820455253835790) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5033287691) (lf 3506487) (lf 7382384666) (lf 5033287691)) (node (lf 3288719401) (lf 8855274908481676066840) (lf 3288719401) (lf 3288719401)) (node (lf 61028197523471) (lf 9150666026733141884986) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873101) (lf 1157560360003092588) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 26939175854093) (lf 3408241) (lf 1125990074984284196) (lf 26939175854093)) (node (lf 16711622837) (lf 9297996768450533867548) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771141) (lf 639588115115261964) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461493) (lf 909801896486158344) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7969822190145161576584) (lf 6198790635077291409424) (lf 115456103563334) (lf 7969822190145161576584)) (node (lf 499769) (lf 8855355976573503766558) (lf 499769) (lf 499769)) (node (lf 104576584825608357357961242) (lf 1125988427595989014) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 1125976880844423180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 125906229502117) (lf 9371783738148436525072) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502109321) (lf 8043708253324154880046) (lf 119310502109321) (lf 119310502109321)) (node (lf 663585) (lf 134151224066098) (lf 663585) (lf 663585)) (node (lf 3260687) (lf 9003074035555431710734) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 11074117765) (lf 3293467) (lf 9002749780780306956310) (lf 11074117765)) (node (lf 1450153) (lf 6420169582758764707864) (lf 1450153) (lf 1450153)) (node (lf 8634004080183119200394) (lf 7896134304032744914996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990891) (lf 1126007669787672644) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 3260743) (lf 111058056986650) (lf 112710479093899)) (node (lf 168228903354419) (lf 6862900449926877265948) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965201) (lf 9298140911126400680014) (lf 7583965201) (lf 7583965201)) (node (lf 7584211023) (lf 630578722004631560) (lf 7584211023) (lf 7584211023))) (node (node (lf 3557007385) (lf 3277179) (lf 1107996566926999602) (lf 3557007385)) (node (lf 1548349) (lf 8043537107742221467678) (lf 1548349) (lf 1548349)) (node (lf 122609976631447) (lf 1157554856002420748) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775308983) (lf 639588120282644492) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069837) (lf 7822122127965194256400) (lf 1062964968163213394) (lf 51129237069837)) (node (lf 2105505) (lf 9372026945722454507560) (lf 2105505) (lf 2105505)) (node (lf 6241820701) (lf 134151224066074) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186097745982) (lf 9076473702282449567758) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 22541666230281) (lf 3260709) (lf 1098960780235685910) (lf 22541666230281)) (node (lf 3020201997) (lf 7526983234382605828120) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947084) (lf 9371864823832450269238) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712081637) (lf 135247849635873) (lf 16712081637) (lf 16712081637))) (node (node (lf 17043571204107) (lf 3359055) (lf 909817289648783396) (lf 17043571204107)) (node (lf 134153036538020) (lf 7527046286976412385308) (lf 134153036538020) (lf 134153036538020)) (node (lf 185823505596499) (lf 9372081032898448162936) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175177937) (lf 8707538817509052563464) (lf 16175177937) (lf 16175177937))) (node (node (lf 47832447049751) (lf 981891930814890000) (lf 909834881834991684) (lf 47832447049751)) (node (lf 12685058205) (lf 7822203200455068467230) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 141296774201358) (lf 5973286937) (lf 5973286937)) (node (lf 16712114393) (lf 1098955282677186572) (lf 16712114393) (lf 16712114393))) (node (node (lf 86441664369572614550798350) (lf 7895918111459421437968) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125908377247941) (lf 9297996777246626889772) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376087631) (lf 1157536165915082788) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 945833992576712718) (lf 2105593) (lf 2105593)))) (node (node (node (lf 756688309946753156) (lf 3506477) (lf 909817289648668698) (lf 756688309946753156)) (node (lf 1062946280693858444) (lf 7379481339386699038744) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306960629901) (lf 8043708259921224646714) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 1126010968322555978) (lf 15906726091) (lf 15906726091))) (node (node (lf 113811198713999) (lf 3473761) (lf 1107975676206039076) (lf 113811198713999)) (node (lf 8120639543) (lf 7379517370382741323804) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 88519813414920) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407239156768852) (lf 882780298319118344) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 963870386419859607) (lf 918841536971112478) (lf 9003074065242245660740) (lf 963870386419859607)) (node (lf 12819325103) (lf 7527109338470707314718) (lf 12819325103) (lf 12819325103)) (node (lf 67626206978123) (lf 882787994900373526) (lf 67626206978123) (lf 67626206978123)) (node (lf 138004481663163) (lf 1125976880844259340) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319057) (lf 6862999522521609830416) (lf 1319057) (lf 1319057)) (node (lf 5302181895) (lf 9298140892434703007788) (lf 5302181895) (lf 5302181895)) (node (lf 14966972575) (lf 4698030113) (lf 14966972575) (lf 14966972575)) (node (lf 3547567) (lf 78072708120590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 3375425) (lf 107756837699610) (lf 9597722763)) (node (lf 3288702993) (lf 7600959361861928157208) (lf 3288702993) (lf 3288702993)) (node (lf 122609439694991) (lf 9372062984415078187066) (lf 122609439694991) (lf 122609439694991)) (node (lf 130307900154029) (lf 135250735710318) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 82208726765350394861289480) (lf 3506545) (lf 945863679390810162) (lf 82208726765350394861289480)) (node (lf 4094124083) (lf 7822338307344378200092) (lf 4094124083) (lf 4094124083)) (node (lf 1098999269854716114) (lf 1157507577001721868) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298276040563618513076) (lf 1098953083654291464) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50029859676187) (lf 6862873421732043227152) (lf 129749754937414) (lf 50029859676187)) (node (lf 466977) (lf 9371873817837565493278) (lf 466977) (lf 466977)) (node (lf 138003542139091) (lf 10804936730) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 8707809035685718540300) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1026919682362613892) (lf 9150485859658302554128) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 972891882211803272) (lf 9372062977818008420398) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1827025) (lf 137449758998578) (lf 1827025) (lf 1827025)) (node (lf 3440913) (lf 1125977980356378638) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 17314168838) (lf 3277077) (lf 82468069916694) (lf 17314168838)) (node (lf 1491112) (lf 8043708236831480463376) (lf 1491112) (lf 1491112)) (node (lf 1486237360156401674) (lf 7896044232040197341236) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 2105565) (lf 909834887673495620) (lf 2105565) (lf 2105565))) (node (node (lf 24740957921293) (lf 3522881) (lf 1098986069003108378) (lf 24740957921293)) (node (lf 11879702701) (lf 9371864807339775852568) (lf 11879702701) (lf 11879702701)) (node (lf 122059751022734) (lf 9372026963314640552008) (lf 122059751022734) (lf 122059751022734)) (node (lf 139104127590605) (lf 1108019659557224564) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 97316511015049) (lf 3342709) (lf 111055641034802) (lf 97316511015049)) (node (lf 3959840795) (lf 8043735265026314502172) (lf 3959840795) (lf 3959840795)) (node (lf 65426915254355) (lf 1157515273583230988) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023543) (lf 9076707886164538376200) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 8043465042451602014224) (lf 135247849963590) (lf 50031738740763)) (node (lf 1564833) (lf 9298140884738121613342) (lf 1564833) (lf 1564833)) (node (lf 999920078253867210) (lf 10805100570) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9445872513900345131228) (lf 9076861010750892507148) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1543577607) (lf 3473693) (lf 82470754467862) (lf 1543577607)) (node (lf 12416524453) (lf 7600761203478323494936) (lf 12416524453) (lf 12416524453)) (node (lf 59928820162635) (lf 8855392017465150701620) (lf 59928820162635) (lf 59928820162635)) (node (lf 1876165) (lf 141300800766022) (lf 1876165) (lf 1876165))) (node (node (lf 112711552868493) (lf 3539273) (lf 1126015363751493658) (lf 112711552868493)) (node (lf 3557187621) (lf 7895918118056491204636) (lf 3557187621) (lf 3557187621)) (node (lf 14027432137) (lf 9372081009808703979598) (lf 14027432137) (lf 14027432137)) (node (lf 8523735119) (lf 7453124191697502322696) (lf 8523735119) (lf 8523735119))) (node (node (lf 151738242007064) (lf 3416479) (lf 1126015363751493682) (lf 151738242007064)) (node (lf 4094074925) (lf 7600833264370896437278) (lf 4094074925) (lf 4094074925)) (node (lf 1108004270019068054) (lf 1107974028415385612) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1144050661371822262) (lf 8707538819708075819020) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 990895282853224588) (lf 9297861653864642740240) (lf 1099008059236008044) (lf 990895282853224588)) (node (lf 1613893) (lf 9371729710346070769708) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 141304022384666) (lf 14832853197) (lf 14832853197)) (node (lf 1153061709118619838) (lf 78072707760142) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 9740205152083120300038) (lf 3457321) (lf 909809595483504662) (lf 9740205152083120300038)) (node (lf 59926403915789) (lf 9297870665461944008728) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849541) (lf 9372062982216054931510) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712081609) (lf 137447611514950) (lf 16712081609) (lf 16712081609))) (node (node (lf 43433863553039) (lf 3293523) (lf 1125990074983792676) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 6862972507520915324956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133604958691475) (lf 134151224172660) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846332147) (lf 74770146344968) (lf 16846332147) (lf 16846332147))) (node (node (lf 87421443301523) (lf 918841536568459288) (lf 1107993268392083524) (lf 87421443301523)) (node (lf 9298010295745849426076) (lf 6715425577628246376478) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384921) (lf 1062927586042937358) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979451) (lf 8707601870102859120652) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 999903581619609750) (lf 7822176171160722800656) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8412634141899923931268) (lf 8855355984270085161004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6375989279) (lf 90167335747617) (lf 6375989279) (lf 6375989279)) (node (lf 3227907) (lf 1125977980355887118) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1138699) (lf 3195187) (lf 1107975676205760538) (lf 1138699)) (node (lf 7449600047) (lf 7822230218754297856024) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 8855392020763685584954) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 1098993768604794962) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783713206245908618) (lf 3244397) (lf 8707809048879858073636) (lf 783713206245908618)) (node (lf 8120639529) (lf 7527109337371195686940) (lf 8120639529) (lf 8120639529)) (node (lf 64327672045637) (lf 1157554855733985288) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576181) (lf 74774173073416) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5972893719) (lf 981891933633462330) (lf 945866977925742662) (lf 5972893719)) (node (lf 17114325175) (lf 8855274911780210950174) (lf 17114325175) (lf 17114325175)) (node (lf 52232909840411) (lf 909809593067249686) (lf 52232909840411) (lf 52232909840411)) (node (lf 9298289549712696230074) (lf 9002893890470824935436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 160531650773029) (lf 9371765723749927010320) (lf 160531650773029) (lf 160531650773029)) (node (lf 48933166964805) (lf 7379508373079091216430) (lf 48933166964805) (lf 48933166964805)) (node (lf 778273) (lf 111061479538738) (lf 778273) (lf 778273)) (node (lf 3178765) (lf 909805197436993550) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3277079) (lf 82470754271254) (lf 1204363)) (node (lf 1333096279248805896) (lf 9371927853336512643088) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 113813212455051) (lf 9371783757939645825076) (lf 113813212455051) (lf 113813212455051)) (node (lf 1777825) (lf 1062957275004371012) (lf 1777825) (lf 1777825))) (node (node (lf 9887652997286160605194) (lf 3227973) (lf 129749620408346) (lf 9887652997286160605194)) (node (lf 11879686313) (lf 9372026936926361485336) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 9371873843126332932172) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 1126035157578367094) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114910844559501) (lf 3449251) (lf 134148203790386) (lf 114910844559501)) (node (lf 94905178124558541550665754) (lf 9298140883638609985564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 47834326425623) (lf 76970511835148) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440148023) (lf 9003074032256896827400) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10404369013426366930954) (lf 6346382602065745772560) (lf 1126035154961088582) (lf 10404369013426366930954)) (node (lf 1548449) (lf 9372080983420424912926) (lf 1548449) (lf 1548449)) (node (lf 1126021967331868874) (lf 115459526115354) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445872510601273245884) (lf 1125976880844750860) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764917767) (lf 3440927) (lf 8707745990788493377558) (lf 4764917767)) (node (lf 1342104577880981514) (lf 9297861658262689251352) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 59929625469003) (lf 9372026952319524274228) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906676901) (lf 141301337702470) (lf 15906676901) (lf 15906676901))) (node (node (lf 6346382602072256233604) (lf 3260747) (lf 1126029657402867738) (lf 6346382602072256233604)) (node (lf 7852171301) (lf 9297870667660967264284) (lf 7852171301) (lf 7852171301)) (node (lf 14027399313) (lf 9372026971011221946454) (lf 14027399313) (lf 14027399313)) (node (lf 13503584177088541343790) (lf 9002650693891923230728) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 17044108140551) (lf 3539325) (lf 1126029657402867762) (lf 17044108140551)) (node (lf 8389107757) (lf 9297933719155262193694) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 738668406630522894) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 738667307118837772) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870935) (lf 6420178585559972954128) (lf 9224480052113669275756) (lf 34636696870935)) (node (lf 178125984563269) (lf 7379535393577343860780) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353237) (lf 882795697723179044) (lf 16980353237) (lf 16980353237)) (node (lf 2105473) (lf 738668408912248846) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110510650499205) (lf 3195179) (lf 1098960780236013590) (lf 110510650499205)) (node (lf 130304007577741) (lf 6862963498122637312024) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 8043681238323460374586) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355549839560) (lf 1062960573539254346) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 81605370723237347941498886) (lf 3539291) (lf 9002893903664964468772) (lf 81605370723237347941498886)) (node (lf 12819292311) (lf 8043564128240474112028) (lf 12819292311) (lf 12819292311)) (node (lf 8929206034056162730178) (lf 725157614459142152) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 945830694041632776) (lf 16846315731) (lf 16846315731))) (node (node (lf 118208171548823) (lf 878288799225069596) (lf 909834884250943556) (lf 118208171548823)) (node (lf 8523341883) (lf 7822230222052832739358) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 1107974028549603342) (lf 16711885001) (lf 16711885001)) (node (lf 1702428837122097210) (lf 76970511974412) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 270367) (lf 7527046280379342618640) (lf 270367) (lf 270367)) (node (lf 5302198343) (lf 8855364991469339918380) (lf 5302198343) (lf 5302198343)) (node (lf 14967070927) (lf 1098968479837356068) (lf 14967070927) (lf 14967070927)) (node (lf 3318163) (lf 882783599672721422) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033271307) (lf 3326259) (lf 111055640870938) (lf 5033271307)) (node (lf 12819226767) (lf 9371765728147973521432) (lf 12819226767) (lf 12819226767)) (node (lf 43435743043599) (lf 9150566947541339553850) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639378441600868396) (lf 1157562557281550418) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 927837191354310794) (lf 3309935) (lf 9003074047650059616292) (lf 927837191354310794)) (node (lf 12416639129) (lf 8043618171436002656284) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 1157559253780561928) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028021) (lf 882780298453483528) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119307280507017) (lf 1144052856904466556) (lf 1107996566926999622) (lf 119307280507017)) (node (lf 516153) (lf 8043681222930297585694) (lf 516153) (lf 516153)) (node (lf 67626072694811) (lf 141297311399958) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084797) (lf 76973196492812) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 95119098552453) (lf 7822257235954015617040) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101460473106039078920) (lf 9297996778346138517550) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1056857) (lf 141303082745906) (lf 1056857) (lf 1056857)) (node (lf 3326221) (lf 945833994456023054) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 9463472261) (lf 3490073) (lf 738672806958759958) (lf 9463472261)) (node (lf 11342749833) (lf 5829873772398985314328) (lf 11342749833) (lf 11342749833)) (node (lf 129207314768011) (lf 7822338320538517733428) (lf 129207314768011) (lf 129207314768011)) (node (lf 1925349) (lf 1098986072023400516) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3162439) (lf 137447141326874) (lf 95117487743115)) (node (lf 16174686377) (lf 6420178592157042720796) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 9372026965513663807564) (lf 5436448785) (lf 5436448785)) (node (lf 9298226494919463764140) (lf 630578717978099720) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7674638256168252833928) (lf 3187075) (lf 1062960569982206002) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 6420223629252828135454) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748119) (lf 945844441829752844) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775538359) (lf 9224479997138087886856) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 4093878299) (lf 7379400270195359711248) (lf 1098989367538335818) (lf 4093878299)) (node (lf 2105529) (lf 9371783751342576058408) (lf 2105529) (lf 2105529)) (node (lf 8389369947) (lf 141303082745882) (lf 8389369947) (lf 8389369947)) (node (lf 69827243663423) (lf 675618014128947214) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 22541129293831) (lf 3178789) (lf 945838390623387670) (lf 22541129293831)) (node (lf 163831125229578) (lf 6641539518842936737816) (lf 163831125229578) (lf 163831125229578)) (node (lf 59928551661581) (lf 9371783759039157452854) (lf 59928551661581) (lf 59928551661581)) (node (lf 974959) (lf 17247879238) (lf 974959) (lf 974959))) (node (node (lf 7527046286980775231620) (lf 3457357) (lf 1126035154961088538) (lf 7527046286980775231620)) (node (lf 1098981675520925860) (lf 8043537106642709839900) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1522266157846528083) (lf 9298276037806919712880) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 111225898279995991998988336) (lf 675614714251886600) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47832447000599) (lf 3539327) (lf 1108019656671526962) (lf 47832447000599)) (node (lf 12685107357) (lf 7379481342685233922078) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 1157532865903755278) (lf 8120901717) (lf 8120901717)) (node (lf 16712130805) (lf 945832893064888332) (lf 16712130805) (lf 16712130805))) (node (node (lf 52231030431771) (lf 7526983229984559317008) (lf 52231030431771) (lf 52231030431771)) (node (lf 125907840344261) (lf 8043618180232095678508) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353181) (lf 90168611094564) (lf 16980353181) (lf 16980353181)) (node (lf 1056881) (lf 882783596854001678) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110511187435657) (lf 3326251) (lf 90163309215770) (lf 110511187435657)) (node (lf 130304812884109) (lf 7895981166252251250712) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 8855355991966666555450) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355549610152) (lf 1098989370558283850) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 113809185431691) (lf 3375457) (lf 1062939679261245476) (lf 113809185431691)) (node (lf 1107989974287310998) (lf 8043591149838238384156) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8929206034056095482002) (lf 88519813251080) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867061) (lf 738665110377365512) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 819742003801809042) (lf 878297595452440606) (lf 9002956971651933814852) (lf 819742003801809042)) (node (lf 8523341871) (lf 8043600158137004769310) (lf 8523341871) (lf 8523341871)) (node (lf 1794139) (lf 738672804677034006) (lf 1794139) (lf 1794139)) (node (lf 139105067229403) (lf 76973196328972) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1319071) (lf 9297933711458680799248) (lf 1319071) (lf 1319071)) (node (lf 4899528711) (lf 9150539918246993887276) (lf 4899528711) (lf 4899528711)) (node (lf 17114587351) (lf 1125990077601628196) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 909805195021041678) (lf 3449251) (lf 3449251)))) (node (node (node (lf 221195) (lf 3522871) (lf 134148203626522) (lf 221195)) (node (lf 3288719377) (lf 9297996766251510611992) (lf 3288719377) (lf 3288719377)) (node (lf 61029271330831) (lf 9298239979323086733370) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507057873069) (lf 1126029660020228204) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361898509) (lf 3441009) (lf 9076897052742051069988) (lf 44531361898509)) (node (lf 12416524441) (lf 9371783744745506291740) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206597) (lf 725157614727577612) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 945830694041993224) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972878685320454280) (lf 6346364587667236257808) (lf 1098993765584617542) (lf 972878685320454280)) (node (lf 499761) (lf 8043708244528061857822) (lf 499761) (lf 499761)) (node (lf 104576584825608357357895706) (lf 1157562553255018518) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 7748542315054057996300) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 810742502202318980) (lf 7822320286348798918672) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13490495625) (lf 9298086850338686091310) (lf 13490495625) (lf 13490495625)) (node (lf 106390194915959185433296928) (lf 141303619682354) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293455) (lf 9076861011850404134926) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 13221601413) (lf 3326235) (lf 882787994900512790) (lf 13221601413)) (node (lf 12416524425) (lf 6641530511643681980440) (lf 12416524425) (lf 12416524425)) (node (lf 8634058123378647646346) (lf 9298086853637220974644) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925315) (lf 1157562556342026308) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835723) (lf 3342663) (lf 1098989367538040858) (lf 112711552835723)) (node (lf 168229171789875) (lf 7379409283991684235292) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448525) (lf 9371927887421373104206) (lf 14027448525) (lf 14027448525)) (node (lf 7584210991) (lf 5534662808028219293704) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704491033) (lf 3309947) (lf 1126010965704917042) (lf 5704491033)) (node (lf 4094124085) (lf 6420241643651337650206) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164759) (lf 88520082178060) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421719) (lf 675616911664529420) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 85837127663781805736280076) (lf 7895909104260166680592) (lf 9003074072938827055186) (lf 85837127663781805736280076)) (node (lf 9445588753034933305504) (lf 9372080988917983051816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369933) (lf 141303619682330) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711701987074490430) (lf 78068681228302) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 1107967979624644630) (lf 40133852274697)) (node (lf 7315234853) (lf 7600770210677578252312) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114897932) (lf 9371873831031705026614) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175112393) (lf 135250735710278) (lf 16175112393) (lf 16175112393))) (node (node (lf 17043571204103) (lf 3539279) (lf 945846087204618276) (lf 17043571204103)) (node (lf 1098981675520925860) (lf 7822194192156302082076) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 120410953392339) (lf 88519813898248) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175177905) (lf 675614718278418440) (lf 16175177905) (lf 16175177905))) (node (node (lf 47832446984199) (lf 878287699444989976) (lf 945863679390826564) (lf 47832446984199)) (node (lf 16980091061) (lf 8043564129339985739806) (lf 16980091061) (lf 16980091061)) (node (lf 8120901657) (lf 909815644944941070) (lf 8120901657) (lf 8120901657)) (node (lf 16712114361) (lf 1125976880844062732) (lf 16712114361) (lf 16712114361))) (node (node (lf 86441664369572614550765582) (lf 8043492064049366286352) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111747289221) (lf 9371783753541599313964) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604059) (lf 1157540563961659428) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 1062927584633176078) (lf 2105585) (lf 2105585)))) (node (node (node (lf 900803498022609028) (lf 3359023) (lf 945846087204503578) (lf 900803498022609028)) (node (lf 1062952877965025420) (lf 7600842268271616311320) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707854109071898132676) (lf 8855364999165921312826) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250187) (lf 1062964968028782625) (lf 16846250187) (lf 16846250187))) (node (node (lf 96217938911371) (lf 3490145) (lf 1125990074983956516) (lf 96217938911371)) (node (lf 3825639465) (lf 7896026204447548293148) (lf 3825639465) (lf 3825639465)) (node (lf 5704933445) (lf 74775448305672) (lf 5704933445) (lf 5704933445)) (node (lf 1675407239156768820) (lf 74771488718856) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 963870386419851410) (lf 954870333990141982) (lf 9224434994127162933316) (lf 963870386419851410)) (node (lf 12819325087) (lf 7600896314765679738910) (lf 12819325087) (lf 12819325087)) (node (lf 51133398212635) (lf 882794047717539862) (lf 51133398212635) (lf 51133398212635)) (node (lf 9372081034555501134042) (lf 882782497476739084) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1351717) (lf 7379508356586416799760) (lf 1351717) (lf 1351717)) (node (lf 5839052807) (lf 9298239971626505338924) (lf 5839052807) (lf 5839052807)) (node (lf 17114587295) (lf 10805100594) (lf 17114587295) (lf 17114587295)) (node (lf 3358983) (lf 1098956382189174798) (lf 3358983) (lf 3358983)))) (node (node (node (lf 13624254603) (lf 3408193) (lf 909834881834975258) (lf 13624254603)) (node (lf 7583703085) (lf 7822320290746845429784) (lf 7583703085) (lf 7583703085)) (node (lf 122059751022794) (lf 9372080998813587701818) (lf 122059751022794) (lf 122059751022794)) (node (lf 139104396091621) (lf 141303753916526) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 82209907429036952849072140) (lf 3539313) (lf 1062957271447273522) (lf 82209907429036952849072140)) (node (lf 4094124059) (lf 8043699236229295472668) (lf 4094124059) (lf 4094124059)) (node (lf 1098997070630109380) (lf 76968028749836) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9298276040563618382004) (lf 1107960283043250184) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 32437539397643) (lf 7379382255796850196496) (lf 1099008059235991622) (lf 32437539397643)) (node (lf 401441) (lf 8043735266125826129950) (lf 401441) (lf 401441)) (node (lf 138003542139083) (lf 17247387674) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 945832894944395276) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1026919682631049348) (lf 9298059812248247402512) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663051) (lf 9372080992216517935150) (lf 1663051) (lf 1663051)) (node (lf 2105567) (lf 141304022384690) (lf 2105567) (lf 2105567)) (node (lf 3457297) (lf 9076897040647423164430) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1138821) (lf 3293461) (lf 909809593067192342) (lf 1138821)) (node (lf 1491118) (lf 8043735258429244735504) (lf 1491118) (lf 1491118)) (node (lf 1486237360290619402) (lf 8043618184630142189620) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1810593) (lf 1157536168062566468) (lf 1810593) (lf 1810593))) (node (node (lf 42333143965709) (lf 3547567) (lf 1126007667169984538) (lf 42333143965709)) (node (lf 11879702697) (lf 7896134288639582126104) (lf 11879702697) (lf 11879702697)) (node (lf 122059683872910) (lf 9372081006510169096264) (lf 122059683872910) (lf 122059683872910)) (node (lf 139104127590573) (lf 1157560360539963508) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059465) (lf 3252619) (lf 115454224416818) (lf 114908697059465)) (node (lf 8254873651) (lf 8043744272225569259548) (lf 8254873651) (lf 8254873651)) (node (lf 48934106587159) (lf 88520081686540) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 945830695921139720) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738707979) (lf 9297843639466133225488) (lf 137447141654598) (lf 50031738707979)) (node (lf 2105535) (lf 9371927861033094037534) (lf 2105535) (lf 2105535)) (node (lf 1126021967399051474) (lf 8657616922) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445872513900345131196) (lf 9224434963340837355532) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 1098960780235522070) (lf 4764803079)) (node (lf 11342749833) (lf 7895909108658213191704) (lf 11342749833) (lf 11342749833)) (node (lf 51132458688581) (lf 9150539922645040398388) (lf 51132458688581) (lf 51132458688581)) (node (lf 1876133) (lf 115454224416801) (lf 1876133) (lf 1876133))) (node (node (lf 95118293049477) (lf 3162443) (lf 129749754937370) (lf 95118293049477)) (node (lf 64324987412517) (lf 8043492070646436053020) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 9298239993616737894484) (lf 16174948557) (lf 16174948557)) (node (lf 8523735087) (lf 7748272096877392019464) (lf 8523735087) (lf 8523735087))) (node (node (lf 151738242203672) (lf 3441021) (lf 129749754937394) (lf 151738242203672)) (node (lf 4094074909) (lf 7895981169550786134046) (lf 4094074909) (lf 4094074909)) (node (lf 1108007568621101206) (lf 1125988426924900364) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1117028513516011702) (lf 675616917301673996) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 990895282853224588) (lf 9371648630159615164432) (lf 1108015258624966764) (lf 990895282853224588)) (node (lf 46734412161093) (lf 6862999537914772619308) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353243) (lf 90163309215777) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099733975230) (lf 1107963581577773070) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740205152083657170950) (lf 3506473) (lf 945838392502534166) (lf 9740205152083657170950)) (node (lf 90673421238059478307602444) (lf 7379454317788934766616) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871749) (lf 9372080996614564446262) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712081577) (lf 141304022384710) (lf 16712081577) (lf 16712081577))) (node (node (lf 43432789794823) (lf 3342675) (lf 882795691616272420) (lf 43432789794823)) (node (lf 11437512784544570728470) (lf 7379481341585722294300) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 133605361377491) (lf 137449759055994) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 882780298318921736) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 927848735823216664) (lf 1126007667170000964) (lf 100615582834835)) (node (lf 4228341815) (lf 6862999530218191224862) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 88520216395790) (lf 14564368585) (lf 14564368585)) (node (lf 68727731871803) (lf 738667312084975628) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 999903581619609742) (lf 6420241635954756255760) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8412670170696942895236) (lf 9150503889449974857772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523603999) (lf 90170758905892) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 882783596988366862) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006739467) (lf 3227955) (lf 1125990074983677978) (lf 1006739467)) (node (lf 7449468943) (lf 7896017195049270280216) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806795) (lf 9298113878533520130106) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722466349) (lf 1157559258746617938) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927828394321764490) (lf 3309933) (lf 945846089083928612) (lf 927828394321764490)) (node (lf 8120639513) (lf 7600896313666168111132) (lf 8120639513) (lf 8120639513)) (node (lf 7852433477) (lf 88519813742600) (lf 7852433477) (lf 7852433477)) (node (lf 134706483601589) (lf 1098953083654127624) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5972893705) (lf 954875284275494988) (lf 1062960569982206022) (lf 5972893705)) (node (lf 12819226783) (lf 9150422816960100646942) (lf 12819226783) (lf 12819226783)) (node (lf 67626341195803) (lf 1062931982679547926) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372076526007534436538) (lf 909804095509413900) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 160532187643941) (lf 7379535378184181071888) (lf 160532187643941) (lf 160532187643941)) (node (lf 40136939708425) (lf 7600896323561772761134) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 115459526115378) (lf 761945) (lf 761945)) (node (lf 3244301) (lf 9002920913168100835342) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597579) (lf 3408153) (lf 1098960780235325462) (lf 1597579)) (node (lf 10920724719606218129416) (lf 9372026932528314974224) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 129207314784459) (lf 7600959377255090946100) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105553) (lf 1157554859760517188) (lf 2105553) (lf 2105553))) (node (node (lf 9887797121270329483274) (lf 3260741) (lf 7382548506) (lf 9887797121270329483274)) (node (lf 11879686289) (lf 9372080980121890029592) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 9371927886321861476428) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368016167084) (lf 1157562559697469558) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7674566190327676371080) (lf 3473785) (lf 135247849635890) (lf 7674566190327676371080)) (node (lf 12752224443) (lf 9371927859933582409756) (lf 12752224443) (lf 12752224443)) (node (lf 65426781003799) (lf 88520081850380) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523800663) (lf 1098953083654619144) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404369013426501148682) (lf 6420169578360718196752) (lf 945866979804856394) (lf 10404369013426501148682)) (node (lf 2105533) (lf 7379508369780556333096) (lf 2105533) (lf 2105533)) (node (lf 1810525) (lf 141301337702426) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 9224479999337111142412) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9666409158693288476679) (lf 3473695) (lf 882787997719232534) (lf 9666409158693288476679)) (node (lf 163831125229612) (lf 9371648634557661675544) (lf 163831125229612) (lf 163831125229612)) (node (lf 59928551710733) (lf 9372080995515052818484) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443547845) (lf 129753177489478) (lf 16443547845) (lf 16443547845))) (node (node (lf 7526974222789667537028) (lf 3293515) (lf 134148204118042) (lf 7526974222789667537028)) (node (lf 134702591025317) (lf 9371657643955939688476) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948497) (lf 9372081014206750490710) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 9076437670186895654920) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 3359103) (lf 134148204118066) (lf 30238650343447)) (node (lf 8389107741) (lf 9371720695450234617886) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 738678859104550926) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950812216) (lf 76969169600524) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915351) (lf 6641539514444890226704) (lf 1108019656671527022) (lf 52228882915351)) (node (lf 178126521434181) (lf 7527109346167288709164) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832803997) (lf 1157532867380150308) (lf 14832803997) (lf 14832803997)) (node (lf 1056895) (lf 7748371179367729233934) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92919001325701) (lf 3244331) (lf 1107967979624972310) (lf 92919001325701)) (node (lf 103915460010125) (lf 7379472332187444281368) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 8855337977568157040698) (lf 130305886871693) (lf 130305886871693)) (node (lf 136355549839528) (lf 111061479833674) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 81605370723245044522893318) (lf 3162463) (lf 9076680879959936892964) (lf 81605370723245044522893318)) (node (lf 16577454263) (lf 6862999529118679597084) (lf 16577454263) (lf 16577454263)) (node (lf 8043744303020015894674) (lf 725162012505718792) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1126035163149394130) (lf 74774172876808) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 118209782161559) (lf 878304192388087836) (lf 9224281871739832057924) (lf 118209782161559)) (node (lf 4228309039) (lf 7896017198347805163550) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 1125988427059118094) (lf 14564270233) (lf 14564270233)) (node (lf 1702429936633724986) (lf 909804095509250060) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 270365) (lf 7600833256674315042832) (lf 270365) (lf 270365)) (node (lf 43435608825863) (lf 9298086849239174463532) (lf 43435608825863) (lf 43435608825863)) (node (lf 17114587355) (lf 1157559255659610148) (lf 17114587355) (lf 17114587355)) (node (lf 3326211) (lf 9002893891570336563214) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1812062219) (lf 3359031) (lf 115454224252954) (lf 1812062219)) (node (lf 104465417232526) (lf 7379535382582227583000) (lf 104465417232526) (lf 104465417232526)) (node (lf 61029271330891) (lf 9298140900131284402234) (lf 61029271330891) (lf 61029271330891)) (node (lf 1639371844329504812) (lf 141303082762348) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1187857) (lf 3342703) (lf 1098968476817408036) (lf 1187857)) (node (lf 16711622839) (lf 8855274910680699322396) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 1107974028146950152) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641074869) (lf 7453367386077380771848) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 828750302635278472) (lf 5756068777307456864272) (lf 1126010965704917062) (lf 828750302635278472)) (node (lf 516145) (lf 7600977379558972555294) (lf 516145) (lf 516145)) (node (lf 67626072629275) (lf 1098966829831716886) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329366109) (lf 1098955282677547020) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99517145063557) (lf 8043618164838932889616) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027399365) (lf 9371783754641110941742) (lf 14027399365) (lf 14027399365)) (node (lf 729121) (lf 10805428274) (lf 729121) (lf 729121)) (node (lf 3211535) (lf 9002956941965119864846) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 11074084997) (lf 3244315) (lf 8707601875600417259542) (lf 11074084997)) (node (lf 1384613) (lf 6198808653873847435288) (lf 1384613) (lf 1384613)) (node (lf 8634058124478226456770) (lf 9371864822732938641460) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990885) (lf 1157559257807093828) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 3211591) (lf 945866977925742618) (lf 112709673787531)) (node (lf 16174686353) (lf 6641539521041959993372) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 9372062994310682837068) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007367613317292) (lf 630578719320277000) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161207443) (lf 3219847) (lf 111058056986674) (lf 14161207443)) (node (lf 16778756283) (lf 6862945487022662680606) (lf 16778756283) (lf 16778756283)) (node (lf 135804250415255) (lf 1157540562351046668) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672215) (lf 639588114645499916) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 6241361947) (lf 7526974222785304559632) (lf 1107996566927294538) (lf 6241361947)) (node (lf 1450145) (lf 7822320299542938452008) (lf 1450145) (lf 1450145)) (node (lf 6241869853) (lf 10805428250) (lf 6241869853) (lf 6241869853)) (node (lf 69826975227999) (lf 8707538820807587446798) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 40133315338247) (lf 3195173) (lf 1062931982679851030) (lf 40133315338247)) (node (lf 1417261) (lf 6862900447727854010392) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 9371846809433940754486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909383) (lf 134151224066118) (lf 909383) (lf 909383))) (node (node (lf 7527046286980976582788) (lf 3490125) (lf 882795691481907236) (lf 7527046286980976582788)) (node (lf 134153036562613) (lf 6641602571436743295004) (lf 134153036562613) (lf 134153036562613)) (node (lf 185823237144659) (lf 9372063014101892137072) (lf 185823237144659) (lf 185823237144659)) (node (lf 13577380161132323012656) (lf 7231799291609604079624) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 30238650327047) (lf 878285499884830736) (lf 1126034055449444402) (lf 30238650327047)) (node (lf 16980091067) (lf 7527055295275178770462) (lf 16980091067) (lf 16980091067)) (node (lf 5973385241) (lf 78070023462926) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554777) (lf 1062926485121351692) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86440483642843358226989070) (lf 7600770206279531741200) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 112713432342661) (lf 8855274919476792344620) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826911) (lf 141298250596388) (lf 1826911) (lf 1826911)) (node (lf 2105599) (lf 78070023602190) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261177481) (lf 3391789) (lf 882795691481792538) (lf 110512261177481)) (node (lf 846773498580074636) (lf 8043555118842196099096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 9298077849736501100602) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117024664285675688) (lf 1107996569813041226) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 96217938927759) (lf 3408225) (lf 90167336026148) (lf 96217938927759)) (node (lf 3825655861) (lf 9297969746852769595420) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 882794046778015752) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 738665113061720072) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 963857191877664914) (lf 878304192522305566) (lf 9224317900536851087428) (lf 963857191877664914)) (node (lf 8523341855) (lf 9371765731446508404766) (lf 8523341855) (lf 8523341855)) (node (lf 51133398278219) (lf 738678859641421846) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067163867) (lf 1098955282677383180) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1319069) (lf 9371720687753653223440) (lf 1319069) (lf 1319069)) (node (lf 5839118407) (lf 9298113870836938735660) (lf 5839118407) (lf 5839118407)) (node (lf 14967038111) (lf 1157562554194542628) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 945833992576876558) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033385995) (lf 3359035) (lf 135247849472026) (lf 5033385995)) (node (lf 7583703087) (lf 9371783742546483036184) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929432590) (lf 9372026955618059157562) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639757) (lf 1157562559026380908) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854089) (lf 3457393) (lf 107756837699634) (lf 26939175854089)) (node (lf 16711622809) (lf 7600959364060951412764) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834406084) (lf 675616912134291468) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705544077493) (lf 1062924286098456584) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 17044376608779) (lf 6420151563962208682000) (lf 1108000964973576262) (lf 17044376608779)) (node (lf 499745) (lf 8855364983772758523934) (lf 499745) (lf 499745)) (node (lf 104576584816600607743361050) (lf 90162369667098) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 114852675792889672658288700) (lf 8707773006888699510796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1026919682631073957) (lf 7896107262643771342864) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14027399305) (lf 9371873826633658515502) (lf 14027399305) (lf 14027399305)) (node (lf 1827037) (lf 135250735710258) (lf 1827037) (lf 1827037)) (node (lf 3375377) (lf 1098956382189502478) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 13221798021) (lf 3375389) (lf 82468070113302) (lf 13221798021)) (node (lf 1515689) (lf 6862891440528599253016) (lf 1515689) (lf 1515689)) (node (lf 8634058124478159274122) (lf 9371873829932193398836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 133056612303042) (lf 111055641034785) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 112709673787525) (lf 3424585) (lf 1062964968028782618) (lf 112709673787525)) (node (lf 168229171806259) (lf 7526983236581629083676) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448521) (lf 9298239990318203011150) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574799) (lf 639585917232857096) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5704687641) (lf 3342715) (lf 1062964968028782642) (lf 5704687641)) (node (lf 4094124077) (lf 6862963501421172195358) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568621101266) (lf 141296640311308) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 135805995245751) (lf 675616913275142156) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 103364831715468) (lf 8043483056850111528976) (lf 1098993765584846930) (lf 103364831715468)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 135250735710234) (lf 6241755165) (lf 6241755165)) (node (lf 140204578889951) (lf 882783596853805070) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 40134926016521) (lf 3326245) (lf 1125982378402562070) (lf 40134926016521)) (node (lf 7315365933) (lf 7822131139562495524888) (lf 7315365933) (lf 7315365933)) (node (lf 114912724082885) (lf 9371900852629469298742) (lf 114912724082885) (lf 114912724082885)) (node (lf 16711983305) (lf 141303753916486) (lf 16711983305) (lf 16711983305))) (node (node (lf 25839664226311) (lf 3162451) (lf 1062939679261081636) (lf 25839664226311)) (node (lf 1499191) (lf 8043555121041219354652) (lf 1499191) (lf 1499191)) (node (lf 118211795902611) (lf 88520082333708) (lf 118211795902611) (lf 118211795902611)) (node (lf 16174948529) (lf 9002686722688942260232) (lf 16174948529) (lf 16174948529))) (node (node (lf 10256632915856673923078) (lf 878296495538143256) (lf 1062957271447289924) (lf 10256632915856673923078)) (node (lf 12684992669) (lf 8855220868584682405918) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 945844441963970574) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812229816) (lf 738667308058443788) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 122606218043535) (lf 8855148803294062952464) (lf 122606218043535) (lf 122606218043535)) (node (lf 125907840311429) (lf 8043681230626878980140) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376087583) (lf 1062939679260966945) (lf 6376087583) (lf 6376087583)) (node (lf 3162371) (lf 78072707956750) (lf 3162371) (lf 3162371)))) (node (node (node (lf 900812294115631236) (lf 3408175) (lf 1062939679260966938) (lf 900812294115631236)) (node (lf 1062952877763625100) (lf 6715425574329711493144) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117504253868195217548) (lf 9298086856935755857978) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 137454793089226) (lf 1157554860700041298) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 113810124955787) (lf 3514795) (lf 8707773020082839044132) (lf 113810124955787)) (node (lf 3825639449) (lf 8043600157037493141532) (lf 3825639449) (lf 3825639449)) (node (lf 7852433491) (lf 909815644542287880) (lf 7852433491) (lf 7852433491)) (node (lf 1675405039931916340) (lf 909801896485994504) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1253401) (lf 1080971123556745246) (lf 1098986069003452484) (lf 1253401)) (node (lf 17114325179) (lf 7822257243650597011486) (lf 17114325179) (lf 17114325179)) (node (lf 67626206978075) (lf 82468069974038) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034555501134010) (lf 7748515293456293724172) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 29140078370853) (lf 7822230214356251344912) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664488512367419398) (lf 9372026947921477763116) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 778333) (lf 8657616946) (lf 778333) (lf 778333)) (node (lf 3383707) (lf 1107963581578133518) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624270987) (lf 3440961) (lf 945863679390810138) (lf 13624270987)) (node (lf 3288670225) (lf 7896107267041817853976) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378728590) (lf 9298086864632337252424) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104396091597) (lf 137447141654561) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82209907429036952849072136) (lf 3178869) (lf 107759522054194) (lf 82209907429036952849072136)) (node (lf 67624059232283) (lf 9371864809538799108124) (lf 67624059232283) (lf 67624059232283)) (node (lf 1098999269653364932) (lf 88520081489932) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150688575524852891828) (lf 1125974681821167624) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 50031738724379) (lf 7526956208386795044880) (lf 1108015258624950342) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 8043744273325080887326) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066955) (lf 107756703195162) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067180221) (lf 9002956940865608237068) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282355881) (lf 7600977371862391160848) (lf 12282355881) (lf 12282355881)) (node (lf 50033081294923) (lf 7896026217641687826484) (lf 50033081294923) (lf 50033081294923)) (node (lf 1826977) (lf 107762944622660) (lf 1826977) (lf 1826977)) (node (lf 3490065) (lf 738672804676976662) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1204357) (lf 3326229) (lf 945838390623027222) (lf 1204357)) (node (lf 1384489) (lf 8855419019271705673744) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 8855274923874838855732) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777873) (lf 945863679390810145) (lf 1777873) (lf 1777873))) (node (node (lf 42334217707533) (lf 3178821) (lf 111055641034778) (lf 42334217707533)) (node (lf 11879702673) (lf 8043735262827291246616) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 8855365009061525962828) (lf 5436465229) (lf 5436465229)) (node (lf 130307497500845) (lf 1126034058066739316) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 97316510998665) (lf 3408249) (lf 129749620408370) (lf 97316510998665)) (node (lf 67623924949019) (lf 8855419025868775440412) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232641470487) (lf 882782497342234636) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147479) (lf 9002956938666584981512) (lf 8121147479) (lf 8121147479))) (node (node (lf 10404224882845128286218) (lf 5829873768000938803216) (lf 1108019656671526982) (lf 10404224882845128286218)) (node (lf 1548473) (lf 9298239963929923944478) (lf 1548473) (lf 1548473)) (node (lf 1126021967399051466) (lf 111055640731674) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445872513900345000124) (lf 1098955282677874700) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543626759) (lf 3359007) (lf 1125982378402398230) (lf 1543626759)) (node (lf 3959808045) (lf 8043483061248158040088) (lf 3959808045) (lf 3959808045)) (node (lf 59928551710789) (lf 9298113875234985246772) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443613413) (lf 115459526115398) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835717) (lf 3195211) (lf 1099008059235991578) (lf 112711552835717)) (node (lf 7852171315) (lf 8855148809891132719132) (lf 7852171315) (lf 7852171315)) (node (lf 14027432081) (lf 9372026969911710318676) (lf 14027432081) (lf 14027432081)) (node (lf 7449731119) (lf 8707502788712033533960) (lf 7449731119) (lf 7449731119))) (node (node (lf 151738242203676) (lf 3473789) (lf 1099008059235991602) (lf 151738242203676)) (node (lf 8389107765) (lf 8043555122140730982430) (lf 8389107765) (lf 8389107765)) (node (lf 1108007568553951382) (lf 725162012908371982) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144050661371592886) (lf 9002686724887965515788) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1302559) (lf 6198817656675055681552) (lf 1126029657402884204) (lf 1302559)) (node (lf 1459212463857270853) (lf 7822230229749414133804) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853149) (lf 90170758414372) (lf 14832853149) (lf 14832853149)) (node (lf 1153061709118423230) (lf 1125977980355690510) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 84122371432581) (lf 3522857) (lf 1062931982814380054) (lf 84122371432581)) (node (lf 97318390243469) (lf 7822176175558769311768) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 7600959380553625829434) (lf 112713566560397) (lf 112713566560397)) (node (lf 16174882985) (lf 945866977925742625) (lf 16174882985) (lf 16174882985))) (node (node (lf 43433863667727) (lf 3359067) (lf 7748515306650433257508) (lf 43433863667727)) (node (lf 12416639127) (lf 7527055294175667142684) (lf 12416639127) (lf 12416639127)) (node (lf 120410953375891) (lf 725156514947497992) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846348531) (lf 74771488522248) (lf 16846348531) (lf 16846348531))) (node (node (lf 118207768879251) (lf 981891931351760920) (lf 7748542345840383574084) (lf 118207768879251)) (node (lf 4228341807) (lf 7379508364282998194206) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 141296774529038) (lf 16711885013) (lf 16711885013)) (node (lf 69827243499579) (lf 9002749775282748817420) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8191210140627843072142) (lf 6641602564839673528336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172895966150788) (lf 9298077842039919706156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 105785658223678075989245982) (lf 90168611422244) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260675) (lf 7748515294555805351950) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1812045835) (lf 3277107) (lf 107756703334426) (lf 1812045835)) (node (lf 11142328850567662002190) (lf 9297969744653746339864) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 52232104534087) (lf 9371900854828492554298) (lf 52232104534087) (lf 52232104534087)) (node (lf 68726792233005) (lf 1108000967859552338) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927837190414786698) (lf 3342701) (lf 9002956954059747770404) (lf 927837190414786698)) (node (lf 12416639157) (lf 7822257242551085383708) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 141296371875848) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028069) (lf 1107960283043086344) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5973155865) (lf 954876383787122766) (lf 111058056986694) (lf 5973155865)) (node (lf 17114325167) (lf 9297996769550045495326) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694859) (lf 1062938032812687382) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 945832893065248780) (lf 2072701) (lf 2072701))) (node (node (lf 160532187676709) (lf 7527109330774125920272) (lf 160532187676709) (lf 160532187676709)) (node (lf 48933166948361) (lf 8043618181331607306286) (lf 48933166948361) (lf 48933166948361)) (node (lf 761937) (lf 141301337702450) (lf 761937) (lf 761937)) (node (lf 3260685) (lf 9076707889463073259534) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597587) (lf 3424537) (lf 1125982378402201622) (lf 1597587)) (node (lf 11879653541) (lf 9372062961325334003728) (lf 11879653541) (lf 11879653541)) (node (lf 120410282221707) (lf 7822320306140008218676) (lf 120410282221707) (lf 120410282221707)) (node (lf 1712289) (lf 107762944950340) (lf 1712289) (lf 1712289))) (node (node (lf 9887797121271134789642) (lf 3293509) (lf 134148203790362) (lf 9887797121271134789642)) (node (lf 16174686381) (lf 6198817663272125448220) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 9150666036628746534988) (lf 5436448841) (lf 5436448841)) (node (lf 8855504637150434525356) (lf 5239505895649074839560) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7674638256168252850316) (lf 3506553) (lf 137447141326898) (lf 7674638256168252850316)) (node (lf 137451705696443) (lf 9372026939125384740892) (lf 137451705696443) (lf 137451705696443)) (node (lf 65426780905495) (lf 141296639983628) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672243) (lf 1107960283043577864) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1286173) (lf 6715317483540607893520) (lf 1062960570116702282) (lf 1286173)) (node (lf 1515697) (lf 9371765736944066543656) (lf 1515697) (lf 1515697)) (node (lf 6241869909) (lf 129749620105242) (lf 6241869909) (lf 6241869909)) (node (lf 69827243729007) (lf 675618012786769934) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1122313) (lf 3490079) (lf 9076680872263355498518) (lf 1122313)) (node (lf 163830319906826) (lf 6346391613663047041048) (lf 163830319906826) (lf 163830319906826)) (node (lf 44535388872717) (lf 8043618185729653817398) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547813) (lf 141303082745926) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046280383705464964) (lf 3342667) (lf 135247849963546) (lf 7527046280383705464964)) (node (lf 134702859460773) (lf 6862945485923151052828) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 9372026973210245202010) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 9224011622776840503304) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47830836387863) (lf 3383707) (lf 135247849963570) (lf 47830836387863)) (node (lf 12685107381) (lf 6641611579735509680158) (lf 12685107381) (lf 12685107381)) (node (lf 8120901719) (lf 88520215904270) (lf 8120901719) (lf 8120901719)) (node (lf 13872528070710259286072) (lf 882782497342177292) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 34636696870927) (lf 6862900443329807499280) (lf 1126035154961088622) (lf 34636696870927)) (node (lf 178126521466949) (lf 7600896322462261133356) (lf 178126521466949) (lf 178126521466949)) (node (lf 16980353229) (lf 90164651393057) (lf 16980353229) (lf 16980353229)) (node (lf 1056893) (lf 738668411596603406) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110511187370117) (lf 3260715) (lf 1125982378402889750) (lf 110511187370117)) (node (lf 130304812884133) (lf 7527046284777389129752) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 9371846811632964010042) (lf 130306155323589) (lf 130306155323589)) (node (lf 131956697792680) (lf 141300801060938) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 87420906365067) (lf 3318163) (lf 909817289648947236) (lf 87420906365067)) (node (lf 135802505322647) (lf 7379508363183486566428) (lf 135802505322647) (lf 135802505322647)) (node (lf 8929188018558074372242) (lf 88519813054472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 1098953083653931016) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 981891931620196380) (lf 8707809066472044118084) (lf 100615985488019)) (node (lf 4228309023) (lf 8043591150937750011934) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 1157562552718147598) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140467) (lf 945832893065084940) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 270361) (lf 7822194185559232315408) (lf 270361) (lf 270361)) (node (lf 5839069255) (lf 9371873825534146887724) (lf 5839069255) (lf 5839069255)) (node (lf 14967070879) (lf 1107975679092113444) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 9076680867865308987406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 122891) (lf 3424567) (lf 129749620244506) (lf 122891)) (node (lf 3288719405) (lf 8043618169236979400728) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556239) (lf 9371927876426256826426) (lf 61028197556239) (lf 61028197556239)) (node (lf 1639378441399271468) (lf 1157559260491448428) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 9346855575561) (lf 3375473) (lf 1107975676206366756) (lf 9346855575561)) (node (lf 12416622761) (lf 9150422815860589019164) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 1125988426656464904) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 882780301137838088) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972878685320454294) (lf 5829855753602429288464) (lf 1062964968028782662) (lf 972878685320454294)) (node (lf 516129) (lf 8043699237328807100446) (lf 516129) (lf 516129)) (node (lf 104576584825608357357961290) (lf 1157560354231730198) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366077) (lf 1107962482066505740) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99517413499013) (lf 9297996761853464100880) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564270277) (lf 9371864819434403758126) (lf 14564270277) (lf 14564270277)) (node (lf 1056849) (lf 17247879218) (lf 1056849) (lf 1056849)) (node (lf 3244303) (lf 1062927584767868942) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 13221568645) (lf 3277083) (lf 738672809643114518) (lf 13221568645)) (node (lf 11879653513) (lf 6346382606463792283672) (lf 11879653513) (lf 11879653513)) (node (lf 8043708269824413548682) (lf 7822347327737772490804) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876163) (lf 1157560357318737988) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 3227975) (lf 1062960569982205978) (lf 95118293049483)) (node (lf 1378133375436881971) (lf 6715326497336932417564) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436416017) (lf 9372081008709192351820) (lf 5436416017) (lf 5436416017)) (node (lf 8523751535) (lf 7453115184498247565320) (lf 8523751535) (lf 8523751535))) (node (node (lf 14094090387) (lf 3244411) (lf 1098989367538040882) (lf 14094090387)) (node (lf 16778772667) (lf 7379454321087469649950) (lf 16778772667) (lf 16778772667)) (node (lf 135804653068499) (lf 1062926485121409036) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672183) (lf 639588117598289932) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025421) (lf 7600761199080276983824) (lf 1126010965705211978) (lf 33537051025421)) (node (lf 2105521) (lf 7896107275837910876200) (lf 2105521) (lf 2105521)) (node (lf 8389369941) (lf 17247879194) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634616894) (lf 675618016813301774) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40133852209159) (lf 3227941) (lf 82470754631702) (lf 40133852209159)) (node (lf 3288703013) (lf 7379409281792660979736) (lf 3288703013) (lf 3288703013)) (node (lf 100344237589254090412032012) (lf 7896125297933001785398) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974919) (lf 141303619682374) (lf 974919) (lf 974919))) (node (node (lf 1171471) (lf 3539277) (lf 90164651507748) (lf 1171471)) (node (lf 134152768102564) (lf 6862963500321660567580) (lf 134152768102564) (lf 134152768102564)) (node (lf 185823505580115) (lf 9372081028500401651824) (lf 185823505580115) (lf 185823505580115)) (node (lf 13577380161132188794928) (lf 675614715594063880) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 47830836371463) (lf 878288798419763216) (lf 1126035154961088562) (lf 47830836371463)) (node (lf 12685058221) (lf 7600842271570151194654) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 88520216068110) (lf 8120901705) (lf 8120901705)) (node (lf 16712130777) (lf 76973196132364) (lf 16712130777) (lf 16712130777))) (node (node (lf 86441664369572614550798358) (lf 7822131135164449013776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117111478853765) (lf 9150422824656682041388) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087639) (lf 909817295487451172) (lf 6376087639) (lf 6376087639)) (node (lf 2105597) (lf 909805195020877838) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261243017) (lf 3457325) (lf 90164651393050) (lf 110512261243017)) (node (lf 1062952877965025444) (lf 8855211858086892765208) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886822541) (lf 9371864826031473524794) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 1157560357721391178) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124972175) (lf 3440993) (lf 1098968476817080356) (lf 113810124972175)) (node (lf 3825655833) (lf 6863008536317934354460) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610195) (lf 74771488579592) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329169461) (lf 9002749773083725561864) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386017198226) (lf 900827138461597726) (lf 1062957271581818948) (lf 963870386017198226)) (node (lf 12819325111) (lf 7379535385880762466334) (lf 12819325111) (lf 12819325111)) (node (lf 51133398278171) (lf 88520752775190) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578791643) (lf 1107962482066341900) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1319065) (lf 7527055287578597376016) (lf 1319065) (lf 1319065)) (node (lf 47834057990151) (lf 9371900847131911159852) (lf 47834057990151) (lf 47834057990151)) (node (lf 17114587343) (lf 107762944606258) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 1062927584633339918) (lf 3514795) (lf 3514795)))) (node (node (node (lf 614411) (lf 3350935) (lf 137447141163034) (lf 614411)) (node (lf 3288703017) (lf 7527172385566955733016) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 9298276008120105762874) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 141303619682414) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175837705) (lf 3482023) (lf 909834881834975282) (lf 26939175837705)) (node (lf 1531963) (lf 8043681221830785957916) (lf 1531963) (lf 1531963)) (node (lf 990910679573217476) (lf 725162012774154252) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9298276040563618513108) (lf 74774173237256) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 32437673631771) (lf 6641512492847125954576) (lf 1126015363751493702) (lf 32437673631771)) (node (lf 466993) (lf 9298086841542593069086) (lf 466993) (lf 466993)) (node (lf 121510733439179) (lf 90170758299674) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 909804097925365772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1026915284316102788) (lf 8043681215233716191248) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14564270217) (lf 9372026949020989390894) (lf 14564270217) (lf 14564270217)) (node (lf 1827033) (lf 141303753916466) (lf 1827033) (lf 1827033)) (node (lf 3408145) (lf 1107963581578461198) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 882795696314450053) (lf 3391773) (lf 909809593067388950) (lf 882795696314450053)) (node (lf 1384585) (lf 7379400274593406222360) (lf 1384585) (lf 1384585)) (node (lf 1679437) (lf 7896161325630509187124) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 111061479538758) (lf 1941733) (lf 1941733))) (node (node (lf 95118293082253) (lf 3457353) (lf 115456103563290) (lf 95118293082253)) (node (lf 1482805) (lf 7600770212876601507868) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 9372026966613175435342) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574767) (lf 7231763262812585050120) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704687645) (lf 3375485) (lf 115456103563314) (lf 5704687645)) (node (lf 4094124061) (lf 7379472335485979164702) (lf 4094124061) (lf 4094124061)) (node (lf 999917878962176150) (lf 1098966829160628236) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204310192311) (lf 675616914617319436) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120957017759884) (lf 8855139796094808195088) (lf 1108000964973805650) (lf 120957017759884)) (node (lf 1663171) (lf 7600842279266732589100) (lf 1663171) (lf 1663171)) (node (lf 8389369885) (lf 141303753916442) (lf 8389369885) (lf 8389369885)) (node (lf 140204578889919) (lf 78070023405582) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 40134926082057) (lf 3408169) (lf 7748542320551616135190) (lf 40134926082057)) (node (lf 7315234829) (lf 8043492068447412797464) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323595) (lf 9371909859828724056118) (lf 130306155323595) (lf 130306155323595)) (node (lf 16711983273) (lf 137447141326881) (lf 16711983273) (lf 16711983273))) (node (node (lf 25840603766799) (lf 3227987) (lf 90167335862308) (lf 25840603766799)) (node (lf 31339772796951) (lf 9297933718055750565916) (lf 31339772796951) (lf 31339772796951)) (node (lf 133605361361107) (lf 10805583898) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011597390000) (lf 9076473698983914684424) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10256777044238889312262) (lf 878297595049787416) (lf 107759522070596) (lf 10256777044238889312262)) (node (lf 16980091053) (lf 9297942726354516951070) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 1062927584633036814) (lf 14564384969) (lf 14564384969)) (node (lf 2056315) (lf 738667309400621068) (lf 2056315) (lf 2056315))) (node (node (lf 855771900802154638) (lf 9297870661063897497616) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8412670172896167502018) (lf 7600977387255553949740) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523604055) (lf 1062939682818326564) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 1098956382189010958) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900812294652502148) (lf 3522863) (lf 90167335747610) (lf 900812294652502148)) (node (lf 8707709976289488437388) (lf 6862999526919656341528) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 9371873833230728282170) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 115459526344786) (lf 1941613) (lf 1941613))) (node (node (lf 113811198697611) (lf 3539297) (lf 909817292064899108) (lf 113811198697611)) (node (lf 8120639541) (lf 9371765730346996776988) (lf 8120639541) (lf 8120639541)) (node (lf 64327403610181) (lf 945844441561317384) (lf 64327403610181) (lf 64327403610181)) (node (lf 1675407238955171892) (lf 945830694041829384) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1677910025) (lf 1144021519950659638) (lf 1107993268392411204) (lf 1677910025)) (node (lf 12819292335) (lf 7896044219945569435678) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905995) (lf 88520752939030) (lf 52232909905995) (lf 52232909905995)) (node (lf 9372081034555501002938) (lf 8707745985290935238668) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1315079681447624741) (lf 8043591143241168617488) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 9372062976718496792620) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 17247551538) (lf 778329) (lf 778329)) (node (lf 3178761) (lf 1125977980356050958) (lf 3178761) (lf 3178761)))) (node (node (node (lf 111060205011083) (lf 3473729) (lf 1062957271447273498) (lf 111060205011083)) (node (lf 7583703081) (lf 8043681219631762702360) (lf 7583703081) (lf 7583703081)) (node (lf 114363102478478) (lf 9371909869724328706120) (lf 114363102478478) (lf 114363102478478)) (node (lf 139104396091565) (lf 137449758998638) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82209907429036952849055752) (lf 3277173) (lf 1098986069003108402) (lf 82209907429036952849055752)) (node (lf 4228341811) (lf 7896134290838605381660) (lf 4228341811) (lf 4228341811)) (node (lf 1098999269854716100) (lf 738667307118895116) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9298262528114529304756) (lf 8707773004689676255240) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 32437673615371) (lf 7600743184681767469072) (lf 1126029657402867782) (lf 32437673615371)) (node (lf 1564861) (lf 8855419026968287068190) (lf 1564861) (lf 1564861)) (node (lf 138003676356819) (lf 107762944606234) (lf 138003676356819) (lf 138003676356819)) (node (lf 139104664527037) (lf 1062926485256241164) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12215238824) (lf 8043699229632225706000) (lf 12215238824) (lf 12215238824)) (node (lf 1486237360290627659) (lf 9371765743541136310324) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1810649) (lf 107760797139012) (lf 1810649) (lf 1810649)) (node (lf 3522833) (lf 82466727739414) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p39189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30ec47987d310824b4429d8a6b00ae082c5c752d385c60b945c7805714d54b466198ce307e61ed43dd8c41259630ec47987d312121ee462187ab0c12180c967c731259b1b3c27f4c3b98661ed43dd8c410f56183430185fb0d6e12442458499187230ec4f184610202120a965c27f05022e3c02a89e2a59318241cc839302e54b1e61987b50f7631043db8c45076230e433083f319c54b1661987b50f72310c3dd8c410f6e31143d5860d0c12180c1cc838d09fe06843678adf0e624aec0c889090cc619843e98ba918721fe423080a313c64af61408dcd893203fa619c61f1b9a1ed43dc8c430f761edc30486030d1630cc95e85330a6e30f461a83b109ed4b0e14084990d6d4afe1938778a57b30cc3dd87b71b9a1a2c34687b50c060e641c692bd257e4b0656f80a903494afe32f87b50f72310c3dd8c410f6e31143d5860907320e4c2cf832d0ef24aec490837705c60b943e88b8f14d623c40b986b700ae125461a52bd8f6a1ee462187b7188a182430186cf0da213e461e52bb865a167c39887792573241c95bc92312414ac63068399072e028c0894c3398664ac2951d2a3075d4ac63dc87bb0c990e9e1d392a3912220f40f3526b9076223e467888e98671eec3db8dcd0d1a1ed43dc8c43188a257c1c9838d070a49ac30e86cb24822ffc36992ab186549ae362861ca3c702dc1364dcd871a49ac1c986130f7218643db91e31b9949ae3da87b918861edc62292b1256e1b3c36892a3187a196430987bb0f721edc306864d0c9607a49358694a56f4adc0ed865f0f6a1eec62087b7188a1eac0408251175209ec195824510aa215c3e887d511e2249c3bc85e70d6d4ade95886590c32184c32f87b50f721eec62087b7188a1eac306860307320e340d28adf0b3e0cb43bc89210fa223c495986f7255a49ac34a8c3903d212445c792b584fe1ada959c38d07260ad2958c6190c261ed43dc8c430f6e31145ff86f90da64a8c69052af83d21932956c7b90f76192a619c30f18654aae74483051be54a8e30980810cbe1ed43dc8c430f7631043db8c450f5618243018dcd03b609445d4869504f60cac122845710ae13fc3ea8c3d124e1b442cb87789b9b1ed43dc8c430f6e31141c9838d05762ffc36992a31b994aa674286331ced4a9e68c82391b814a963018399071a0692690cd9b1a421ed4301838d0732068c0c88adea5470a8c6f952a180e2100294fce4508d23a0294ec30523dd4a6e25c88c18006230447487c6a53346cc45f529782be4a5600180450f7a1f7e48987dea5270aac0f352918ace12da947c30505354a363da85d70c214a2e1ad81c4a5134a24190831d157d4a2655b832b15e149be251926ea50f17ec2415285870a17ec0e2527b8be649ec46b52838be61e5c49688d2a5030ce493fc1d5034149f61be887d24f71f4c484872ea4f307541998357073549de9318582a4eb030c0608a30a4e71b0c30e52718506096a937c3b107f149961ce849d0b9649a49328611080e15141e3526d8d8e0b4a935c3b10b521172934c5a10b460f1a52dca3b017e296a933c87b06f9499624e847ca4c7133426792618d96161a1e2c39d0789497e3638720a4bb0c1414e525b8fb2237a92cc7d31211495e2f9881f1246235246dc7d711b617ca92ac32b10b3166c33382450876216445ac8dd1169494e42b88f7124d24b6497892c901324544045251831a493e45f8815920a2052926c6230789492e32b86929483290c3698a40a493195c3474d019a0634041cd524785160cdc0f482549bab374c6ea839aa48b1b1c30e524381360042920c1e9066e0aca91fc657247b187c30e523b8c5618c422d416d83ae05b20dfc1d3037d48e632b861ca46f0d5c18644098812187291ac817246723a442752318802474e8e98230a45f18a430e417183ae05c2916c1d306b606fa915c4032453221c45f5227919e246a43ac92f10e9489620f84028f371eb43cd52239246207a910c37d11ea23dc43f521f917e245e4828916a43b17cc463892f11a5486e317861c917323bc49788b8918712dc3e5c8c30dbe1f2c48048e1922623823dfc22f10921efc470866ea4331efc4708668901723a440552178f761edc3da8ca30d3e327290ac60d0c06004400b921380261182908c397071a007400d825ea3b7476c202520f80e6481c8da47c38f86000a906c07724171014904d1d3046547a603c91e88f9f1f3c429520790a21f2600187cb0f9122a620291d323691fb648a87ec910f2414454484d910e244c43047c5909a078c3e28836907b1f3c41e51f18f761edc8f85205873e006c22383c6a40720cc4245201a39222f28ffc067237946fe00191bf03cd20064898800a3fb019c0c8818aa3f71b4c36891f9853647de8f684b6a3eb233c46151f391d223028f8c4450d1547be25c829d23db230c4678868a3d739ec2348e3ca3d3006c00851e78322049a8f2c8611067244c41951e385621be28f0c2a505351f8e48987e2a3bf23a443351dd8806476e00188a923b324143e151d780ee100a8ead1cb0755474e42891d1919e22b28e7c075239b109c20151cb914a47264898886a38f01e408080e6a38b0ec422d51c383ca470600191bf9066244c3de51bd8322023a8ddc0130c3646da8dcc23b1b9146de03c8010a36b01cc1194895922a22528d9c905109946c624a827f0d69) (ReplayFast.packedGroup 6 0x1ee410f864c97df1f643ff4ba9872e07c43da80a50f6e325c3dd8c93071a097c5e48663254d2e3e1518c1495fb1ee43db86090c061be437d86c509ed2b7e1cc8603071a0682500c60d07320e5c02a811283e318943dd87b9042a1932052c0a514021edc3dd86910f72278c0f481f10c99029650080a513c618ac10a81f893c71edc3dd89e30d2129ae1d5926b03c528063dc87b5192a1edc64b8a010da629ac60a4a018f6e1eec34880810cbe1ed464987ab0c1a17ec1cb83850c3e1a2c32b865915be2bf404f8a0103a20a0424c86b711f21f5c3fe80fb016e09b42408bef0186322a56fc7b50f6e325c3d586030bf60e341c281cd0b3e0cb43bc89290fae20940cd83130b0e315c0be8c8c95071f5447a4a6b8f6e0e4c3dd869104a20e340f7c6cf057502963db87bb0d22197c3dc87b5192a325c3d5860907320e4c1c681ef014a2bf4009817314d62a0c60a853b05ca4aec367869580320aea348c6950c261a42535c7b90f6a325416f87b7192e1b4c32f87ab0c120e641c981ef014a2bf40b992bb0a762a0a0f7c65f0f721ed464a87b7192e1eac304860307320e4c1c689e3002a07bc60a8173034a1b4c16f8a8315fa14ec95d49e3872e0e3412a48f1872e0e3447881ef12bf004c12f48f1872e0e34008889f03d20174049825a913f0e5c1c682568fa71eec3dc864d00ae192a380c8f7113d1bee38086150df50cae30f864a84f7004c00840a38f761ee43db87b50f5618243018c451882310c61d8c35092a14dc5c78adf01462ea413d86630d6e23cc3e9889d0656215661e83ea86570cac04087b512be29ac61d8c350c1a0e641cb802f0076044c4f1432b8f6a1eec6208c3b186a12543dc8c430f6e31140518ba90cc61eac13d86b711e21f4442a8adf186639bc3698bff06560e4c1c682450cab076c15d40a38f6a2b7c3dc8c4318761edc6228393071a028c3698bff05761eec3dc81f103d2195261ec3a309fd30e63ec884681471ed43dc8c4312be29ac1728adf0f76310461d8c350a6e125461987b7188a1eac30686031cde1cc4330890d18721f5444f8c3d07d6028c1d18460987b1ed44af8a6b187630d4017803b2562278a4afc7b50f7631043db8c4515be30cc61f8e6f0cc230e461e8b8f12be18243018399072613fc27c816f24220454008809b1a4130fe56f87b50f72310c3db8c4507260e3436982b517fd30f656f8b8f0f6a1eec62087b9188630cc3db8c450c12180c1cc8393071a2ea43318e6f0da62ffc27f82bb02e6188c00b8b55844a07da56fc7bb0f7230ec95240a381021ed43dd8c410f72310c61d8c350a6e12543d582e50e6224243e980a3039e1fe456f809f13c60a0407f40a381021ed43dd8c410f72310c61d8c350a6e1edc62287ab25762d5433089e3014630e25c7c7b50f72310c61d87b7188a257c61e86d1171e493400d92cb1a412e3e3db87b5188a1ee46218c3d0da21eec6208c3b186a30cc306860307260e3461f8c3908c202049658e6f0cc62ea405180a913c62b7c96082e305be4b245c752cb8f761ee4952c6210c9530fe33083a51c1930ee95283a30f6a1eec6208c3f187212443db8c450cc2166c3dc8c430f560e4c1c68c3b010210ec45888b30fa21f5447889270d6e0dcc13d827f0ef22ea45c786cf0da64b265ff8dcd83d20aea61dc7b5187e30e461d802f0c1a0e641cb81131b9a278a952cc3b005e182430683f8987f1eec3dc86090c064a9461f83b10c9a4b1e31084fe987f1ed43dd8c41254a2e3c61d802f0f6e31143048399072630fc3318ba92562278c01c92d0987f1edc3da8c450f72310c61e86d1186639bc3108c3ea54b4a9461992c71cde19049648c3f98661ed43dc87b70c1217ec37b86c10d8a39c472e8e2f0a3a142461f52c9987600bc304926ea58f1ed43dc8c430f6e311430486030d9e1b4461e83b109fd4b1603d8010a54b30ec0178c330f6a1eec62087b7188a183430486030cc64b4c5d492b113c64a94230808101522b7c9608c3d258a4b345aa52c5987600bc3da87b9188618241cc83930a764b425aac7b70f6a3114196859f0f76310424c828103a21ee462187ab07322d52960c7b70f6a3114196859f0f76310424c828103a21ee462187ab07321b442998b558e62241c48487d10fa6207c3fc88d7033603ec2f981b1016e4a145aa52a58f6a1eec62087b7188a198c5d48c3b005e1824301839907260e341d88c3d02e629ac08d92c09b9b1ed43dd8c410f6e31143308c331a3202149528ade987730cc3da87b918861eec62087b7188a257c30686090c0630ec3318661175230e496992cb258e116c230807b0102028c05489e315be0744140859f065a37343fb87d1103e066c96284f70a5e14ec61f8a6b097a485496452d38f6a1ee4621860907320e4c17292d325a305cc53552cb8f6a1ee46218c3d0a661edc62286d10f76310461d86611872198c5d48c330f560e5c1c6873112121f4c3fc92cb256233ac4f1862105021c046e692af04bd4b2e3da87b9188630f429987b7188a1b443d5873112121f4c3fc87bb188230ec3308c390cc62ea4619860d0c064b2c6e683f308c1373604080a313c607446e64c3b98661ed43dc8c430f7631043db8c450f56338c1f992cb187623cc3e9890925a64b4461e86d10a661cc2968c7b50f72310c6198ce325a60fcc3dd8c412596)) (q (ReplayFast.packedGroup 6 0x1ed43dd8cb7065a167c3eb87b9196a1eac30686090c0617ec0a58ca710b22a2c29d82e50a5e1b3c0a38ba908be117432f84ef0ef224843e889070e5a1c0c2908cab0a1a143c7154147839a1edc3da87bb196e167c196814b194e102c0a3819b0fae0e5c1c6808917ba096c3eb87b50f7607343db8cb70b3e0cb40a58ca70816051c0cd808917ba107c42c8a8b0f7232d429d82e5023230ac29786cf01ea04a43d58393070a197c4f1877903d224843e889070e5a1c0c16982028a5f1ed43dd8859151604649598c2a828f1ed43dd8859151604646158393071a051c40f87d1120e1ed43dd885915161ee465a853b05ca4ac2205c0a301ea04a43dd87b50c12180c2fd839907260e140e18b8902ee05e463a8caf0b0e1d64412414b8f6a1eec43d40a381ea04a43dd87b70f6a17ec1cc8393070a070c5c4814b195e05e442c8a8b025a028c2058da30cb649b43ad440b8f6e1ed43dd8cb7071a0e1439f8745257d052e07a81290f6a1eec3048399072614bc3da87bb070a17ec07a81290732070c5c487b70c12180c097812d1956028c0a5811b194e12ec2c285210cb61c743ae414b8f6a1eec0a5840b0236329a43dc85902362a2a42cc0f502524842412c40b0a5f05bc545440b8f6a1eec1c285fb01ea04a41cc81c317121edc65b89690f7232d43d586090c0614ec172812f025a32ac05184bb0a421614381871d0e7e187420586cf0da613d461586311875102e196859f0eea4ae439641ef897613da0a5c38d070a196c18940f58f6e1ed43dd8cb7065a167c3dc8cb50f560e4c1c680f50fa224840f8814b0cbe32343bc81ef1855052e0f887d70f761ed41cb8393071a0e1412f8bdd0296102c11d8d008817052c3da87bb0fae0e341cb81f104be08fc5ee414b8f6a1eec0f880f50fa224843db8cb7065a167c3dc8cb50f5632343bc8c2b0d9e20920a3c6cf056903d63db87b50f7632dc19681cd0fae1ee465a87ab0c1a18243018399072e203448380f51856051c545853b05ca05a4017811b0226329c506803900762e64641814b03b607a45ee8083259e09e41d183b1014a124c42c414b8f560e4c1c6840a828f18241cc839302de1f5c3da87b90f7618341cc8397028e2834089805100a6194a0a3c7b50f721eec65a814b195603d46158cf9028e0b8c6648b98828f1ed43dd80f51856052c655887b039a1edc3da87bb196e0cb43d589070f7232d42978cf906fa2354304839907260e340b98147002a102e15d86cf0e61051e1c987b50f721eec65a852f12d21eac1c6840b0022051c15a86cf0e59102e3da87b90f7632d429787b7196e167c0e687d70f5618342fd92c1171217041a885f317ee124c2468ba9193e037c205847ca5831eec3da85fb073205240518345069a31d45fb80db251533261cc83930c1205cc01787b50f721eec65a852f11aa1fdc3db8cb70b3e07343d580571906125c2f980fd0b8202dc9428b8882971ed43dd887b0f6e32dc19681cd0f7232d43d5814b029a2e2405182d9069e0df43da87bb01ea30ac3dc860907320e4c0b98cc919f22834028865299f31f5c3dd87b504fa09e45cc924717b933263dd87b500a6015c506827d173103d643d88290f6e1ed43dd8cb7065a07343eb87b9196a1eac3068399072e0b7c08c8a8b2582177c29785371956320c908814b029a2e24051834f06fa06ec05b810f141a03d43dd87b50c120e4c1b6827d01e22e640dd80571712052c0b840f58f6a1eec3dc8cb5258214dc641852f1956177c08c8a8b05be21ec41487b7196e0cb40e687d70f5633e40a5814d1712028c1a7837d037609f407a8b9900ae3322960c7b50f761ee465a82df0f6e32dc369890725631eac39841478f6a1ee43dd8cb5028e0514655870b01451f5e3da87bb254a30ac3eb8a8b02322b7c587484391ee210a952c393071a07c4158526b8f721edc27786c50ded367e1be816910fa203e485880e992b325471b487390fa0df2412c393071a0aea3eec80f12161fe23ebd2110fae04a43dd87b50f6e32dc3dc8cb50f56050c56f8147028a04545c48b0f1956028c393852f0e160b641a78d9f1cd237dc0bc817723f61cb448882c50fb221ca3ebd257242204a404087bb0f6a25a41cc838d070a004403c807b15be4a145878b8924d64ac4051814d1956170495287b70f6a1eec65b832d0b3e07343d5838d070a066c40e88250fba1f5c4138929036e1dd41a4873f257f0c4c63a52b18f6e1ed43dd8cb7065a167c0e687ab0c0617ec1a792b10336207441287dd0fae209c49481b70eea16f439f8587195d4ac63da87bb071a0e14952c177061a31d2436c92f10d949ae3da87bb0f6e32dc3dc8cb507260e3436786d3056a30aa92bc60907320e4c0098172a4230e641c9860902dd34860e681790b7a495c0cd4ceb921e23744094c9599d60f9470a4c9380fa0042646c6d3257d0cae3dd87b90655322e62b88d28ff717cc407890b11ad1f563ea87fa98af24bc4134c43896a2f268f68298971f1eec3db87b5171e2f2465b4c418c321bda61fc62f03f130f63dc87b70f6a32e43858cac979319945f04b8f8f761ed4330866717b9227e3dd87b90c1a18241fc864a814b07c405287b50f76324c3db8c97171e198c44f8bc8971f02946f581f11b821ed45c78c3b87260e341584c3587e60f0a619c3af182b49ac0f24bff8f76) (q (ReplayFast.packedGroup 6 0x2ee25c7cd1d047e39b25bccbb30e862f6259bc6a90d42028a588cd970ada3a024fecd9706123a024ebc9d713fa031c4d94b0f8f761ed45bc8b750d3e2cda586c0a50f761edc6438afd8d3a2efc3318c888fdf06a401380cd000647643f746e18dc21bbc30e4adf8f664ad2560c28d021d2a362e687a8951712b414a81109403004c0cf48278372209c49787f5103a03ec1b9819a93ab128c2d186108d6b1ecc35a496b8956043a490c6f30b561e1a484c7b705e21bac39e41a583aa069247ac32d0eed23c600b86231869068e0a682eb034522c631483c2914718a41e348478bea17e422f47ff8a7e174424e86108ffb17cc64581ba89871ebc2cb86d70ef109fe03d84168347150c0b740f58f6e1ed41cc8603071a03d45c7414b8d8e1d7207ac14b01ea1edc3da86090c060e4c1c684ff1952047c15a8c2c829709fc05b87b70f6a028c3dd87b90f560e6430686090c060e5c1c9838d0ffe130c03c807d03462c440e688470226284414084990296197c96188f911ba1ff407e81a1010a325c0b98a8d0076046c642926f1951052e3068603072e0e3412d845f0295211e31183f30c951ffe07a87b70f6a0e64304860307260e3400b801b003a069415d8173162230b408c8a8c89871edc3da896b00221edc3da83990c120e4c3ff83f302e62a342618ca902362b7c58844c381ea182430184f9098612f408a8b0f12411ffe31192ac85c70b8c106427f8f6e1ed41cc8609072609fc3ff8173151a07c44234813888e01ec05647ff84fe1ed43db860d072e0e640888a1115be2c44409860901461ee465c8081072605cc54683a30ffe321431188f10f7622c432647ff8a76126414081d1007603fc1f587ff110a228a409c7b50f6e0e641c9860902e62a3407a8603102523c607a87b70f6a1834304801b00320fe44788c95190922c607a87b70f6a0e4c1c68b11023604646548c2d07620aec0f480b4908f03d43db87b50732180c1c9838d034a0aec5888119185909fe3db87b50f7232e44848a8b121209fc1f98afd0f6a1edc4ea8a1103a200bc50088dd0ffa03f407f88b111f6221442388f511ee24343dc8cb90f562c345cd8057044a2a3429d88f10e6122c604080a30f6e1ed43d5860d0c061ad435b88b10cbe2b047004b0d840e02043dd87b90f6e1ed43068603072e0e3410681db0c9a187c230825f192e021c5f04a018f6a1edc484827f005e1ee465c8845043e2e6c171820a93ab24241f987b70f6a0e643068397021e014c5468a01161a32a44ea8be1013e046c58849d58f6a1edc64b80f501461eec11a86650d2239bc4ea8e0c961b03d4304860309fd28063db87b501ea182430180a114012bf607a87b70f6a028c1cc860d0c12180c1cb84990922284464b810f00a602845468a019622204e08d881284ff028c3db87b504fe0a045cd8055142122c63db87b50c1a17ec23888b093ab03d43db87b50c12180c1d184e5102524263dc87bb043e194a478c0f50f6e1ed43dc8cb90c12180c1c9838d057613fc61686d5195122c62418ca2902713fc65447d391f210de46e87fc83430a0424c80fa81eb188436787b70f6a1ee465c87bb0f560e64301838d01ea10dc9658813034a2c443e98a8d05ca14ec398890912161fe447981a1140219320d0c1cd005e028c3db87b50f560e5c1c68a1100b20a0424c92c3044a068407f47d381ea18843e9481381ea18843db87b510261f4c5464813810203d401786cf0f6e1ed43dc8cb901461eac0e782e50a761cc4484890b0ff2204c95e8a1090271ee407a92cb0c421eec02a864c886f03d401786210d9e1edc3da87b9197225ac05187bb0f560e64301838d000e005c0098afd034a2c440e68437190a194c24a8537009a01245468a1105ca0a04398890912161fe447980ff2586020c32f88f117c110de3db87b5071a180c1cc8013034a2c440e68015005e1b3c3dc8cb901461eac1cb804f00962a3450882e50a760a0424c87311212242c3fc88f301fe4b0c0d0c0830cbe097c5f040f58c1a182496583f90f6e1ed43dc8cb907320e4c3048173151a14ec17286cf0f561cc448788dd1026073c586812902d24b2c484890b11ae241c49188b10c1a180c1cb838d074627545cc83b1192e06840d281131622284408c8039010a30b45cd924701e9068605184910f6e1ed43d583990c0617ec1c6808103422c442ce85f3086e0fec2c18cb10abe158c6c64b998f6e1ed41cc83930c1205cc5468603071a32a408d8b8f83422c42586d2cb0f6e1ed41cc83930c1205cc546860d07f227545864b0f8f721ed43904b0d8c1217ec28f87b90f6a2484360872092431edc3da8393070a2482560c43308c2325a545c2e305ca2e6c02b8a8c92430b4c4908c44941b1b044f1c6210c3903d63dd87b701ea02924eac62d24d524863db87b5187a248465649698d821872490c1331add21ee32b845e90b318b430e471d8e3a2c34579818315591c7638e8b6902f231ba418c3b108c1207e40f8309060637ea412c1831b451f663ec8830903f368c1828d7a8faf189c346414b8f761edc0528691171e052a3e8d2210d6d1c760be8177170914be18391ee88170c24118414b8f6a0e5c1c68d1904b6051e0a389a5011227520a3c085010e2b02051c7bb0f6a180c1cc838d0fae028c0d28b0e81eb1a445c78d188147028c07a81290f6e) (ReplayFast.packedGroup 6 0x4c3e0c180cca61b154c268930b89aa4c2696483aea60f18b427783c6a60b006c00b8e98a5ff4bfc268530380360f0a980c4ef099e4bfe00383c6a5fb1b2c26952fba5920eaa97cc21d058e080a97bc0230f8d4bd614f8298a5e700847d552df8c664b7a978c49f0d7d4bbe2029229a45212da976d1df05394b7e96f863721a94bae01088c0a5bf18cc96f52e984320802973c4dd21054b9626e84b4a5c71b0c4f152e18546477c14d52478ad2491a3f9c7f310a14b7e11d863725b6442296ec2c1242d4b6e03b92d9a422485a96bc2c125951fae3f588908ec31f3c117475f8ec218643af52d584ca08ba969c017193d316e62d8266a5a320bc1be52cf88c6069c07552cd873a188c30e52cb854a0a62964d1c900054b0e11d81e6a583081c10152bf842607ca95ec35f07354aee09f92b590161f1a959c0210f914ac63e4886905314ab63e688af08014a2e1538298a50b18c44855281894e044293ac74f0c3949be1078200a4db234c430445588aa0f1a935c86b053149a621383aaa4c703bc046525b884e136c1d7524d857a0812923c405245223d2920c56911ea48a48eb5233995e078a918c2070401489e01187c8a44347d441d521b8fd2214290bc2a31a41310e26e82a71885484615e920b840a080c8d8c261040e46c28f8cd2103ce0af441b8205236647a6130822ea3b301dc2b488f5060622fc8f791b3057a08cc1308204a3631f141174e2b89b624126fdc02101de1f0c3f2808c9af720ec4288cb09adf0a94690c29919f347940f348f780ee23da664c303110532e644588d50cdd32de45288af106632d63e78cb183c608bc657c207195b09841004c8d873a1b0c42c4c5f854600848df4a5b846a07ea497c4d90969248e31883c6922b18c400e83c69227137436e490b803a07ea482c4b524020eba47fc6c3243523f6216840091ef15a41818405053a21ac45748f58ad212e2474ca8311a1209e0e6882691c71ebc95d48df8b2a348246ec3a124c5236639f8c5e919f49d452d48a18f5e23d2442c7b119191cc63d887308e5f1ec4397419b839a066a3cbc7ad0f2d1e663d6879881f3074407c472d8f621cb23b9c7af0ee503fe0e880fe81f7074407d46b78f661ada0b4c1cf02d11dd63d787748ef31ebc3bc47718f5e1dc23bbc7af0eed1ace3d986b290bf221442f487791ba2282417c8dd105d1f3643b87cc90d721dc435481b90ee206a403c877100d1fae43b87ea9033233c40c4805919e20123f4c8cf0fd122ce47b88b290af23dc42b489d92162272437c90b10dd232649188c8805b24bc01648c7925e231a46bc8e911fd205e4748816900723a440148d5920a238a3f2c9050fc91f8648a87e091a7244c47e45f391be17ca468c8d90be5233646b85f2910323542f9487f91a617ca2e3c8d10b8d1f6e46685c686fb22041be47bd90fe0df2016c7db0059000e3de80028f9b1f3400147c18f82000a56fc39d23d106de0e581b68373072c0dc41b5839606d207ec1d101f906ee0e581ba892b125456f4a0183aa2802546c7b5151924863db892095830764560496b83b225aa409c01b102522c61ce88b084ff0e7c13f44c3864e130a451c39d114506860e881a099571ecc9614ca9873a49a2653c54524dd328e0e9928a993f0e749264c9b85de490264ccb37242d044e0ec8112821b0764086411183b204421e1c39d0785043e0ec810e833f07540cf419d83aa067220cc39f0831071e0e981c68387074c0e146bf8f761afa1e0c39d07810f1e1ce83c6899f0e8426744cd87421332265c3a10995325e3d991b0877f0e741df44d187421342269c3a109a510561cf8414883b0e7c20e417383ae05ca0b7c1d702dd105e1cf841688370e7c20d4c958cb247c23c5c7b70f151ea63da87a88e7b1ee439e41c183a607020e2c1d303891e9e3da87a68f4b1ed43d247a38f6a1e8a3c4c7b70f111e1e3db87868f0b1edc3c247838f6e1e0a545c1d9151523c61ce88f08347075c0d14c8b8b4e4a0243ec20b06fa21f4420c90b1081220e14e8867046121e63b3876290eb0df42f9925b11050c2e1be830b10ea21e2643c87906f932161be88851105320e14e823310cf48cc433448580f20404057447f890a17e423f4c758f6e3a046e48e6d1c2239dc3b484e50556309a62fc6030bf60e341c2858706222e7a44fcbff113d30d630f8621186a38ba62dc8ef10b724bc42d4c5983fa19325d4c2bd053922b63a6922711591f1e3e3800282971edc3da814a973f2e7c5df8ba8988b18d47404ba98f6e1ed45d447ef80da1fba3f9c8cf0fe530f63db87b50b021d6a48cc8e9123130b661d8c2d1c6530ee23784711c4530d63b48e36985b11ac7274c2b80ea23025fbce610a1635aa5fac78f0e992fce03a856d080922a603b88a897e31d3490f84b897c32cdc3dd87b518b61a7c62f485390a61d3443b891c97bb01dc3db87b517ea2fcc5ecc7430e82482a5dfc7470e8a03d25d4cb9f19361d0c64c4ba19cda11a47174b9f8f6e1ed462c8c5f0e8231725cdc07724612c3e5d0869d173d20965d68ab7010a27221ccc397016e0e1413683fb0c0617ec1c683130b0e20941cc8be518b20994588439987f6180c2fd8587073202dc942846f16222d840638be6904b0fec30185fb0b0e0e6405b92850f6e1ed44fe826508de2c3c5fa8bf317e21d0c4124b998e82)))) (q (q (ReplayFast.packedGroup 6 0x4400c86210a6538be5d78613187a0e145d8838d06260cac3dd87b70c1a180c1cb846104b6106403e826d161e207c7368bb5177219845d64baf8c2630f45d8832b174b18c43168c631a0614ce1c683970656095c1c283130f761ee43db87b50726207c1598baf17762ed45db8bb9174a1a742994c6380f6111c20c4bb1822a185c3068bb1002201f49434bb1822a18243018623258e188c1c683850c2630f4187861506561eec3dc87b7072e0e4c2688407103e188431282b304ae318c5d88ba5176a2edc5d68bb90daa19847374c6386561edc681925718ea29c462a8c078c6a38ba538c7bb18c629c408e8c0698ab19943318c5499c70cac7178e0d07ca338a904c0590c82016a640c7bb0f6e19943338c80a3d7199c1174e5786560e5c1c9838d070a39d411d8dd49c7b1c0c3cb4d03a54e08ec11f8d0296ab00545aa4dad8f1e39da1ccc7b70f6a0e62616c077241237ea1ccc75b0eba154c17b920c86570e641ef832a87331eec3db8397071a36b431483990d1a1a2c22b81f104a914de15581e487331ee43da86190f7636b4314864d073207f4391853723d6236631b86331c6514de61685370c1a17ec23d88d89c0b39ec31a8e3c985b1ee43da86190f7636b4314864d073207f43918657185936b69d4841f0f721eec30f864d073207f40f885370f6e1ed472b8e051b5a01dc90582350d1a186439193a69caf1ee43dd861f0c9a0e640fe81f1040e14dc3db87b5276a08d434686190cae1c8c1d5888b2366221c61692251cad4ed629b839904c229ac6dc8077045e4ece1d591c910914ea63dc87bb0c3e19341cc81fd03e2081c3db87b50d221a2c11a86190e4614dc9d48e579cae18cc72753a98732098403b822f109220cc0f193a8a74f4e9c70b476180ee1d829d8c6270c391d863b08400a75f47241d65225873209843dd87b700ee08bc1198235177e489434851eb8a6e47ac72b53ad883e0eaa0a5c38d070a0c340a553aba40e08ca61ec6cb18794ea69d28dc89d0313fc267485390a608ca616cc2d1d014e9e3198e10a74b18cc6e853a380da1f229d0c62b0c391f163e282309d1b01dc0f1883b1d1a20da9cfc3051bdd2f6603b8bd8a73b4adc440531599561f4c0d0526385660a9460551f78ace12e2746d1d1236610145df82309bf701dc2004d4f8d4a1a6c0514be9a62a22fa5f2cbe50f761ed45f48bec9a7301949314d1d8c6639a2687c0651bf530ee734878f1cd530b63198e8c97d31a745f44b9f80d2220a588d1f705310e6629b8b9f1c9e1eec30f85fb0f6e180c1cb838d070a07c46e483991a3a095411c868d0cae2c444fe858706262eca1cccb9f0a6e0e646168d470c3e227c30685fb08f64e7a1cccb9f03e2372430f889f0a6e393c3dc87bb0c9a081c30685fb08f61edc1cb838d1876095422b801b0d160f1c9cf8657073130ee03b87bb0f6e1a4420f845708023474452823917bb20cc0f14b9f8a6e18342fd847b072e0e345cf81f104aa2c3c31a8db50472343a5cfd39d0f76187c30685fb0a6e11ec3db889f08ae006c34583c70cae4e7c5cf8d391c8a30ec1328bdc973f18342fd847b08d20e662fd838d070a4e4c1898b9f0732353a9cfc5fb070a01e456f820501d6053c0e1539d8a6e388e31a8e22961f1eec3da8b0ea737084c1005399a36608ca5d1c6570eb52c3e5e78b0f17452f3e59b87bb0f6a2f2c34f8bce992b196403d844d08311eae034822e8a6f14dc32c87bb0f721edc3068609072e0e3430f864b0d1a1a2c32683f9089a089412a456180d20c1444145378c523252299c6d31ced124632c84188877166c3d587410ac2028c248843b11b614dc29983aca72f0a0424c939591f21ada9c9c5a10b0d4e4600e83c2a71f0a2435f538d86ca0712699cd311a6618429c5c0eb01ca0a1c089538984c249329c3c15d00bd4e1610a9339040607e4173938386be0b4a9c0c88708014dfe0fb81f9046a0a7c989537d8bae11ea9bdc63325794de63ba92b724cd4bd615e92f4a6ef008c9035375884e0ebc20184d50aa6134295ed2df257a007400a801900ee18dc89f8f6b1dee4ce4213823f04c208bc42887e9111e1f24046803507554dce15e8202a6e3481c118536f842a080a9b6c2152672080c9b5c26126d30af464152bda5be18dc95e5367822a408a52dca5b04614d96197830ca6c71f1c40b81889b1b0cdc141839a9a2b3454689839a9b1736346c5839aa57b18947188e33042a4ce40fb81f904060a0c19b82e725794d8636186f30ec54d7e903822ea6bb136436f535b8a3a05529acc42d084e3d229abc00323924cb29aac1f903ee0a7c11a829910ce08ba9a9c54902dd4d4614786bea69f3ecc1f28e9ca69b4964398521da43a15c29a5c76f0b2621d29a4c88708054d1e964925aa68b088c1568c3ea687154c25b53418a0238aa99fc019236d4cf6272932ca67708fc0465339842a080299bc5ad01611d863b088ae97532ea410253358606320a969c3f325a54cce14492f0a6630ebc26a84d0a65f008c3e152f3804a4bca996c427075d4cae426829aa6530a74993d1df0f8d02d642683ae816302d400280b0a64b47040f1532386be09b2546c7630eba0d8c54653218eca1d6c19a878aa63f163c1d7531d85da1cf298dc2c105394c6615e8d6ea62f20dc98ad1b304614c4e118886705354c462a9841f23ad) (ReplayFast.packedGroup 6 0x20ea052c0a50f761edc30685fb08f62c3457e866b07790e6631186351c0108de312832b072e0e3412b83b90732188c04e87b70c1a17ec11b847b18fa087c671439986562e8211bc09d065639b41dc82070c4a1834301862308b618847378e0d17aa2cdc6e08bdf0102353c1958e6d17b2108403b8cc10772081c30a8613073239d474682370d6e23e421b88b5141e1b4c0f2883b111e474421d8404941f1ee43da8397070a2fe4650826d016e03640d08a0e97b31854309832b0d3e1a745ec8bda966f0cac73680a306561a8c6a78b3717b239d25efc7bb0f721edc052869719222f5c6474bdb873239d25ebc6d30da230ca5eac32b1b821ee43db8d031a32078c214883b178e2f1444786d1075d2f4e2b484b697a3221c5e1c07508092cde30986151a9e0e62335c23b17850ee65e98625013a19ac30a86130f6e1ed45ea875b0eba154c17b83b9166e0ef411d822d10a2474471191d70d462f421decdb908d236d21dcc625071a0e5c1958257013a18342fd847b17a61eec3db8603077a2f3464e8665077232221dec625071a0e5c1958257013a18342fd847b17a619ac3018bd70c4a0e341cb832b04ae027430685fb08f62f4c33587bb0c062f2c33083bc97ab02743358e230c4a0e341cb832b04ae2f4c33587bb0f6e2f54234929f1b6a08ec61a80f50d3a2f6a5eac625071a0e5c1958257013a18342fd847b17a619ac3018bd5179e32645ebc667077b2c341dcc45b077a0ecc1dc8c9e97ab18941c683970656095c04e860d0bf611ec5e987bb0f6e2f5472b8bcd179619843b04bd5813a18342fd847b17a61894335838d072e0cac12b86351b6a1edc31a8c3504762f325e9c32b180e19aa5d7c4d907592e968ef82988fe701dc386d1d323ad19ae3118e110f761ee432983df0c4a372404e8e4f065639b421383ab111646cc03b823b195a08ba04ecba50e1a2ebc3f9866b013a1ee430486030c46188470884f51cee13645e9470d8fe619ac3868baf013a1edc30486030c4618843128e1109ea39dc6e484d9096a2f5445e86d3103d2ebe195866b175e39b2386c32b0cd639b43868baf847618946e4470d8cd6140430a87b50f721c8473d87070a0219ac30a87b50f721c8473d870d17bd032e03780ca94e339c411d8dd08fe719ac04e8e608cd702743f98a710cd630f45d7466b94e219ac3f986150f721ed43118621175e198c3b48667014638543c78e8526821c825d7c6030c42182404e862309ea18943dd87b701ea18d434b8ca51c6e1edc3dc87bb19660e4c1c686d5056630a2335ca71013a1fcc33580f50ed22f5c5e886150f6a1ee45d787210a02188c3108e2b1c2914be2b5852e97af1884732466b975e29c43f9809d17ae2f9434b866b187b18843b48e6497cb0274473886b0f721ed430a8723057a379c3108625053239941528dba97af2ebc53887f317ca2f5c5df87410cde239c3e78d4f04592fc646a866c97af18543da87b90e42140425c88bf11aa2f5c3374be594e218543da87b9175e1c8428087f30c26107c5cc8553097222fc46a8bd70d2e19aa5ebc7b90f6a185439182bd0e4214043b4874323de18846f94b998e7e0cac3db8397071a0e1420d807b0626096c5bc8bbf17312ebe53887f3013a1cfc5d78bd118761e3c3dd87b70c12180c3108e850ed2188c70b84f509b21a5c6524bd18146198407a4baf8c6639a45d786211d092ebe3b4866f11ca223c3118e1709b20eba538c32b072e0e340f8862304ae1ed43db86150c2629c43ad809d03e2395c3108e1b1cd61eec3da86090c063a2427a84d917ae1a5c5e84a71813a185430987b70f6a180c2fd838d070a1614186875c8fe70cac60345338f1e2fc204ec32b013a301c3f9409d8fe614cc34b8613187a29c43f98533189a2ebc1c2838d06262f940d3809d06561ed41cb80f50cc2198c3b480a51776101c12b825b015218bc38e8d9a975f0e141c6831306561ed41cb8da3175e189434f82571cae2eea40fc83303cd14ce5f2809d0c2630f41c683850626311c203881f0a6531363098c3d103d14ce19587bb0f6e0e5c1c68c7318a6199c2998bb4988f184c61e8385071a0c4c05187bb0f6e180c40f927f18e631a4576874102f2368a5f2ca710c2630f43da85fb071a0e140e1831317ca207c5b44be58c2630f41c2838d062629c42fd81c30fe61eec3db8697170e2d8c3a186351c892ebe7228d73005601cc3128e5726bd27f63198e708fe7184c61e89fd175d03363f980cc97c32d7c5a8813314692ec63a08b68974b0cac1cb838d0a67189412b409d8c2630f41c683850622184c61e832b174a184c61e881f14e217ec1c286130c2e070c61e861506561eec3dc87b50c1a18243018397175e2f84136807d01ca107420c84610202027400884c70e420fe45d88ce30c421894299823b27492ec66238c4c975f29c46b58d97065639b4719802b00e618946e4823b26e129c63098c3d0c2e0cac1cb838d070a04545d88313175e38bc40f8a7104da2f847198d971a8e2e3c039802900f62f9490a841897cb3844719832b1cda183430483f919ce0f9464092fa97c32f845f24a718c26185c19587b70f6a1834304860307260e3403e841900224854230925700320fe4158862109fe31d45388c4719c6198c07a869d18b9311e623869d189d38be3098c3d17620454717807b0c2e)) (q (ReplayFast.packedGroup 6 0x17540e34bff8ada1d325fcc4e507592fde10a865097d7201c4624bdb83b2075c00a8bd5842601625e6cb99075d2ee646284b4976f107c1d74bb580de1f325ccd201096d2e3e2ea81c093fb14f44eac5d1056d23662c0841a916b109c6fd435b86b6173c0e1487180f2040400980a5015a1ffe19e927e8f7701f432d841a8f734c74389923e8f6f1c6498e47b58bca17ac2f6874306964de23c8c1150a361b2426747278b3e4adc91187770612066a36ac2df0da61cb2248c4450921153e2a782f502e5044e14a81128da3153c0b746118c821872304c6730d7d180e971878a8bf708fc99d921b0f550e6e31281f4872f0fbc32843938b021b2c20d800b09a10e3622b9302870b168c2d484d0865702cc056828d0221087610e82c90405027604e8d8c862f02744ea4315813a1ffa16cc09d24c90ae604e9278856f02743084237813a0e6a0f8c31506fe0c5a0a5c2b9070e0ada04ec8d9046e027432d814b1c0903d696483ac814708ec905409d97b60cac3da8397071a0e1404e80a301ea0c3c0f88e6d05b237ba0f8c38d070a27f40f8830f0d82027407a80a317b60cac3da83970c6639c46fb82d98cc60c1416c41f1871a0e1418781f125562f6c04e80f503e20cac3b483051bd507c604e80f501460cac3da8397071a07c4737866305b32f545dd41f18f721ed404e8c7901ea0e4c25786090c061b4427c8c66813b2f6c19587bb0f6e0e341c2830f0daa02746f5830517fe0cac04e8bdb13fa07c46f5830507261b0473786d5071a0e1418787bb0f721d048fd869718e102764fe81f10daa1b045ed809d0ed22fe204ec09d0daa30545ed409d97b61b543c98791071a0e140f8830f072612bc04e87bb0f721edc1cb8c730d3e1a745f58c5d04da02dc0708b6718b21edc3dc8c770e061ed430485fb0e4e30c428f82d902520b140dd882f10e11b561c6838513fa07c418786c1072612bc5ed832b013a1eec3dc87b51cda39dc6f78769060a193436a88b50a021c9c71982d117ed1b563db87b918ee39dc11b809d0656135426c86d51c2230249028c9b171e2ee245ac09d0f761ee43db8bdb13fa07c46f78305071a0e14187832b1cda1b0473b876918e60e4c32584af0c3208dc304860318ca12d427a88bf0762245c62a874b0aa62e620f8c1f11cf61c1445a81f1065639b43dc8397071a0e141878bcd17aa2eda45acbdb273e07c65ed878f176a07c445a4bb5872e0e145ed832b186a0c1434b838d061e1eec5ea8bb4872727f45ed832b0726301c36286c91876302c736878f1ce130ee6d68e8498170e4c4fe8c070d922f6c61a83050ed2302a61acc3b1bdd302e0f8838d070a27f4603830f07261b245ed832b0f6e0e5c12b8bb9047622d43c78dc8980f0e4c5ed832b13fa0e341c28e5d1cc230d43608e65061e379c1828c06872727f45ed832b01ea0e4c36086c91cca1da472e439387263474730439381ea27f45ed832b0f721ed41c9838d070a1b141878c451bd639bc18281f118f20acc3698c0a988b27f436280f517b61da49544c3b8f1e37da61acc3b1cc12b563358b8294cf309c533811b15a92fb60bc8af097cb0c149b449fd86562f947368deb1a9e0cac5f289fd1b252f9e5f38bea93fb0cac5f28bdb060a1ee43da807319060af439189fc97cf2fb43a08be69853488425b4be5846e0e7c04e861d17b62f941c68385061e30a404e832b0f761ee43db83971bde0c1461a87691cee1be46228c3d176931165f2823717b630d43b48e771bde0c141c68385061e30a43da8661188a2eec5d68741081a2eca622c7b9013a1edc37c832b0f760e5c1c68c3da55e095a61acbe517b637bc182838d070a0c3c614832b0f6e0e5c5ea8bb8985307c48dc4be597b62f941c68385061e301c60ac3050c6a377a603c76901ea1eec3db8bff8d2e31ca5f2cbe517f318d471b4be58f7202743db92a50df12f7e60a83ac97b731147224bd9847e1eaa5ebc5c506aa4a0a5eac1f104ad2f3e34e869f0ec12f363dd87b90f6e31dc3318c70979714046214bc595f62dbc0bb8c50977f31546294ba9975a2ae40bb8b20964f2a44593817d16392e8625d8582966f030405f8760961f040402d4a8182322a021ccc39918452c360cd81a115fb1f544114a7184c22ea2507c463110e37ea44fc56d1809183600e81f68877245c8d982310cce1d2a1dec309046508de30685fb08f60e341cb832b03e2095c04e87bb0f72193411b807708762e8444f83bd047646c4587489f88760cac11b8ba1013a1eec3dc8bff03e201dc32682071c66339c6e4802504764c9221dc09d0f761ee40f88237071a0e5c19582570c9a081c3db889f1cda372411d8bcb179a078c330843a913f08dc1958c07013a227c1d181f10f721eec3268207141e20dc31a8db50476078a507c077071a0e5c19582570f6e1ed48d988871bf6101421684230aa6283c17b8bbf0ebe395c5e7822e941f08cc118826f193208ec92a48b5865629c2454c88f075919ae6368177161512161828c82877315b418488a88733198c5d3409d8772190404e40a58026121204ec0a5013a08de7118e4e814b0ee4103809d0656183430186230c42189422d8237014a0e341cb832b04ae1ee43db8e771b923844213823b178e2f5c5e240a58c4a0e341cb832b04ae08dc306809d0c06188c22d8399084e029221dcdfb23a2) (q (ReplayFast.packedGroup 6 0x75497d81e7083e08d405847df99aa36ac41a8a5905ee2ac46ad9227004621a400187df008a081c10182bd1bae0a8c14b4ab183ae075450f839103a60e2c0aa81ef14f629a608f8a618562298252cc1d703a628dc0ea8a1f14da05dc6bf483583ae074c51b81d5143e29fc0bc8d7e81f307b400980191b76001c002883501f23354018815f1ab6296453482a31bad29a60eb81d302a60af49588dd694b3001c0eb81d301f236ec0f6801319aa057c6ad81530072001400c88350c1617f41c881d90716183c3028dd705620a8c5a38b8d017207f40718d3281f3001400381ed0032004c41a8a690072296408c80f915b22ac207cc1d303da00641c8838b01f202ec56740f9807209f417080f9162f1fe4420820a95b301cc6674acf85622d1a562c6210e66194252cc005000e07b400c801314d200e441a839103aa0e2c52c8cd2956307640ea87cd00064bec4488833083e0eb4058811d046a079a534c8350722074c0ea838b03ae37cc54d8ab114d207f40a98ad9025a0ac40ea8acf0546355a534c1d503a62a6c41a839103b20e2c0718ac5017e34bc52cc2b105462b3a41ac1d903a607540eb8cd102be00e46aa8153106a2a6c55881fd01c62964562483583ae074c668815f1aaa054c01c81d9023220d45c68b4703fa038c5f18a59817e34b241ac39107160ac20f6cdbb072207640e981d507160e541c18d0914b220d44d88a9b14d22c5c08c8df3168e07b4680489383fa038a41ac00714b220d40958cf703aa07646e089931a0a075c0e98153057a224c14e8869111e36ec684811b0759370600381d703a6296441a812b19ee054c00281d9017600c46798cc701c607f40304893800e075c0e98a59106a04ac67b815303b207546f389931b8229a40fe8ab0906b29646dd8d09072207640ea838b072a0e0c41a8de71326374467e8a69198e05fc00a8dc9000520d652c8dbb1a1207640ea8893132620d408d8d051a2622a44344dc99bbe3402449ca5914d236ec684839103b20e2c1ca838303ae224c6638bdb00c234046f98dc89127224c52c800703a6075c6e8815f106a33dc6f5815510d214046fb489394b207640ea889923be224c5348def1325224e44c91df112629646dd8d0907220e2c1ca83831bbe340400a8cc71ba237be41a8de71bd7344c6824ddfa39220cc1d6811d03c9344e08c829694d307640eb8207007201846634a599b76342400381d903a607540eb897b143e28dc41a8ddf1a0a29a452c81fd00c2291466380331bce37ac1688cf71bde1404686850b1a261b2426784d51c0138169d788929c034bb444683ac9bdf4aec09f80b9101633cc44c8dee9bd7348c31b8d0c9bcf05dc67e4c55864a0ca46904835800e074c0eb82bd02a633dc62a92c1106931560e981d7026a04c451b4835800e075c0e982bd02a633dc6f58dbb1a1220d410981ed198e057c0228a610fc2047c62a4835800e075c0e982bd02a633dc6dd8d09072207641c58395070634046f9897b146e379c09c8a7d03de29ec08f81e5106a20ec44a8df78f9202e46f78cf29be7046c08c8bde9bdf00140ec81d301ca118c1ee8d0c9bd7074c0eb8b17025a29126efc00503b2074c6ef41ef8c1618140f74de783ae074c51b8a7f02f233f26efc261017e038c6794dd183b207540eb8993143e00e45588dc99b8207f40eb81d5143e074c54d800702a62b640968cf69b8307540e98a9b03b2264c0028dc09b77001c00281d903a607540eb80170036331c6dd89931536287c0af803919ee2ac40a981fd1b83038c6e48ac49b77005c00d8cc71b82081c6dd4dc1802e006c663801d000e00141c881d903a60e2c0eb8dc102be046467b81530562276c5a38b8d03fa038c5f18dc9817e33ca6e0c01b003a37226ddc01b003a36ec6e08dc987060e541c8838b1a02075c1588d05054629826e0c39103b20e2c08c80390562276a6ddc3910716075c522811905622e326dcc21b19220182639c4a118e50bbe17782e7040536d630a8619066e0cec3494037900a223c3e48125006e0eb26d6c01904a207ea5d0c5a10b922e826d1c56b09710976135830c84b309641c4825c9b370e3c1c382e703f207cc315825a8fbb0a0424c86b48a4f0b9429d81690fba03f2291c5270bee148a6cbc421084a23326c9c39d073e16bc3bd845a8e5b0b943964d8d8bb6071a127c56b096d09361278249046d091e123824d046d35ce14380ae9ad712d490083ac9a9f0d8c2e9871f0f51351e19d89209a3b4adc41f4d198cb64912681c2cb0409339e28584b499c713941d681251983201c4484a8b842a3284545810d0956193a659c019042a32840fb8a8b048e193c2558110994b12949c74ca184260054312933903f22d5464ec20306be0b9c04e4c998c6207e2648c2eb040531f663e8c8f991e11bc2389102991f44542359108991316943c44c8183da080263ecfbd1f6a11a47db4c77842a0bb41014c758c5e25a2639c28701b2043a638c4d91799319e3af87650d861e2a491c01d0c62248c20d93910a8a172c2d0849d056d30562e48c1498cb17549c64c5d8ace4bba62cd39d0ee9315644483ac9037206c4574c53802a084c628c1f7066e07e2627c015257d31362eb87a6988f0f941d54c458bae1ea261dc509248d30d62c092fc9863087c1004c158a7e0c5a605c88b110e4a82603c36102a2) (ReplayFast.packedGroup 6 0x10dc9328b6b0c8e2dfc642892b0716181493c878b0de6046c5bd527b8586046490a527985860c7c0bb8b7903a6075490d8b8311421dd436986630d9e2d3c64d8b26a4cb00ec24b9257832203fa909c1d30f661ec45bf864517012c2e35f8b7e90db142c25c42c3a42a07541c5860505862c2c3c5886d16131bac3748ad3023a2c0a436c1d505862c2c90a8b0905ca14ec4364c3d8e0a1e5a436c1d516121ec4302838b0f161b3c0e98aa5069207644ce81c90c1e0e5431087310d7e24445838281190a0c7418d8abd187a2b4a3b6c5fd07061d4450687a88587074c0ea8aa5069207644ce92150c1e0c841618b0905ca14ec3b6886d0ece1d7c29d82e50f5e17f40e48383190a244439787030f511db60ea81d316f217f41c18e7324261e9438e81d303aa2a942e287af03b226740e49255160e0a0424c8c8510ea24443b68730a4ab183c1ca86bea4271ebc0ea81d9133a072430787030e5e2444642886d84f20a0455e9351160d0b0e3b3921505861d7c436495f8dda2c0a436cb791ce607540ec899d03a621b458386610cc62f1455e822519de00ec01c8af70c922aca112c1d90c1e18140eb82250c920fcc9098058844b07641c5839503ae018402d822512bd21b60ea81d9133a075c32286431566018401c8cee858717f41c187a906421ebc0e981d5154a0d240ec899d242a072430783950e061c5c56e812d05ae1afc58382810606321c43682c296f317f41c1873f0f4e2de2928c1d903a626bc1408b62a48f074c0ea8b6502f22bba5f6c1d303aa2fb2912c1d303aa075c50e8179146948860c881a0a43f2c240bb8b80a43705dc2cf8b82a42b074c0ea81d7147e05dc51351ef8f620b9429d927a96f318141c5873f0f1207640e981d50c1e1c748dc91b713da47bc90a827905022de49a88c68a42b0754575860507161cfc3c48c6d0b3e0cb40e98b610b8a0d540eb8a6f03b227b43d681c9242a3214499879b243631a43828c6b0c86312c24b853910e9486e0e48c8511f607643ee89eca42b074c5b085c503ae29bc0ec89ed0f5a072417082e5172231ac3228c690932192435a8c4b11f214e446d51ef83a6075438e860507161cfc3c491b9236e183c1ca86bf0d2e31a28e9c12d05ae4b440dd51b983a607543a3874315a946de0e981d50e822fb65f68b66a363006c0564e8d9b1233f42168d909d1314249724e85823e0eba73dc129095e045a73bc4dd09b6432a5e8cbd1117d39d611c81e29ce307340e881cb130e014c54d4e6f8b92147a736c1cd03a201a40454e6b8a9205ca734c5a7034917560a885d50385399603687cc89e313c427982b69cc3111420d4e5f847625ea72ec0730f99395e03a92469bef01c46fb4e4f8462480c0f34e458a8615242654e37866e0ac2719c6c1276138be36386570ec9381670283dc819b03341194e239b4615ac9284e1b8836126c20e4e1780ee4d5a70ac6570d861dec3b14e11802e0f02707c5a308bd1c36034823f085a1c32706c3a10d8a4e82700c7c71006477c093817d053537de010846f23b537ce45784049bdf136c6f5c3ad111a47cc6e44de78bb61e9222ac01b08a9377e22384169ba3196c99049fd89361b2c1c286cb25fa27f42684dc989b612da6e0c23923ce079c40188389b77004c8db4d57896e487c3a54d558922172c20d4d3383b217f40e9860f08f60392680c2150c9d2f8e0ec81d50716183c302839508b62e360588ad904ad2d1e12181e295fb18d468d4ad983b2075400c80ac959f0af49b74a478546136c8fc49c3938600ec5234ab180d233cc0368cfc94ff136c5e64a778c1e1814966861d0c3e1182536c1d903a6039252cc76909ca0aac36f4a459bfa18d47074a3783b2074c0ea8007148927ee3ef81d903a60754031806f13f601cc0348cfd14b2182c0ec81d50716183c1ca8813146e095c22680ad00260fe40198d7f14d3360c1f28cce946f07640e981d5146e02c252cc019148b02b451bc40701c927ee0398d2893f301dc0378d3a93b70a8c4bdccf90535224e31a8d3691130f94019483585460a6a3efc07700e6362237ac7330df1097603b80691a2107b671386351cbd03e60e981d702aa354205ccd830c6e3672019c60b03b2074c0ea860503ae001c6dd81ed003200cc4c9897b1362046c08c89f313b613fc37686f30dea1b3c4fc89fb05ca14ec196859f017207bc4fb817903364d3441040b983b2074c4d881d712f607544c9815513ea04bc6aa8d5b1be6081c3284045865a1dd2019c1ed1b76074c0ea81d701f2287c51b803302ea35fc0eb81d301f228dc0ea8a1f1b7607b40198175003235dc07c81ed0026006402280b9075a224440381250546334a05cc1d703aa097450f404583ae074c07c8a3703aa287c6dd81ed006605d405c800100320e441c58a69075a222444887e1100e0114092827d064a077452680a714ee1674249819b15fa03ea12ec391071629a2019c1d703a628dc0ea8a1f00260064003800503b21f7c12e8a6d02ee333c6bb88350066008c05d8a451aa234a4449815284bb001c00c80130fbe075c0e98a3703aa287c0048a5914fe05e46bb8835000a07640e9838b017634a412e80e2906b20d4001811f275d29660eb81d5143e182c3028a59023e29ec27b84ff097e188430e875914c30e2c1c1830e94b30e441c581d714c120d6001883303b2))))) (q (q (q (ReplayFast.packedGroup 6 0x252c0eb8a130bfa07241c187a90ea21c0c30e86e10dce2a84554858f23dd089616181af030607540e9817d1296075c50985fd071618141c185b70b7616e4551871d153e1ea43d3871b0ede196c30e87630f161bbc378811d9542047454a41af83b2074c3078395035e26bc11284990d7e2d8a112c60f072a1afc1619225044a491c29d81c903a607540d78a990b2a20c4561871d0b76236c47c81d9135e2d8c34b87dc95870b0c9128225248e074c0ea81af153216542fe81c907062b0c3d4870323dd2ba65f7925695870b0c0e981af244a16dc2dc8b5f16b6074c0ea8a9912aa17f41c5860507061ea43d3871b0ede196c3b1861d0f161bc4335476f8bfa183c23d436d941a1e2c3b142259062074c0d782c303aa0db43b782250b6e16ec5af86550e3920c60e981af12aa2de40ea838b0c0a1eb43d78cc50e3a4a0c5b3476f83a606bc16192250a6a14e45ae8b570ede190c92881d306da07644d78649162a00e41708b1701fd1dbe0e981d9135e075454c860f0c0a0204042883116b10db60e981d9135e097e24c849716c6190c5ab42258586074c0ea81af153216540ec89af244a072446d85f312522fbc1128b630c8a190c58a8b5704fa4992112c2c303a607540d78a990b2a07644d7922516f20e2c30286ad05020894367878b17da2284330866316b22c9c1b68b5d04be19ae08c8b4484bf074c0ec89af07220e2c12f808101fe00e415d81e91629097e1c5860f0c0a0e5412f84610c4a07a41d8864e86db074c0ea811b153108960e981d515320e2c302804516ce1e2c374811b16b906be161922503aa0e2c3028179035e1e2c112924706d71ba43758ae705c70474566422583aa0b0c0bc92550b7a074c171871d0f5a18141c581af0f161b3c3c48c670cb64894172853b0c261cac0ec81d513222bb424c81c90c1e18143258731121e236c2c8858f15c6471457341af83b2075416181791322495457684990502074c171871d0f5a06bc2de922516f207245f6875f0b2639cc3318661156e2b8c112924705ca14ec43a88db0ede243c398422583b207544c8822519de00ec01c8ae10c922aba171c1d5058605e4307839505c61afc57642e3835e0b0c0bc85fd03aa0e0c3d487a70e060dac923836d0b262bc43a882e286db0b0c91281d903aa05e44c884990b7a07248f7436b8bfa0e0c3d481d903aa05e44c8849905021ecc2de922503a607241c5860503ae49e432a8ad702b22ba409682d71ace14c4399878b1ada4d2c5f642e383aa25341c586050b26163c5788ae70dc21e2a0d7c1d903aa0b0c0bc8991244a074c1b68355035e06ac1a8834f0e3a2b0c56b925524f22bb492384990a4e00e40fe8aae85870b0c307839505c61afc63442e383ae0b0c53782e318d614ec172836b03aa2bac0ec89ed03a62d840e4838b0c0a180c33587890f162cec0c981b29677258c0e98b6103aa0d543b6871c836706cc24c8281032a21d20d9c2810365180e14082e5065a180c0d9c1b303620df421b92208c070cb42cf8499050214ec17288750be606bc5f7922085c70dac16181d714de075457581d913da074c5b08b790c160e440e4838b0c0a2e0417182e105ae0b745c88c2f180a191493c8c690e3a12642e286030f161cf4324866b0e06312c2cf853917ad180e0eb8a6f03aa2bac0e98b6103921b3c37686eb18c219ac2cc853518b10dae161896303a62d845bc81d5071618143d687af198a1c7433587510c050b8e161921317020b8c0eb8a6f03aa2bac0ec89ed03a62d845bc81c9071618141ca837d24ce21cc21b85eb256e21046258b3b172200e408d8c6106d61e2c33586430b3e22841068c6903b6126433180ff1766020412f4b3b8586484c5c082e31675484e0e98b6103aa0d541a7871d24f230ba5c0c1d505862bac0e98b6107161814192832d180a4a1c3354b3b83ae29bc0ea8aeb03b227b40e4837d0bd6192462545eb886e49921b5c6cf0dd219ac2cf877485c707644f6827d05022e443228c6885872de40ec81d30392075490a82c302ee0c7c4dd82e30bbe17ac2f285350a6214e429d8b7b16fa2dac5c0836b0caa1c7438a8931190a09f41408b190c8e2dfa498c1d305c2192458c47158c160e440e9893312561e5c381873d0d9e1ba493d46558bfa0e0c38a87a886d7074c0ea834506962d4c93c871c85c7074c161817703b226ec18f9215072207240ea838b06d62c6401c827d05c224c438e925516fe1ecc24c8b0b068a2d4c93c8b81032203fc08c87f9169e4964420873105c61b3c32a4b0b85c209f401c837d086e495a498d21505c207640e98177137609f401c831f0392183c1ca87ad06960df40c8843701fe1264585436b83a60b0c0bb81d9137648545bc81c903aa0e2c302921316760dac16b82e505ba2d4c5c08b4f0c8a2dfc24c92790e3a1e54381871916fa16fc3cb893111b6486c943c6eb0f151e560e981d502ee49e438e81d91376126418f860b0392242498e921b17061d7c3678e8b0eea249c4948a8311b61e543ee52798bfa0e0c38b87a896770b0c0bb81d324f20d1c1a28b3b03fa2d4a941c76d0f1549e6161817703b2074c4dd860f072a49e41408b0aa4f30b0c0bb921303b2074c4dd831f242a07241be843724ca2dac93c8649170149ee3ba8b82a4f30b0c0bb81d324f62d3c90a81d913760724909831f06fa) (ReplayFast.packedGroup 6 0x1bc05d935e806735fc305860f14d20fe401940f3881216f41a483fb035e364467e806901e634a40dc8829119205943df816780fa07640e986d482cb164c3a2857281e706bc67e8069081216f41fd8d91017e03cc1178851109247d4470866f0e8a059432d8da082cb368465f839103920e2c1ca83830ece164c3b185730d861b2c36388c71b32362c6ce887f09ae140c25a40f1835e07542048d91197e07241c5839503ae1c6c67e825b00d22ae45278bc1175a16542de8349063e05946c482c30e7e1eec2b98d291196232407880f3190a059c44042c3871618143c48da10e8a2f1a0b2ccbf03922cdc0dc882d18ae1f543a8848d058621fc1178165109203f447082810cd91d462008761114a22bc13988e10f9a19b4018849901f91c6e0ec81d507160e54058825715b201e403d8d29166e3622373c5fd07061e9a355c6210e66192a34bc6210e661932331c83d252519863198d9c88131b9c34b84090cc20e7c302838b2505198620486970dce06bc3a787510c0a0e2c3c58d9103b2075430786630cc208d411d823f1aee33f447f8d930161198e6c48d91084e4b346bf46619b2a362430787750f3234a403c937d14d91026204871b063e1a5c37386ab03a606bc6c885fd03b20e0c6ca87a90d8e1d8c32d8d890cc61dbc33087751a521e643dac07914da118c36a87608f33074c1c5860f0c0a0e5422f825b16411dd623782650ec11dbe2fe81d903a60e2c3078395170626fc595859504b6020458680b708de12045bb4663863e07640e983950706198c113823f170626fc59f859523c62c323b6c2e50a7649f238dc40903a62d842ca81d9135e255434b86e70d5606bc6c885fd0c1e18141c18d950f520db432d87511b122d9c19686610cc62d645cd845f08de0204586436d8d8e0e2c302836c8d2f1b9c3558409035e074c1c5860518ce365432d869716d21a7c3b68b308d2f074c0d786ab071610240ec839507060c7c38d85950d2e27043b7826d016e2c34040808304b62cb23b7c1d307160e545a08227165a4ce412b46978d2e36523b6cd950d3a36240ec81d3072a0e0c136876f136a29b403c8cfd1d1a020c5e7471b9b2a074c34b8b848dcf06bc0e985fd0706368437386f18f4e1bbe37787450e862e12377cbb116c11b9e0e981af1b4218141c587890bfa0e0c5c18b670e8e1e9c5c542c384c207640e9846305851aae0d781d30716183c30283950d561e246d086bf16c62dfc3a28b868d57074c0d78d9107061b9c377878d0e36098492a8b75188a365437886c70ece1aac3b188eb11da196c8e887cf0fbe36248f584008e37074c38d925516791c6e37786e703a617f40ec838b0c1e0e541c186bf0f522d8c5ba86c70de21d9c3b1865b0e361202377c6e7035e074c2fe81d90716183c302839518ce1d7c35f865b0ece2d8c5ba87df09021bbc59e871b81c6089c03c825b16511bbe6c48d9103b2075406f86ef083e109c74691b11afd1bbe200921911491b9e0d781d30716183c30283950706118c37786f118ce1afc6ca865b16fe2e243548d89167a0ff413686e716e11bc630783950d7e074c1c5860512ba4a0c5c342c381d20b0a377c463035e074c2fe860f0c0a0e541c187670ebe1afc6ca87a916fe1b1c3b1865b1b120ff42378b711a521b9e22f86e180f229b2204c1d303aa183c1ca84090d7e2a9a204c1d303aa2a9454c81af1b2217f43078605070636542048aab0e8a19843318da1153a2a443af87a90d8e1d8c32d8d8908be026c370846308de29b469446e18bfa07640e981d50c1e2a7c3b084810dab0984071440983a607540d78d9512960e2c30287890f161db434b8aac8587030c6944225a56e1dda0d7c22503aa0b0c0d7818303b2074c0be898724aa2a9c24c82810f66252c0eb8a1316f2182c1c8838b0c1e1814370878b1556164c19086d50e3a1d7c1a58e731cfe198434e8a9d153e1b9c29a85310a7214ec5508aa315362aa41d8873d0c7a1c44204845a8dcf074c0eb81d51426182c0e4887f10ea24b416b82e50f2e2a5c554870326391b560ea82c3035e060c0e9817d0daa2a54302838b0f162aac1908593044a07644c39255154e126414087b303ae284c5bc85fd0392183c1ca83830f521e9c37786c70ec62204468865b256e1f543bb86610cc62a74593845f04ae02040f480ff00722a3a36ac1af03a60b0c0c1817d03aa18141c5878b15560c842c9822503b2261c92a8aa709320a043d981d7142617f40e4838305ba1b9c3d487030dde233443a9259068a1b5454b927915511bbe0ea81d303ae284c298853b1546195455446e7858606bc0c181d303aa05f4302838b0f1649545538b790e3a1d7c34b8e7e8dc308940ea82c3035e060c0ec81d302fa261c92a8aa709320a043d981d714262de40e486cf0dc22aac2c983210eea24a446d85350a6214ec5508aa315521bb432a8a950e3a0b743da46e18d9e08940ea82c3035e060c0ec81d302fa261c92a8aa709321ecc0eb8a1303921b8437586f315522a84172853b0b1e4d3446646e18c0a0e2c3c4822503aa0b0c0d7818303b2074c0be898724aa2a9c14087b303ae284c5bc81c90c1e0e541c18a9506360b74370871d18ce0d2c32d837d190a10dc49987990d3e2a4c13680b70342020422f825b153a021c59346e183aa074c302838b0f121b0c0ec89870932)) (q (ReplayFast.packedGroup 6 0x33f40ec81d303aa2eec55b8b1d016217141aa8595083e11346c48b9b166e123441340b59b420c1407c80cb0cbe0e441c581d7046a09e40b1841f02ca33f422684571b1235fc2ac80f10652066c4118857048a076c15182b114be0a6c08d80b481e307546d0839107162bcc3a08af101e235dc15882a3159905960ea8163028e032c313808315e625343a08af10cea18720b1c23503b207540588cfd010e020c57141478196189c0ea839103b20e2c1ca83830c321b043628d791b160c142b38d89028e08d40b180b10d26106c67e8005047235dc37181fa82c70e0c1c58391072a362c30581d50c0a11342228cfd1afe020c27b84db15cd051e0e983051b3a032c30585fd03ae051c20d844d19fa158415e82c11aa214740ac414783a6075c005806311060af416081531aa103e66d080f91af207640ea81d7060a25e44c8811913b103e61c581d51b42076407c83b503ae24846bc830512f2264408d89ea81f307546d081d90716075c4ce898313da282c3a18a0901f2248408d8a0481f3075c0ec898303aa267408c89de81e3032c1c586050f0e189c0ea8da1072207641ca8383016236b400c844d12421b8c0558d890016159c2688d8a8197183c0ea814703b203e411a81af1b2208ec6bb8019015601ec03c85fd02c612040ea80f9046a051c0ec81af1b2208ec6bb80190156018c03d8d890162107c20088a70fda01e4694823d010203c420481d7140627a44cb897f0b7a0d241138595033620740658c57025606da0b1c1d5035e051c07c823503b2364411d8d77003202ac03c8d2900f60db46c440f9828e03c40d781d907160e5407c825702ca107c56c807b00f2362469481630586280c1b6c46b1b05058e0d781d5028e0e2c1ca80f904ae059420f8ad900f636241fe8d910856108c04080f1081232fc0ec81d70586265c4bf816313d10b0e1c5839501f2095c0b28147083e2b6403d80790bfa183c2404163869216f418f819b11be207462b8163036d05961c5839501f2095c0a380f1035e07540ec816513ce27fc56c899500f60b0c6c44165871603c40d781d90c0a05943c48da106da1b9c1dac3b50e8a1d044f843b593de1d1c508436d835e368407881d913da06861828d7882cb05940d0836d0fbe0ed21b6c0f103b224e42fe83830cb60db43d443b582ca03e40a3809b035e36248eb88af0f9e08bc6ca826103b2074c3ba80e31a51068607881af03b20e2c3078605072a319c50586bf1b2a196c26b8a0682cb03e40a3838b072a095c07881af02ca0ed40d044d7979e36221dac0190c1607640ea860f0fbe204c6bf83b514d20fe44f241a183b207544c881d712f235e4118884f23be046414d4165881216f439f8147010203c40d781d503b2075c1a4816512da165418f81a10335059620485bd0e7e051c1c5808101e206bc30281651b12196c63384d70b2a0c7c0cd8573118e207226bcd89073e0d242de873f072207640ea838309ae15cc46587d9036e04a4097812d1336263c38f82d289af07640ea838b0c0a164c94189a282cb0e2c1ca80f1035e07541c881d90c1e18141c183fb08b60b0c26b81650b26163c2aa89a31332362c277878a89af0be46bc4165858610242de8409069203c40d781d51b2232fc2fe81d90392183c1ca838302ca315c35f8d95133e1dd45e786af0d62474c4d2887f131e1ea4298871f133505960d7816508110b0e20483490b7a051c04081af0b2a0c7c0cd881d18ae05960b281b881f3051c04080f1035e075420481d9016227244e8898b083e0d242de80f90b2a0c7c0cd873f0343207462b88c7037215cc0b2c7751b29051e07881af1b2207641c5860f0c0a0e5467e825b047e051c22f8e8d1395051e0ea81af01e20e541c5825b1b2233f411f81d91392274407c898b03ae25cc1c8865b0232046c4e389cf26c20ad207cc1d9071618143c48da10e8a274a078c1af08123644078841f01f236240a3807b02ca33f4667843311e235fa0a3c41f03b207541c58605072a0e0c20d84170cb61e246d08c4d171a36440ec81d507160e5467e825b010a08fc0a38abd0e822afa0b2c07b00fa33f40778d2881f3107c6c881d903aa0e2c1ca83fb00ee109c7468d7f0162006c11a8257015a18c403c83c31a5202fc117884b112a35e403c8d29018202ec05f83df001618c400d8d8307ba140407c821502724d52078c1d5035e36440ec860f0c0a03c411a823b047e35dc67e8019016202ac03d923b01e708540fb40f1835e074c20481d90c1e181407880f31b12117c59b87b51a5103ce0ea81af1b2210240ec838b072a03cc12d8081102635fc2818ccf058616f426b83fb016e059c6c18c47111646cc46a822d0cde19b40b281a117de232a161c1af03aa140c6678d9103b20e541c580f304b6204c6bf80810812182c30782c31b0629a41fc8c4715ee222c46a866f0cda167c586831f1895140e1ca838b01e6096c12b80f1014e0ed60ec81d717a903ce07881af0812183c302850319fa1184034871b01e60ed4118885103ae1d8452543b583ae292c00b83b5199e00ec5d5471b8a0633f403481d714aa1c6c0b387ab10a21dbc00b83b5199e00ec5de476f83ae29543b0c751199e00c43e4475183b2075c1f9805a8e3701a469480bf01761b5690387aa8a0707640ea8081102601ec05580130065135e69482c3817e) (q (ReplayFast.packedGroup 6 0x5dc90a80cb0cbe075407d82d705ca0b745a982c5169e49e438e8197076a486c3af91b9114224a448f892d033216fc5be871908461e5427a419983b2074c05a817502ee26ec0e488db09321e5c27a87030845065e065860b0716181448486eb1c5e1e1a07dc1d903a602d40ba817713760c7c90a80cb0cbe07240ea87bd24ce0df454185eb032e2c2c07d819910ea486c2ce8bc50cfa156427a4199816a05d40bb81d316322dac065865f03321acc32384f4833302dc0e980b502ea05dc2fe860f08e6120c5b940fb839205d418f9267032e321449587bd0faa07640e980b502ee26ec065865f0bfa07541c1819901f617740418085164e2f1434483b50eee1cfc378419783b2074c05a817502ee26ec18f80cb0cbe07542498499178a13d433e8681076a2c9c041872682eb02d406581d903a607240ea81d716c229bc4f6817503d206bc0f082c50f6214ec0cb8e150dce1c741aa81b3091a31a20ccc7bd10ea1f540cc80fa8c071e9c16187a889af167c3bc448d8f62197c471873118da244433f8c8504f22eca0f0c1af03d205d40ec89ed03ae29bc05a80cb0cbe072490981e11986156463486450c862e44030803919d1078605a9213035e07a40ba81d913da075c53781d316c2032c32f81c903aa3854373871d0f5a07846348281036632142f28535125631843bc86e918d907860e981d5016a032c70a86e7091a1c720d7c1d714de0b9416e82c5180a06bc376811b18c106be0eb8a6f05ca0b1416b81af05c22e441bb89630196182c1c586050c8a1ee4634878703c20ed2192c6cb0c3907a6367819683c3167c3d7817503b227b40eb8a6f03a62d8405a80cb0cbe07240ea860309320b149098cab11f223ec5418437190a135c16b8b91035e192493c8c4b0e3a14e42e288d0832f075c5378197023230120cbc39107160ad20bac0b503a62d840ba81d913da075c53780cb06e60ca40cb8325065a2ecc6028c6d0cfe31a40f4803903c22e443678c9a83d307644f684990196197c07f8437272907865d980cb0cee30140ec89ed03ae29bc4b18039007600c45c88c4b0f9207a441d81e10c221b8c6e546618ef2124c9ce4559850212643e8452183aa07644ce8aeb016a032c13c8281157a19fc27a442b8cfa46da1b5c49911d232aa08ec0b5023a48940658e150d9e197c0e981d50dce1c741b581d303aa2a641aa85bd03b2264491281d717da46dc2c98771123e249c4968a830f2e1c0c6558aed0c8a190c2158aae823b032c70a86cf016a197c0ec81d303aa075c0be8183130e284c373871d0e8e16ec1a5811d15560c843b9891f124e24b454187970e0632ac55386450c8610ac547411d83a6075c0ea8a130dd21bac08e450383a6075405a80cb1c2a1b9c38e9215161246e227ac1d303aa2c1c0bb8b7e8847074c0ea80b50bfa0e0c3d2871d242a07640eb86450c86018427a8423007200fc4fb44f583a60754559817716311236399848c89af00e417080ff032e3212246c1d913da075c53786450c862e44215c0610072108e6778ced0f1e3392162c0b5058a31aa204c27d00720b843de884304190ed605a81d303aa2b521b6c60b07220e2c302811b02320ad427c8c0086a7479c4008002858b074c0ea921e835f02d40e981d5185e2d440bc8ad6828f120c20a40b58196051c67e80b50cae02e43638763058607640ea800d001206ba161c6c7247d06e615287cb096906be0558689015906860e981d7000e05520b3c07b0835058e305860509f1051e0b380b5028e183c302808108ba0e740b1414782ce362406580b51c2a06bc0a381a0835f36643058605073a0e846bf84f5085213944b241a1816a48fc0654167819602d470a8657073e059c20d800b247e182c2fe839103b2074c0ea838b072a0e0c0eb86cb0d8e35e46c58d9d0342054c6a885210582143461b8adb010a27820d0c38307160e441ca8d8b1af236640e981d7057a0b4c5e5815482cf0e7c05a816381f2051e36380b881f3032c32b87630eca03c632b868324e902d60788da10bfa0e2c30283830f4e03e405a8787028e059c5f3874702c5059e6ca85fd03b2074c30782651a5203a40b3847a82c72f9c3a28bfa828f36543308d991b2a32fc0e481d70e0635e41828be714de31b4637835304e61a7c3b58c6904021db43228c6a81e30e2c30286e7016a1e1c07c8da101e207546bc83051b320984065860b0722367439e814715e631ec63c81630da6213c8ef8709052d051e0a38d9c81e3074c0ea8da11af20c1437380b5071618143c380f904c2032c1ca838303ae1c0c6ca826d016e03c40d085bb0e821e4c5788a7316ce06e40b1882b109e21bc8ef8d13025a0b5c16241a183ae29d40d08bdb199e00e410a8b92834335e46cc83910716498c6bb4163845a08cc0b180830fbe113467e40f18dce31bc6d0878d016a06840ea83910716075c5758a6f02320ad460240b59b4202d407886c11af236741828c6f028f1e3c6ca40f1816a032c31380f9028e258c078861d0ce219cc0b18bb2828f06846d040f1819631bc63489630c3a19646c48d950d3e1a7490640b59af2368407c814701960c1405a80f100d208c48d982c3035e35dc3e18bdb199e00946c142c38c4e19641cf861c81e30c140658cfd01e209446bb81af047b196403d844d083506be18287df02cb08c4970884e81e3) (ReplayFast.packedGroup 6 0x2ba42f9419983a6255408e80ca830b0dac5b1411d8bfa0e0c30140bb81f202d4065865f03b2074c0eb80bb02f205f44d78a3516ca0474324864516ae2d8c9288cab0bd623e208ec0f9016a02ec0bc81d302fa2d940eb8a35162a047408d8b5d0dda19aa08ec0b501f202ec0be81d703a605e451a81d9135e00e413e8b6512aa032c32f860b0722075439e825f023a03fc0408083010a2c9c5ac86890cf229dc5f6870f0e261c4436386ef17c205646b8411d83a607644d7860b04be075c51a803904fa18143fc8437113a23e408d86b716ba2d8c3218b570a72215205dc0f9016a032c32f81d903aa066408e80bb030a48944c881e1035a126424b8aed0c862b820d6c1d903aa2644557803904fa06b407e41e183b207544c881d3153206ce05b80c115ca17f43078482835b07640ea8991155e00e413e81d3153216f430581c90c0a075c3fc843717de227447c86b715da190c0308ae1197614e41f585f30746163c27f8ae6830b0e4407c811d016a07640e981d50716075c0c1898714262a3c170827d00720614553864300c22a6c6728ce9035a211410681db05560aec54a41ad83aa07640e98987092e075c50985390bfa183c21b887701fa0fa405b847109062a7a0c2c1d303ae075405a80f90306284c0ec8987007209f417080cb0cbe32ac07dc8fb1872082a05dc0b501f20664065865f01f619240c281d903a607240ea922513222a645768ae1030216f43d98281093232ac29c803b11f210dc43b88db01fa0fac2c8858f01764c220c2c0f9016a032c32f81d903a607240ea81d7030a060c4c38a13154e2a6c3d98281093232ac29c803b11f22a0c21b887701fa0fa41f580290f9a22440d688d10b224c7a0d6c0f9016a074c0ea85bb0b6e1c7432a8aa28333074c0ea924703062aa207dc1d501f6191457740fb81f202d40e981d50306191455440f9816a07640ea80fb15d6267407c827d05022acc27a81e101f603e405a81d515d607644ce828109ea06b413e8ab304e62b2c1bb81d3154a075c513853b033205a409681fd15b9066607d80f90a420ed40ea81d9133a09e455e80cb016a2bac14084f50d022bec2cd83730cbe203495b81990eed06c60d481b10ff605a20d6c1d503b2267413e8ab303ae289c01d864715ed03e60e981d501f60c7c07c41978a760b946cf417f872a0e0c13640f981f2075407d8aeb016a074c552834903ae289c0e4838b0c0a05fc39f82fd0f0e1b3c373871d0f5a140c162853b05ca4d34439417f83aa03ec57580b505f6075c0ea80fb144e03e40ec899d02fe00e4559803b15ee192416282e50f622bac0e98aa50692253c06581c906fa21cc4179259032e195c0d6874f0c2106b606581d501f62bac0e98aa50692075c51380b5072207241c1871d1c5e17140dd91d3025206b20cbc1d703aa03ec5138ab315ee192416282e50a760e2c30287870d9e1cc20bfc0f90366075407d8aeb03a62a941a481d9133a032c3058391039203f421b819703d20b1439e817f121238545698cc506360df20f4c1d503b203ec4ce81b303a62a940eb8a2707220e0c2938129025a06b61698adc832f07540ec80fb133a06cc07e87f5125a10dc57581d3154a0d240eb8a27016a1c0c0cb82c50a4e04b409781ad15ba2c143cb871f0e39065e07c81d501f62bac0e98aa50692253c06581c902fe07a41be831d06362af456986770d0a065c387861c83d3075407d8aeb129e02d406581d30f661eb466284f50e3a195c3a7867b0c3905fe0eb81d501f6289c16b82dd15ba2b4c93c819681f306cc0ea80fb15d602d40e98aa502fe0d240ec899d076a07a42ee859b0b2e2f14581819901f21c743af84230a6203f43fa8473125a38f2298c1d703aa289c0ec899d007600c457b92fb091b0ec470c44738332075407d8aeb076a0c843d781d3154a0d240eb8a270196197c305839103921fdc21b92b706fa1dcc17286cf0e7a0b12211c1d303aa03ec18fcaa503b226742fe860f016e03042418b0081f307540e980b5076a07a42cd8bc501f6253c2fe8383063e2c0462287a70d8e03e218fc1d501f60ed40f485971606074c05a859b178a177457583210f5e06cc552834903ae289c0ec899d039203048e98add24f20b1417287bd0faa03f4017803b194e2bda0f4c3b503d2066639f85fd0706074c0ea80b5076a03ec0cc8aea83d3075407d8aeb06421ebc0d981d3154a0d240eb8a27016a032c32f860b072207243bb891f125224ac4968c8505ae0b9416e8add058a2b4c93c871d0b8a1e5c46d87030a6a257c39e41b383aa03ec57581d3154a0d240eb8a2703b2267405a80cb0cbe07242f785e7092612645e284f50d0219f41da928903661ddc4958c8505c20b9455981e18c8a0b120d9c0b50bfa074c0ea83830e7e06663a181758f4e1c7207dc0b502ea06640d9830101f506ce0ec81d3016a05d40bb89bb019607543d987af09ea2e0c33e867f16de02c40428cbc833307640e980b502ea05dc4dd80cb0bfa07541c1827905022c9c27a86730cfe06643d387a9035f1b1c3b1419983b2074c05a817502ee26ec14084f50196075413c8b270cfe0ed43af86ef060637e207dc1d3016a05d40bb831f242a07240ea838b0c0a03ec2ef85e50a6214d429d853916fa2dec1628b6b0caa24c438e8c850e2a1cfc8dc86e90f0d03ee0e980b502ea)))) (q (q (ReplayFast.packedGroup 6 0x1e1a08dc01904a207da07fc2750d6903e635086b481e309ec08740cb8b9a1e9a05dc2e50e5d02d605b8482807717f40e981d50706032c05a811b0e3a00ec3d387a90cae06ba01dc1d303aa02d408d871d01f200ec0c1817d0196047407f85630bc2177405d81d714260b940ec898712961ec432f81c90dce195c3a780f10c3a2a743428b27010e10e445b830102e9047639f86e681ff02d401d830103a6075405a811b0e3a02ec07c803b02fa075c0c18a130a76252c3d880cb0bfa0e0c08e8185164e0c7407f85930b222aac54e80f10f4d03fe495865f03a607240ea85f30eee03fc555418583aa07640e98987039206142f9849309322a743408aa6830b074c0ea8184823b02ec05a80f9007605f40e981d703aa060c50982e503b2261c3d880cb039205d4593811d030b164c2c88aab0d122a7208ec0b503aa074c07c803b0306072405d87b102fa07644c381d714260b940ba8b2702361c744a580cb0bfa0e0c08e8aab0cee1a1493a87a682eb0c7413c8c84823b02ec05a80f9007605f40e981d703aa060c50982e50a7607644c387b10196197c0e483210eee3214494828104f2236c5538b2709261a0454e411b817602d407c803b02fa074c0eb81d50306284c172853b03b2261c3d880cb0cbe07243a385bb0696046c555859306421ddc494892b11b63214249849904f22a745538681164d046e01d834b01f202ec05a817d03a6075c0ea818314260b940ec89870f62032c32f81c90236164454e867d0d122a9c593831d0ab1046e06580b501f200ec0be818301fe0d2c2dd87470176074c0eb81d5142614ec3d881c910fe24b461e40ff83aa07640e989870926126454e867d154d00ee05d87b101f202d4065865f03b2074c0e481d5244a14ec07f86cf1c2a04740bc8595135e1b9c38e85bb023600ec24b81e1030a236c1b9827912521de4593867f17d9046e07c81d303aa02d406580ff1c2a04740bc86e70e3a16ec0ec89af0b2a1b3c05d92250a761ec40e4811b0926236c4878196823703e405a811d02f2074c0ea80cb01fe189c70a89550dce1c742dd85950176489429d87b10cbe2d640ba81850ce204645a2811b0c3a1b945ae418583a607644d781c916c6494424c81ac82eb074c5ab81d9135e14ec3d88039030a2c5208ec0cb01fe385405a80f9244a07640e981d513222a640c0811d007600c457081750b22163c2ae8ae325f61234573417581f202d40e981d5153207644c89225019603fc70a86e70e3a0d542de86cf01760b9429d87b1039205d40cc890f1222236c642849309322b8c57686810cfa4a220ccc53b032f1c14396417583aa07644c880b501f2489408e803b15c200e455782810c8e2bb208ec1d303aa02d406580ff1c2a1b9c38e80f9153216f40ec89910d9e02ec91282e50a761ec432f81c9023a05d4576819706e609e455b86810cfe2b8c3308bec832f07540e4922503b226440e98a990b7a05d457683550362124c0cc842b15c505d61408499036104760e981d5153202d406580ff1c2a1b9c38e835501f207644c8922501761ec40e485930b22163c2ad855d041a2fb45718ae71cb22bb434486f3088a0a0455b8acd1c320c8c1d78197112204ac72e40ff83b2075407c80b5023a05e44c88181244a032c1c5860502ea164c2c8858f0aae2fb45718ae70f0e19d407f803903d22aba07fc0cb016a03e408e817903aa07644c880ff15da197c0d981aa83d30754571894d03b2264401d803115c24bec30883b10d9638220d5c1d903aa264424c828101fa10dc9cb417583b2075407c80b5023a05e44c880ff15da16f405d92250a761ec4065865f03920daa07fc1d501f202d408e81790b7a02ec912853b0f62032c2fe81d303920e0c10681ab155e0aec2f988db17de24a40f48ab701fe2b8c33e82c502ea2fb20f4c20d03aa197c1c8838b0cfe2fb44428dcd159903fe0ec81d5132209e404380ff007607a2162c20d0cbe0754340867d25121ddc5f642bb81f202d408e817903aa06ac55781d91322125c0f4c64715c106ae06580b501f205e410681d903aa26442de80bb244a0b9429d87b10bfa074c0e4838303d2124c571867d17da06ac0bac73f0e8205d20d5c17903aa07644c881c9244a16f410681e909262b8c33e8bed0d024a2401c827d0cbe06643bb81ab04bf24944078168841b07542c9859117da19f457141e9807209f40d8c1b10be62fbc07e419983b207544c8865f0392179c2498ae30d0219f49448bed190a24ac3bb411d816a03e491280cb0c1607640e981d50c0a26bc54c811d0e3a08340f4849309322d645b186810cfa2c9c3af80831a4a046c22b84ff16b904760e9811d162a07644d780bb01f202d406585fd07060664249849916b22d8c3d487a70ce219f40d74199a44a074c0ec89af007209f40ea8a990b2a255429d87b10cbe07241c5860515d224ac2f9856511422fb43c3874f247d04760e9895503b226bc05a80cb03aa06649288279164e1a045ac8493023a08320ccc0f903a6075454c859503b226bc05d80b5244a14ec3d880cb0cbe07240cc871d0b7607840c28b56841b02d407c81d303aa1c740f485bb1532165405d92250a761ec4065865f03920e2c30288db125222845f687870cae1d94365836c83d30e2c302873f0f0e46da0c2c1d303b226bc0e486470309078601d8497035b) (q (ReplayFast.packedGroup 6 0x17dc27f47318c02181c27f412f97fa2d0c0978a5c8e5b300c5a2812f14bd1c7638e8b4d025a2992393c2eb02dd1c7609c813314651c6e5c78b4a857718540e382bb06ca1c8c31f81fe8e2b0aac1518fbe8de707940d582ab1f7d1b8e44883ae8d630c0c8da467b850e09b22fdc23b074d0d0e1e987c882c317ec37181610cf63f920b0c61f0dc605842fd82ab06861ac437983291fa618dc7f346f39f6a163e31b8fc08687185438783430e7e163c1018205043218fc391879f04d9163e38182ab057a163c36f86dd0de60a646908125024e21a405d888f120e0ebc95b866705f51c4e0f28ba510711c464498d4486870aac37882bd0686107c1d7926b11211c3e7da87058c6a3ef2378c6150406081431f87250e46145c23ec3670f4d0d0e10e870305560e8c30a82bd059a0b44378847d0686134426982190a7a080427f8283050e4cda23ec1bf08f91bc6155800b000e1bcc093818f015a02cc0ec828d0e0a08da2c7c9011206223c435858e8dcf1854309878b246e1d721a1c1bf057a0aac30a81f108fa1344269803b0a7a08dc27f85ab0b5a1b9c1a1447d8de216342fa85ff0c0216840b7847d1826133c5318b4b182e083424385c3076a3092384c5a50f051c163738127031e02ca379c803100a2234434858f875e0a642c746f18b0e17dc2e48e808dcf08d419f92170dce3eea377c26d04011b8e32a81610bf60e8c371865f192a08f42e585770556120c30384a1093e13fc611931513b91ba6129824b046d1b8e2fd85270dc63f5c31a8fee8dc70aac371861302ce15dc3c186e71cbe0c141818fa68dcf07c47cd8fc30ed20c2460446e58ba2120a371c41f075e1b4e448883d0da308ec94946b38c6a18dc7fb46b19fae18dc7f946af9a9618dc69b468984c24e62342c427265a385c44583d927011a0e3c687228cff05b40af8a628cfb20f443585228cf73efc151867b06534cb42138891065230ca33dc61f1fe119de10f93868ce70a942914671840618fc392432990d60ca20b0c1611faa19ae31a8fea8cc349b436f45d78ad20c0c8fc45b58ad2100a2c9c83b0a5321a4291c32903c90d1644691f319cd0b86309841f02ce154c25b88c3117a199c40f41b9854a12d40dc88bd106647240f38667075d09de44791f50bad05862fd83a309f6058432a861f055609dc1708fd31fae3ed421385e118662184194c20726e60a62170c2ab0c6e17ac41e886b0a6e081c10182bd05a20b8213bc2ab0c3e09dc7e98fd71f26109c92d85e11c5622444308807024a3ed4099829884ef0aac2f5883d252608d413b85230a5109de2f58807024e063c09286371c5612d420f859d117a02c48e488d3075a1b741e5848f076a305c2da84a108f905862fd861f02c209dc7ed8fbf0c6e17ac1518ffb107a0b4496081e484ef01ec1558277065247242f083ad079e3f5a194c61310c222f425b85530836107c1d78c33111a081c46b82030dba0af4168870705c30a647e042778556184c71584b5083e22f40b388011066472446985930aa6049c092853725260eb49ae86dd1a8634fc7dd803f05c209dc19491fb18860d1443e4161874613ec0b086559fb618d47fa41618c3e185415581610a0214a432a85231f263ed42f0886105320af4099872503c2298a32acfd70a163e52294c5291f2614347ee45298c6e142c7cc45238a0217ac285886b0bde3e3a0b0c2ab0c3e0fec3098e2b096a307c20f88bd0a46059c40091c911a6164c3818e6f024e04941d686dd1fae3e54294859d02c20f84397843911662432304c427268e0f6c7154603843e017a2fdcfab0c6a3eba246c48d075d17ce3b48d568bdf18541538c1f05320f3c15e8c0f0c7a1c922f5c8c51122175e25a83cf0759149e03d86150c26149c2c0841d1c36175c24145e7907607922f2c5a10b52106a2f0d1c90b260eba1ffc42707fd177e2ee88c511e9177603a87cc8bab15a45e145bf89ca35222dec4e51fb516ee28984ce8b3713947fd427b8c2e09ea2cbc581063627f420e44fd8ad201d48ee44fb89fa17fc27d4593855620cc46992930cce4d722c7cfb7084e3eea2c5cfdf1fae16261828e5e8acb01cc1818563a64e47822aec30323c1148611e85208ab721a42a9888f176e106a290c07b0c2a184c290841a8ab3112c15b453b8b0a00ea29ac3070ad647e2298c4e51fd9149e03d8581063608f4290c44b1ba1140e11d883b252513d62fb85848937106420e841f0aa62f32246c5530919124e015850b1cba2ee2246c41f083511ce0939293086f063c11a80b288570f7c97d4423918212da204c1d10811033603780cc87d701a42fd43b5839e47ba1cbc07518750e4e54581d919650e36491841884eb01a499d4199893606620cbc6c5032d03e613a80f886fb0ba46cd4377888a35521b9c00b146d0db6311839686d7004c58743498c5a4c0205dc53b017501162cf804486431964730431f80f6377a18ec2830c110c6e32d88d8860318945fb42fd8cb60e4a17dc59f1141046e315811a85eb0d842ea42dd8c5636b2162c3691bcd0aee1b48d8c84f32f6c650420d8a821eda089c4ad022507a6314838c83c30bd436841b38c624e420d8c2f302dd06be250810e835b18bc15781f483570a8c0f241998c02181c24e83c3078218b427c419789de133c00383c4830b162c2fa858882eb0b44102411d8b4a) (ReplayFast.packedGroup 6 0x802449d367223d1dae31b86350252224c26382a5101d131e8ce91ad098e13042bb821d04020adc31f876a912744b442bc2ab101f057c42b472d8016184c20c81671e0a3c347718f0f022a0c6c263814b043a0a947668ebb015207c4788816d01ae0c1c39647b78c6a0f941e78f051e1a3b8c26384c102960a942728c1e8e13002c87290ed217e43a418d84c1029643c438482a709ca22520b5c621028605ac3db832a8fff0b4439247b782d618d431186130ff645723dac61f22ad1d1e3118eee8e2b432431490e8865718d431190c882d7184c0b3855302d618d419545278c3e3c22195c61302ce154c19583e51bdd0cae3fd8f0c837313640dc416b8c6a43b476a84d907ca37aa085c6210215044602d805907be081c535410b821602043a3410b8c42050c3098111088e0cac08585270e29042e040810b0c26050c08884471f523a7c7e682ab004a3ecc26e8f9d02d62232195c0810216184c0a18111088e3ea47e682ab089a3f247d985891fa10446003800b083202a4250811106560e243db477385a2080a3afc83b03cd02a6003800b015e02b419e80a88e8f042c3118fc48e3718d47e541c1854e04920a1c0810c26050c0e08fab1fb634dc0858fc5088e1c6c3fd8fd48287002c30a86130202203c0a18117110a075c3a3841d08f239142ac4747880e1ffa0e0c62303811c6e631844702ce172c003877287e30fc415b41c18f6a1c5408a81c08e2b02040858fc683831ed444987150296020408b810b1f663e440158f9d1a623f3430a86130c3e3f240e084d50e361d1c26585bd0c6e3f3a3a3cfc91a623f342be8581080e15647e8870907ee1da460883cb18351c6e00581670636154c7e883070ebe0a6c25ec86b123907067ce8f91000e185430988a10896227438d84bd09fe1d1c2a285490382017c38e82070e251c6e38d8c21245a38040c08b4a913b3f247e68581113922867e48fcd0016059c18d889d89823f4438488958ed2309a449c081000e184c7d68d2d02163ea422381670afa1dce2bb84c10ee60adc1f88e108f6b020425781170286042c3da8623095e045c0a186131f663f343fd844d1f92087c10182bd0476485a446c7cd1c02231425b416b80e63e720a1c00b0c260404407888503ae050c0b580e508f21562442c0072411203e08080070016059c407887090ff15a403a84270f72496a2f3d2270bcd21f61f28bf890e7136c1d6486f8056142c2ef434587ca13641a247f587ca136c1a2c34507590ece01585dc83631fd42fa85f90bee21c40d883b30c3e116a0d8c101000e06c242bc3e519c5108e2b48075084521562b4807509ba108a1b5c15f06d5212e03a85690bba37ca1b5c4dd0556339c5f5812483630dac0d8805c906317d4300847a905f18848b9482d85561394092882b99820eba414c54d00b1209e30f916e904701cc2cd47ff80161ffa40fcbf111152076184807326e1203e2d380ac901b18d48d047ff82021fd42e780e48feb002c3fa47fb89ba059c2a984b7117a20044198473800e002c15584728ff3397485647f78c6a43923fac101238e03943e8c36503851f2e26d87bf8016184c24d47bd8056230467347b9a692222a259c569185612ca3dac0810216188c7d440a9a4fe02a43da47b7a4fe02843dac5a702cd15360b6816f0a9a01723d9c53d09ed1e9628f8e6f0ba210723cfc20717bd116622c82b68f3302ac94080b28217052c0854795847601cc8df479383aa0764055468580ee1a123c6c53d09fd1e2e01587c88ee33f847dd85d71f411d7e3b4874a8e3f079c33788d5106d1c3e28087248de747b425a4161991602ca085c1610c3e042a378c30310d6397409d829c8ddf4c9c14d46e78c6a3e8a2dfd3770461166e1f292fa8b1722bc1e584008aff01cc181823b02c915e61818e5e82171c3c3af810b0b350866303852482171dc438a853109aa185408584d1043215e42c5421989aa1854298810b099e13443b885c90b0e1c5410c82bd059a1c7c37382990712218441986f3040e1bba10cc6150431042e2cd85310ee21c54003800b09aa185408586010afe132c2d385a301660cac11a821f26e634822bfc615098e162c10c86150c261c7c3b2875b066a48da085c4d50a62045438a87710b7e15fc003800b074618543c586f10ce21c5415e82cd05323484430823510661bcc103820104da0e24085927f01551bc629887710e2a1854263858b0de208661018205043218fc13683670e451bc630a86130e3e1b9c3b283350eb5162e2c586f10c6a0af47f7823b1a411e2e22d878a8aff185428b84cb0aa615fc2e6858b0e5218d415e829910d23f8c7f78fa323a2473a3c5c21d0c2a0adc28887370e4a1dac15e82cd0402348413682351ae5156622085588e1f1d7c29884d50c2a1c543b8870f09a216042c5863509ca3fd23c1c21f04051dce03d84410832128405687ff015d1dc62728fbe8e1f14c438a85bf09aa1854309859b0b7a132c2c0857d0aee1c3c15b87370e4a1c8416687a68ed7190410f816d0aa11c3e003807b0c26110420c870f0de2128415e80af046a34822dec07b098e144420d844b0ed5166e2cd86370b791d7e2728fb08a63136c298435786ae1d7a3b7c33324fd1c6e60084cb1842060c38d476d86060a6a3b5c07b0ec3107470d89d48ebf0d64102474f853204cc09247478bea))) (q (ReplayFast.packedGroup 6 0x274e155912693a308e494949cf85a2482a4e4c9c900d2272e26d89c0939302a425785ef138f18d47a949c1931e26fe3e685ea86a7019c1558352934710cc984499f80ce1f324cec24325252656400886093231e2c1818746931f0f6c1e98d6a92cb01bc4b2498b80b225ac02f47bf854e479a2f7c6350bde189431190c90bde18d405486211316257c219862309f61efa4c5c61f12ff189487447bf8c4a188c73b827710d2052c31b89050a020f6c98480670f7d2596309800b26121f3420f88c52686106a4afc6251e8915764af86291e5e15747b1495f9e6a15747c0495d8c6a3d824a6d04920123c8c495c2a512430c0c487c23912f5229e8f2829a8bdf17bc18180730152184c005890f0fd247d43e483db097212d42a9841b083e188431188a7047246f2453c4dd114d243e41d885110d2188411891e10c3e08e438f45ef8152184c0058857111e47d431086230bde01a43e483db07a612d425c85530836107c1d592e68bdf3cbc2f78f38914f229c7b1490989ba339a453c4db04ed215e41d86210c3e215c43cc239121d215e41d871f10470a942c9471f91423e0213ec8e5107618d43e6800311221f8c121843303c619b41d58c47011a09f407d8c968c7f019c3e445ef89b209da2dec891091b12346e440b589b617aa054c6230c4a02d42de81150152406c015906700e61f2441d86210bde187c87d40b5816a16f405490f88bf7063440c88688153189431f81150bf616f431080a90286107c22688230e3e00940158eb48e3f0a9c38f807306061bba38fc6150c26415483f8e5f0b1208ec17b90850e3e160443c4823a106432c387892b00e6236231fc5bd0c4202d48a986250c3e431c8a782a51cbe0c0c83e45fb8c4a16f4014806f0f9221a42fd82a705360c0c82a861f0c7d17ee2de86211272432a2dec8a70bf604542de86210c4a050c054872d083e208c272930900e63ffc82988571d85208e83988231dc9229e2fd85bd0c421894014806f0f8e200c3e4885110761f0c309800b0c3e229c2729309083e059c18d84730aa6430c85e905308770c2421d48a780de449c86087ff847632c22fdc6250ffe16f431080b5028602a489090bb1dbe107c22682ab09ca0f942fd911c8fff189405a86210b7a4484014806f0f9220ec85d861f252608ec88e45bd8c4a18842de80a90286107c2268909022a229c3ff84e5054e24841d7830326551ffe15287ff004a00ac75885791d711ffe27283af2612224441e886b0ffd229e49588a720c2208c76b48a792560a8c453807325f646fc1f2823b1e15229e85388a71d9d24ae012802b1d79242631085bd0152113420f8143016a24ac3fb82a51212223c2c9492ba1ce3c1c8cd88a7988e224441e88a08b7b24ac2de8115114e00a403787c710061f244348bb5112225344aac303129f0a9c14d494d800e139415383ad024a19dc49048a7854a00a445385928cef0f7c33b45bd9256045401486210c2a184c00589391b96418480c806f0606042c0d487c310d2205498d818d21e6154c2de841b0996107c9854939805201bc3e488b6925702d4310892b054e24c443488b705360c0c82d49318052229a496c3df0c0524ae01490e7054601bc8df823b0c3e466a492c6352101248e31a912c92433ff44078ec0921f0a8c0f3490989ca0eba47dc635213d23b620f847291d718d488f48e9805611c413281a90199238e13091b491bf1d9c38f472d804a1cb231fc63f20fd236611d82a3237d23364288869113b29c411947b5847635ea3a3c851046118fe151806f047646fa15dc26102e905ae003800b0896059c2d380b2821700a49d140b58c4a12bc30980070216318c223819902ce05ac2e580b48217042c31f82ba8e1f188430f91588c7f18dc31a86150656457c87e862105a222dc8ae820323ea137431f870f09690dae842830322010aee30982bb0c62111c63181670b9612bc0038199016a05aa15dc62502160aec46580a902160cac44e862106d6050c3a342bb8216232c085863505761ed2465c635205923061518588916f0a8c2c947a5855646fa15dc02902160aec3d2883b114f01bc3e447a58c4217be85a86d121fd0aee05b82bb00de1e2a15dc6370a16042c2578613001620ec43488a1219a18840a584fb1cee432c2f782a718861e942a18a63057a04b42fb82bb1695228615192c2913b18d4223810b112b18848ae47f980523992085c62502151f2e181823083730b44051410b8372042a3dfd0610bde418a3cfc21f0ee515661818527843e0d16101936b040106e601484db176a17aa085c6210f3e02a408581430f9611e4231844d083e18d431b81b90756224441e886b068a156429391a3004a0a948f087bf25f515661d5889110d620f42ac802525f61fe43ffc2a523c21efe11481e68ab33c3415292c2868b18546f6912d1dc644bc2ac84d9068a009439b8e05204614043ff41b98c6a0f941e78f0d1e1206e477147b789b21efa3cfc6210152107c0a186351daa00941f292fb0ed701cc82f40a98c4205ac085814301520cac31a800b0c3e188c8ae915121fa455c18d82a50b1245823a3c6350e8d1cb60158eb28e13139487644c789ca4302054c6370c6a184c0b3861f0e121edc39686370c6a002c309841908ee059c2e58373015203643b58893098e04540ba919e898f131c15184e50f3e) (q (ReplayFast.packedGroup 6 0x49c092863d0c82309410180bb057a241c90b8c552446090c0cd43d591ea0f5420248a9a1420454806489584764b6a442d07d022a4002433c6351129177631185dd005609dc387856504ee177430f907e90af09dc387c6230e1d1dc613092ce8bbb09f415285dd0056131a342c23b0c130c0c33b886723c1177631182770152162e31a914a898f08ec03b91be84fb09dc31a89c884ef09f413b80a913da01dc1f884c709ca2704312861f1415131e13e827707e202a44f684e50bba187c50443f18c3e27c213ec4c706060fc413e82a7053621a44308805111e234c2c5427d898e01cc1f8827701521c24304827d022a18943109018898f09dc054877109ca1a14263477184ee1dc21f8c02b10ae01cc18187c723be253c42b807300561f1c8ef8e5d112222bc2f7823f025209dc0548709084e22d44428c4708c6189413b80a907e2188476b81b11f61215e015827701521dc42728e17098d1f2e18282328e13189438447718c4a188483044c78c4a416213bc0a904ee131c3b887cb10ae0c0c272856523c221a41e988a890af27a408a89e48f9702a413b84c70ee2187c50847718476228441d88371066223c8e891b30cee1f2c03b8427116a1dc400147cba12a0454802467780e61f2a2c5c4e510fa0eb436e81250c6e0f8c17280bb19d605a2263c2a3098e01dc3c588690eda00ac15184c700ee46fc11d800310021e2c41d89ef09ca162c4768856898f00ac05484c70cee15944a64677898e02a44af44c7854609dc054823b114217bc41d8805111e19dc2634771879a0eaa2f7c073132109de30f84db04ee17bc03b89c08bdf0a8c53280a913b6425c039888d1b8200a40128f750ee217bc77f427789b6228413b883a94cb1ef467388bd118a20cc4358a6383ce08a414d4a5d87ae23d251bc07306064dc24bfc63512fd284684e81152011282e87181152029177603a82a7005617743c58003120621a440086df0dba0a6414d8127024a0b0418380bb25720bea504c62520b927c631289f0940f47d42c949fd931e21524f8c62121d527b630f862521b927a630f89ec93cb187c310904893b7187c820495f8c3e425a4a6c61f0c424642498c0750ad248ac46bc4d917a522160148e6508d622bc950482b886620ac8f3480f8c6a3dda3fbc0a90c4218d48c9458ba5f61f342c547bf8c6a417a384c62121c119de0039095022a401440784e51d920eb433b81248bdf040410f8203028a2212263c62121350f2e26c898e874f1f34150c891115e109c20083cb0755097e03480731e5902a6150825f015201a403986251e550a8631282a104be0caa150c625074e0a8408a825f01523cf4808802b0c3e188485e84c713450e9e31282a1022a097c1d3802b0c6a405a2aec23f011d0fc679586210606253c7a343a78c3e0e9c001880104be0fc482e862121d613943df43f1874e1f34448825f08660ebc31086350e110e9e12f80a90c6a257a16bc23f04610a86312825f0bde1fda13ec6210c4a439a12fc5ef015209f4150825f140a0b5c08a8fff05563704272862320350b5e05485ef04fa097c502823900d20a843098007001641b44e882ab032220ec38f8dc10fd2201440c8931004a1394047808b0242107c076815d083610642a985cb23fa0c246f28fb91dbe43e4891847700b615ec1f8425f854209f405482a504be045416b82a50d9e3c6c1818e5f0c3e253212fc2a1054a097c2ae82d780d208e48f8425f85420a9413e85ef0152276c11c871f1a42079c012883b1072201444791df11ae478418284e5074e049c09283ad0dbe0b5c1f1825f05f5276e1528f330606397c30f8f78854309f415089db13bf045450447eb8fd6023a4edc5ef054226763109120904708e429bc30313b50a8613e85ef054208e429b81150546079c41c91df05360c0c503453784720a8c0f3883923be0a6c18189e8854309f42f780a913c909f6054802b04fa0a8429b899d1e923cb431480731ea208ec3d24537854209f401580a90a6e0aac38f4537800e3cb40398e5d0f921f1c448883b1006139443e82ab0a6e04941d68e93040e05744f842a184fa00ac05482a1133a277a150c27d0056208c03482390e3e0a844fbc61f0c42449a150c7c30fca1f3444884330541208e13e80a90c423d52150ce85011d09f601580a904fa0a84152871f0aca188c797455d8bde02a44fb42a184fa0a94367802b03b602a4309800b0aca1c7c2ae814b09ca208c44783af083e187c20d82591e6a1304150471f80d208e48df455d84fa0e8c15286cf03b617bc054814b09f6139430f8f7904b20a8611d8ba684fb00ac054827d13fa0a842ae80730f15157679c862d1e5d0a8641d88691142157431686271ebd09f6015871f00d21e2c13e823910a21f2c4f7427d847201a48df82a104f91c7e0548a0b1076187c38f4a0b8f1601cc3108f388e3f188438f4a098c4240921d3c24308660f4c1d34a078c424032502cf4f022a3c724f2c9e5022a1884793499d8c46419c033861f0c42000c87d90ff10662672501c5d9038527fe41981aa93fb0a8c311870f048646fc0338621210527de3118f5c93e30f7c02f49ef8c3e188485349ed8c42466a4f4c6212141279e1d7841f063527963108f7c93c3188487f49df9e9218b47aa49c98c4622522f7c623139212bc2f789dd8c6a43f24eac5b1033d) (ReplayFast.packedGroup 6 0x5762378964826302a40ae8a09015204c40ae82e109b6184c834862520ae228441d888f10aa496c84342e1a0060454844415d826202a430983a305ca40746ed8115220a136c4af86cf0c3e189427d814b220e42dc29c82ab0bc2440c41588bd0f6e25fc42a8f4b1b9212d4887883b12021fec17085530a024a4c36f86dd0882112c4168521046a1cac0ae928d073218ec2a842e5826202a4172811508b2272427282a7104e01cc18185d702d111662bf811501521b4c15384e508b22044181861300160a6c2ad91f88da7189436948118c4a204243fc2a721ad2046868887f219d14e62b480750873109c3dc42e5826202a430f86250c4240d48098685207105a627282a7053621a44308805111e00dc46991e7024a049c1d683af0dba065429c848f05ca05a421c88b31021206e181889c8263189409880a9216e04c4054905700e60c0c369813101520a9c14d8345043e21a49138ed2898f01dc40d40cd83520c0c06644598c4a4342229c45308b106c60af89ff25ed050e11d822e8263131c0988907028601cc5324143920e04c405484e50556131c36781db0252009c0118fb51db637047a581430362440c23189df14cf22d48e5932c94cb1394054835326121f240018f4b083e20ec505c80108e5131e09880a920d104c648384c7141601cc50582a50152164c402888f0f92139409891e7075e218420f883308e6187c7b44a59840e0d12505c0a91413187c84549e789ca19fa263c4c7120d19fe0af8124898f1a14152867f0152002c50490890b261624263888f2126421c27289e6941302a40118ec7043e08ec98c820292cb09943f7490792ca27f448349ff900604924fec073060627c6151829b068a218410389fe93c3187c4f049ed84ca08ca4e4c61f1391279641d81aa920f02a4310908e8cff187c33f481ba3ae206c0c6413b82760a622fdc5fb05391ee63dc83ae8cff189433f48858ad22f446e44131824a04c414c467f8cfe02a48699107015219fc26d89071fae2214003800b05461c2420f84291ed227940118ef50b26040440280ad031e049a4f2c88513ca01dc3e44907910a19fc05489ed0c5e45ec26c8071004e441c3e687c90f8e0a9c46288691006241c14c49ed8cfe02a44428071004e434c3e489e58cfe02a445b9106910b189444249e18c423fc24edc44d08e5221644280a90cfe1d7a442c9db0cfe187c05490d3220e221431082a522f5238e471820493bf187c88349db89b219fc30f80a9139318848bd475f8c3e4592368c61f21a519fe312875f24b6224441e867f0152188488586d1216d1d7e33f875f0152440a4e0c06713811d7e312875e938310cc0c887eb075d1d7e33f89c109b602a430990b7055608ec42a875e938319fc4b2499d886601949844991903e0eba4bfc4db10aa240452c49658152257e310910a929f08ec476c02704ca4d7a33fc67f084e136c38482a3054e18944764857831a04e414e474f902e0632384ce2b075e2244403886b0e9d19fe312870909b202a433f894f219d19fe26c84af07461b3c27d814b054e04a4054895f10ae435431990d9043a25940a1867f1da5259632f8f3f04b208fc5d3495f89b2253a442c61310aa164a384c625110a1c2426d894f854608ec4509217107620148fa8907824a04cc25a4885910a23b242bc4db10ad23b605486d2910b136c309885510762282433c63321b1215e013896490ab002c44791f5091920860138e648fef18848b446d38c42435a320c23b0ced18f645e820717b916d60138bb481531894054427780ea15a48e640bb80ea16d2054c0a90176187c4bf40a9817618f405482770c3e16368108115223902a605d863d04ee02a43fb86410da618a42c690f68fef187c13b906f13ee09dc054911309b627f231ec0bb0c7a187c369c2770c4643ea31ec63d005602ec13b89f70c3e1394837807506a61f1c00193091ea2200c41988ec8c8319043168629224d190687d862721fd18f605482770176187c88945dd89ba12da05dc0bb04ee02a485c863d20a6404408a85dd217518f605480bb04ee42e4015905300ea188431190c1216a109c31cc4e5261117763108623218242d41d3c427126102ee31180ba833701d423587f91be502ee13b80a90176066c87b83a70b1b419c80d811521f221541ed83d91cad0e9e13b80bb13c2066e0cd85dd09ca1b4c9964241a0da04547ff419b8fee09dc31e887f13be267205dc277015202ec0cd90f700560aac263419b90ae02ee2ee80bb005601d41d340bb8c821774213865f0d9e00ac13b80a9000e002c15584e5105a052c996930902ba22440358807107a3cb4093929308e6063c11a82410156129c22d858d0b5216bc0cd8a6710420e6492c86390c6e02ec61246418c82219a42bc27713c119062ee802b074e01d431ec2770c4241ca2eec63504ee02a488a432b854e1bba13ec41f014909de2ee863104fa09dc19545dd84fa09dc31a8625219109f6311863d04fa177413b8641022a187c8a746418c3e40aa31ec623054609f413b80a90c7a137430f91490bae41fa31ec85704fb18f413e85dd04ee188c34288848c7b188c13e82a50c7a137445b880523ea049c25b817d1cbd18f60ed827d0d9e12bc15282770152137445b814b09f620148fa81271d1212d425b85950c7a303c1e887c900ee41ea31ec8b7100a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136c225cae1091905a6442844b02d2136c29c8ac3220522160c98169110a04c4239c6370c6a11ca442c1690326196c0078131248a2cda239c65b001e4914897444b89b611cc2258169168a1ee631a911488e711cc0b48131000e2212239c16909b6112c0398193026242dc88191070ad21ee46e4841f085222f47a58aef100220cc239910a88972b0c2254161800e002c0b04807961e0eba225c44b1cf605a40c98131001e001c32d888d2039112e5618169216e441c0b484db0326196c098848d08962bbc885444b907a201c4e889db1e9505ee31b912882d305ec0b48193140e195c2254a07800e003c0988193095e045c0b4888d8aa2085497c838b03f223fc15a4169958605ec0b490cf0ad221566e4876da3ea2bda0bdc1930cb6136c42a8af682d305ec151876d1cf6064c44682a3026201cc181857902d245945779168911b15a45038dc882f70a8c26d80b5100e21ac093829b02f622323b6c2a309b6064c32d885510d21db25bdd16b0c66459a5bcc767046a1a4a5bbc1930262003c31b8d1920e92dd63c587b496e7064c098800f1a31124e26d849296e318d48c74b6f8f162bda5b5c57f22c9257e31991808327064c4af813116d641940038da10aa12dae0c9895f2126136c83b8ae10bd52da65a1910e96cf0f7c395865096c71f243da495f8326257c5b0d06914b718d4838495f92be296a091c1cd039e048a52dcb6309b6064c1828b61210e159c52d91f90546415a5b0c1310cb2422c4608b6094b704c40038a5a96c72d8c4afc305032604c405a886b0c6a0a6c151895e96c7064c1828b6316cb04c45b04b6389b60a8c14d91f910d2159c42a908692bf001c4af905e96c3001c6c1855120ad2d7e166826b0409296e03b8a5a827b072c0e7813c8e1318dc31a912e8b3b436431990d4876b136c1538c430e124a2c283886910c2201444788d3024e04941d686dd0b3a123c1da4b51894a2d425adc61908fb081439187250ba611f25a9c2070c9d2d4614986be96832e64996419383262b0e26d8b410bd522364c7888c8327064c26d910f16a2436c7208ac296a30c0c15185790bae37048fc917f22da3dc42a9823c969f18dc89b4b4d80e62b2a5a2c98f08452d0e31a9130891b2244462800b0919064e0c9856b16852cfe2b58dc895e301cc57845338a1214ca40dc073167e206a5a1c4db1b9223145a0c98f1cb92cfe8fa87c9167b0f6c6d14aa58cb22832442cddb0aa11a9636087330ded0e6636091df12320e6414d443ba1ae38d42a8439987321d2a0c9c193061215ac6e488bd239222fc48b91b309b60ebc21d849b8e9a1a941de41938ad6372445f830903e246cc26d84af0746197c24d818518c213ec3678885154a064a442d1032212221435391b48937136c2b58dc9117a47241d7841f117e46cc098800b095e196424d841b0b9616142d28693046a102e039840a967718cc8bc4b37a2121de6319910c848b0c1c8fe41958cb21afa0c9c0730ad6093c18488bf1aae20548d991fd03160ef41188195032609bc3bc925304892cb645f88c5102a29d472e443ba2f201cc21d4b2ba07618cc81b4b29a31618cc8c24b278c6a465a58cc56b0ad245b258bc56b22d92c562d28584961f08d420f8692961b2c3432b865922352c36895865b2225058611e844d04a2058416e4b0b84723d4a54cc78f10a522164428a9920ed2c260138b0780e21f22582c55323f91ea6226869286d30da43d44b03976e1a4a0c1c50d05821f1c94d880b23be05040c1931a960309941de4afb84ca01bc9d54aef801e2bba57bc07310352bce361923e95e3093c8fa881a95df195c939484d875e21349454aeda49e47f2290c77b0a42385224dc4db09352bae034848495d31dec37f413f8046057c09f4ae58b0600ea571c00727092b86151867c95bb01ac3e44811860a204256dd1f51b91296e26d8567060a37248fc88bf053e46cc52d4ad78352063256ac86b02692b4e039852695971f2440d4ac38262001c2a848758ad248a405d481b90d2214440d485780464cbc3e3929b102a477c42b42bf857e21d255fc42904721fca55ec077060a4ca255bc6a90e99112e09883a3000e002c2254ab3853e0b72557c567060a4832555c7670d252a9615184db0a692a860078a9b8d8e48e254cc5671b9222fc443853b80ee1012188c3830c0a0e2c188853a952f0a9c29a43bd80e60ef254ac073244e1ed2545c5d30f4d1ffe03987fe94eb04dc0c649ff80da009c0d489ff0f8d29ce11d8073199129be3b3874a94cb01b401381a90e9e1f1a46fc29f11bd1aae39986ab0ca20a4c9784a09a71e19324ffc80b0281277e8d982350ced25fe0bf933892cb18042fc84a30b0a105a4afcd950aa11bce28686f3263524ce188803a8f6f2f6c3db470989b61c223fdc0070ff5241e36088cc8f371e6c0dd87d98fb224ca466c7330df9227636087330e411c261538708905715b42014811a44e23323fdc2150aa2080c0fc81f718a20e0c3078391056a4d4434b82d28f6f314c9cd821316aa080c0fc828306be0bbc11b463ba63621a403992268bc307e462882b48aa34ce410a81f9193a07da09ac18d026a0a72225c215089514863ad845986ba1ea2225c1f903ee3144101820105de0a0c12d835f17c6091a220c433075d0e663b38398864b196c1924399853e1bfa172c33d0339) (ReplayFast.packedGroup 6 0x2e1e0e781d1039625bc5c38ac1867a027c560860103492e1e0e881cb039e25bc5178b65146a089c5c38a30971307746ba83031b492b0604f8ac093b702844ed4b87850e4c8a5c2c5f5033d03c6080810701e12d16199819c94030d842e785a7038628045a24b8380b20ba414540f186c206fc0e2814f0bf203c25c0c02702790a56256829496ff07440e585b10b4e26cc4dd83a50962381a5bbc14500212dce0a2854c96cf068c175819f0bfe169c0b7814509992d160a7801085170cf411b828b16892d961999236968b0a3402c413da56a04f25a0c33d012e0672520c1cf039629045194b2d89da263a588c1cf039a07440e58a13008e261a3a0c1cf039a289c515874114592c3e134926e952f1dec32b8e150eba17342d085828e3b137454b412f8e3a04ba56bc06d15ad2c0e58185690ad64532581d1550ada451a577d0f120be15b486f4ae3803a32623b0c5e50ec12b0e2d1858689eb168427a84f894eb038c501ca0301cd281e2d6927e93b716c40d24295852a043a4c7c6c509a125961af8289046d0c7610a862503ea0c7499c47878d1e1a2c19f85ab0f0d1d8629e87608f67168425d87b2920b168429e85c9056d221644283c491af0af45e448d180d610a420148cd9c364a3420e488d865e0ac2442c3c7182a134242bc44707851fde26c8556824b057c40281248f3b45e43a4c8c123091cee24e8964864b0e7c19245978cb6165a1c9c62507251bd631286f4832718840c946a58c421a9207cc48b01f1065e316819686ef19641bb43498d8a0d2237ec2a30e251bce8478a0d21211bc6198830c8da71dec3ad4689807a0232341c5df21ad124e25493508277124c09d455b8c6a46ba2a8c635232914be0368fe2887707d464081f686530c0c14d8865236619da15fc4a90a7e0fe2131c6250aa1060e26d84b4827704ec194850d058214bc0c182bf0046098c21d86c30ab64764778455b8c421434094821f04021e0c1af82d305de1cec32883df0dfa13546b5443ba3b245b20c1c3290a1a0b04297843b0bbe01cc0c180230ab63bf22efc39f0bbd156e000821f0402098499a443b8652098e4af84d904c50ca609d807306060ca48b5856910ae156c77d4329865204ec181807302d20e7c21d87c910d20a7415e87831df6215c2b5918b0bbf196c971443b873e009c0118fdd1df609e410f8dbb21b2080c7b7832b857a08e490b43298276461c194830300e60caa194c0231df6087c10182bd07690afe039818284c70c0c379413b86520afc36382630ad204a409d843b0e66188403a8023244e177c21188690a02135439292f5119910ee21d849b1de904ee3108569084e09dc5a084fd115613548ef91f3119a23d414f813a89371ccc310821f04021a5c32884a9271d10ee31086c7095e48fc3bd80090d4a126c26a82bd0d06080c10f8cd90aa23b4a194c2bf04c61b4c344832908760e9c86b82791df110ee86982791de90ca619486c70ad201d491f800908761d2446b46d38ad201d418188568d13098c2ad86f11df1156e10f82010406098415e84bd80ea4cd224dc6210d4a064c26a829f16210ca6312861f0da60e9c86942bf84c6126c2b4807506521b4c2ad84db097a108c01182be865315a403a84d911ae108c45f88c5004620544358329057d126e131856900ea1bc42ad86210d821e7426a88cd053e126c181885705363bf4432821f0d12080224dc62109351e762b48075096e1d261818b2d23b11bc626c82a50bad156e8c4830710ae3be410f8203057a14bc14e8869103229d43e4449b860e126a131c2630ab61bc431287f70ebe1a1486746f184c6156c37890cf04f23bc4011807306061f0c8d991b50e03098499c46f580121542378c2630ab604a425786f122d215fc8b2877b0d06135435246838cae1a0a378c30309b20a948f0856510d22184011888f11a63bc41d686dd043e2d9a341c7330c421b1c3bd86a503260a7c2de82bd0e461c943ce853d0a3d16f614c8d2110d208d44478b028ab7141c312861f0ab613642de455b8cb616f42ad90d306061bc420f84331e7e059c2a986828de30ebc48286f111211a0e15391f88ab7156c3428565004e3f5a2adc65b00fa0c0c15291f90ab647822dec9c90afe1b4a2abc8c50b79141e32d839f248912f639986c1060e15ac1278535117e231414f891710d6064c14e8767057a1a0c3a4426384c6461426d8af084c7136c131449b8d822334352829f0ece0a6c246c4bd0e95112e1cf8c9284c71234131844a891b15ac183824f117e46cc48b849a857f436c13c8efc84c7141c2828e431c7e01cc18186f1118a224425b83af075a155c24788d10e020fa4913885110d219dc8da829d05360c8c1378263057d112e3b684b486530c1c09a41938d821bd20b4c1690652136c834844b20d6064c2468131001e4914838865708d2299c837432982d2112c19480b509b6263c31a87cd00ee4262194c32902d22d9229cc77b24950ca60b482a309b6112c8438193026214e48488ae106522314481908b096a2bbc38386dd211d14e60b484db0896421c0c98131001e491484686572116299c11d84270d322642225c16908962ddc834448d8c6e41d2225c44b032604c45b9865b001e001c4468ae28897064c32d81690262003c922844b091a18dc831444b89b6064c32d81690896415a246c1930cb6)) (q (ReplayFast.packedGroup 6 0x440e8896d143e017c14881fd1432089c50e8ca30bf2173c2ec810f144e288c04a807b079202645104049839a073c0e8896d0be217b40178015002601240258295142a287c0488a1701e2187c3274091852a28a41468259035e197c5118495079223e443b83e8805b07340e7804f03a225b40e58a13127600bc05b810101ae033c51180910252053c0a88011144a00540258a1f079236046858daf00e608e450b8e6d01a609643f387e5067e0cdc32f88030f8628ac50d8123005a247c2614091839a073c02781d112da072c50980d51432024450b8227143a0d8408181c9015e08dc197833506b604041698c4f01e2070c0f885db0d8e2e8a057c1cd039e013c0e8896d0396284c06a8a190122285c1138a1d070e48da048c1cd039e0744027896d020202441c3827a812307340e7804f0396284c1b081d112da040c0e4823706620cfc06a810105a608041098259038607340e781cb142607444b680d71446035450c85cf0bb638bc51687410d5239f2027c04f06c20244057814f020d02be0278361012202bc19c81c905ce08dc06f8103038a17d40d240df81be05340278339039e07445b2836103920b9c11b81f305160b9206fc33905ce005415840af829a024402785e906f60de41ba81cf03a200bc15c8c4f033a0ccc1a080af027a062449a897712e625e41728971130a037c06d81dd140208244c1883f0e8a08920c4c13d015e0284027413d815e067419982b9029a013c0e781d103fa0b940678049031102be0ce834106660e2415c8c4f029a02440278361039e074405781fd086902be0278c07029a02442f4837b06f20dd40e781d1005e262c0028009140204f44bb897312f2260c4b8898501be07743a280ae886b0b941e0c10f0bf2071209ec295021e25ac0d784a7082e1a44078813c833b02440ce41f3850a01620c4c18903e60042172c97512e6089c4bc42b981220b9213dc38f04aa00541be4229841630e4488414d809e02441b08149020f2e140e140f181be36f411c8d16814303541004091809e02440a483610386013c048809f829217dc39340918026013c1b081cf03a202440808079126a0164008814f038617640fe91c68123013c1b081c9029a027c0488107014208a411b8341037e07140a7827b0b9e176413f80f1039e186c4a18947127a25244a286930cce0ff47244229809e0d8416381be83e724f4113893e83132504008414d8026013c1b081cf039207445c1805912e607f44ba822716ca25e209ec1cf14aa29445298a4f149a0ff41e48e1c81a70a3412a40af841234743bb40978d8a1bfa027c1d10396025c057804f01a604f4009810101c626a41308283067a1dba09ec0af009e034c17581d1039606740cf833d0bfe26a44a8816f008e2dda069c04f039e07440e5896f145e027c172404f812e08d4027833924fe06742d880a4809f02bc04b81cf03a2072c0278013020225bc07180d305d605140fe854c809f013c0cf40d383a2072c49b8010809f16c42d685ff01a60bac05781d10396068c5b3816f028a04f449b89b71372004400b804f16fe26c209ec2350396011c028805303e60f040c4813d029a0e944ac8010829b256c008413d92ae0042069c0af012e073c0e881cb12de28cc0818b45146a089c518835f18e6034c0cf85ad0b6228f451c81cb039e0d0452186670986247c49388c71166067c0e581cf0682290c51d85f10bd2178c2d38a3f07fa1d142b784db0869034e0e581cf147607444b781c913b639a40d282371472105c51f85ad0b660bb41fe86fb14823942057c097039e07440e58079015e034c4b780d11462089c5a28a3481a702bc11a809700f200140e582eb01a6040c068805100a60ae44ea813d033a067c19c85ad03e60f040a68189074a2d5c1138b328313341c11c8da8829b2d741138b38827b2cd41138b5881bf08ec11f8cfe81a7025c03c81d10396034c4ea89b281a7072c0e88097015e01e40ce8333135e089c4d580df136a01f40d1819f137216b42d389b716ce26ec25883fd1c8d02be04b807903a2072c05782e5135102be5a0809701a6040c03c81cf039628bc1758053057227540e58b1d163e2c8c0e78a2f012e01f403c8063000a0af45908189060602bc09e814d164a0f246ec40af839602bc591418999f6361c214842d1afa22c46c7413d99ea358c214842d1ab222c46b240af827a00ac0578e6d1a1502be0e681cb0fce205c0c4809987fa387204bcb87013201446568099015e041c0488b87008e025c0e5876f06fe0ce4114826d163508a604c80af170e011c04881070ede0dfc17582b903961994136822916611dbe17581c9039649fc11b85ff06be05bc4a98b768ccb025c5c3809900a2011c0f980af020e02440e582bd06fe09b44a98b13165e00440ee81451a562e046a940af833a067c1c48601021d026604b81d1039626a404c819d06fe0e2419989af044e09b44d5409983a2072c05789b3013216c40098097135224dc5c382eb0ede26bc11389ab03fa2dcc00840af83a2072c0578b65135d02be04b8013083e02bc0058b87039607444d48227135607f44d382eb0346199419c89ad03e62e22332c1cb03a226e420f89a90392259493f89bd0b5a169c2d98665136e13344dd86910962396a04bcb8705d607440e5833d158224dc0ce8013012e49fc2ff8b7702dd) (q (ReplayFast.packedGroup 6 0x14740ac82bd034a18dc74141a584164a2c1c5838310d247d40bc81a4841718dc73341a5897212dc28484dd1d0505de0ee8177041207740bb81d303ae0b440a941778bbe0692091c1231c4e05a40bb81e11bf9082630585fd03a6075c9ad41238c1617f40e981d7024507ce1518daa83c307840ee41779b06389c0bb82a71c6905e62a980ce82ef0e2c1c882b50c0a182c27c817709ba38d20bbc1d303aa2b445a5817902ee47e20f5c75925c50786646865b029907762fe831083a3141c0d241af9a761c346a0414f9ca618e470140c183b2074c0a780c1035e02244d480c7138906be0ec81d303aa263406389868183074c0ea808701820214548414f829e02140d7414f83b207544e68089132d029e064814d0d960e84053838b072a053c69980a6839f378c1538e52829f01e40a741c98c6e33b20e3c50b0a1e399a0e2c15f19b9070e31b8df4814f25fc05341bf883e1fca0cec1bf1c3e067471841bf88d611c472641af83a6075456480bf153d069608a814c82df1b2c91f414fa47e096a0a6c5fd071618141c1814c814f029c1ca838b04aa095c0ec81d5029e05bc056800d0192195c06d861c833b11a42378d36831317f430286cb0b06035a0b7c0db02de03220bfc0090c3905be1ca838b04ae002491f414f872a0e2c30f8256827b12ec01d40f180b6184402c40c98bfa18142c380c8814f03ec1ca838b04ae095422b80a703b2075c0788cd50213087c02c40f1821203ec11a841f07160e5412b825508ae356c701802300ee1f343e488af10a203c2084c5fd071618141ca838304ae0954226813d021204540a6c30d15c904f630585fd03a6075c00783a10247054c0aa82d10a390426053924282070b4c3c140fb87460e2c30786050706026c22e80fb080e033a07dc0fb07160e5404d825b0cf2181430783a308ba08d420f839103b2074c1c18103001605a420e80e50212160466f8d3d1a1e3452084c9fb0aa617f43028585022a04246658d291a9a349c088d377081504260838d0f19de333c6668cd3060a2992083cd0519ee33f41818a648207040c1ca838b013609540f580fb0c1e0e8c12d86810d0e182c1fc864e807f00fc4c041038c0a183c1d1809b08ba0e7c1c583830022103c06740fb81360e541c58bdb04a90326530803a815f33bc9138d708137026c1d180af04a22f8c05380c908960dcc06b40c982fe4ce4057c0a70192107c1c5839504ae11343438681015d03261d18235083e183c30283fb08b61174128809b01f634cc06440fb87f617f43078395070611ec53689f904da080410381e3107620dc8e891b301e3475c11880df8aa60bdc01d40dd804a166a06dc5fd0c0a035c93085fd0c0a160a06bc38b0706033a069c077255903266e287751a5902be11a8db7015e03246db40cf861a00ea064ccdd0746182c30783f91c3e0f945a98a6a815f07640eb81108143234c9ae409f8b5213e204cc057040a0d9411b4093900219fa048c05302dd015e1018285040901563c28c89165a1e22029c5430a92133a028c309060a414a027c07b0b0d01260249087162e458a024c04722ee15b484440478ad2159c849402f910223242b9402d805a014c024802f00a20282017c02d00a6052417581d1039a0de41bd85ed009e0d841698703005e1534016805302920d84024804703fa280a023c02d00a605241b08049016e013c2f8837b06de178c0e681d101b60374067898d0402265c17a81c31336015c2ed8993134a0f24354847504ce217c45d402f805e013402381e113122684114872e80a7012401682eb009e07340e881cb005e261c588894b1ce20144029810102060414048835f18e6034454f8011028a0b4c0e681cb151e17c42f6837b06f2015455386bf0c3e19441058719108a2a8c43b83c907d1015638181cd039605142f6837b06f2015410588f31086325c486869d0e5e2ab438b8aa88123073402781cb005a07444c380510401015692c81cd039617b41bc872f03c22aa2024c02d009e17c41bd81cd03a2072c017804900aa261c7388051052a2a3c5538091153e06bc639828d15262a44049884111e6325c35b8265047e33c2049c37b06f2082a048c1d1039607344c3837b06f20244556836301f603e433d8a92812317c41bd83790d3a03ec35a4049805a02440248361029217640e34049839a013c0e5802d03a2261c0288e71009200bc0e681cb151e17c42f6837b06f2082c4228877079e0fa2024c091005a013c0e681d10396024c08480490dca2a8a048c091039a072c027802d0092068c5514093930e301c4cd4091805a013c0e681cb00aa39c454f83c91a6a00b40e8804f039607344c38051195a252c00982bd0122009c6ae8145002236046ec807b097a3872048c02d03a2013c0e581cd130e0144656806f01921fc440b8d811bb20c0c0c34055805a01261b08149013e071a016c04f039e07340e58a1306c200b40df804f005a07340e781cb1426301c512804906c207444b6893b029e004402a8a17051a024c1e04055839e0734027802d03a225b404884ab00aa043c1c482871432089c91b8a1c80ab07340e781d1009e25b404880551276072c509814f005a301c51280490022018c1b082bd012a01ec0e28a210b9e17645138a2307fa361c65693351bc102460e781cd009e24ec0e58a13029e00b46038a250092) (ReplayFast.packedGroup 6 0x1ec058829505ea08d41429227015e333c1828244850b20ec42882851b32102c7434285854e139494982851801041e027810719e50ce621a8d24822304b4305860509fe0e2c1c882b51bae37c427283391bf20e0c1878d7902220c241e44435860a077627282a7180104b609681dc880f1e2c3a341f38c321a4a09ad38924b904b61c58383061e03240968111062200ec4fd81d903aa0fa409a8cfd1afe01ec05882f5046a16fc667413583b2075409a8d0900f602c456c823503e60ca209ac1d903aa04d4692807b05ea02b467781a51c8104d601d81d903aa091411a80b1026a46d4130840710d2104e926925c880f154c18881d903a6206456b8cf300fa038a09ac311007627ec2a98134848b0c4401d89fb0aa6102c09ac851109e20648ef8134822303241c58383061e00ec4fd831103b207546eb8df91a0a35e403d80b105ea08d40888cd2825b0e2c1c1830f007627ec2a98311025a37e46bc83090826376a096c311019200ec4fd855307d204b46bf8da1048a1d9c3a5891b0f16360a122c311007627ec04083a10d9e0e2c1ca8407046a095412d856104622f6c32c82c110a209143794407880e3644313840f8cb21a4a096c3e9019200ec4fd85530622103c21a8e1908e21254096874b0cb22aaa24ac91b123a20644358135826a1f22238c2350816214440c91fc886b03241f4840f01020e2c1ca84350cb211c4706825488e30fa401d89fb0aa60c440ec81d50d261d9c23884950472209224ace0d1ba511c63a5891b123a206456a863e886b00ec2a98311010227ec1c5839504b6101c71684138056058a207c08107160e54313862f04b604b42038dbf04720c442f78e2c880f10cc11f8bac825b0c4401d89fb03a6075c705823f11062c740968a4a87fb09b41fe80c11a5e34dc6948d41047e17ba1fec3111a0a33f468d8cf31a1a0c0c47443e986060c146d043c983b207544f5808515cd0f0642888e517b21a6c33643bb847208ba1dbc0290f910bd600982f503dd0dce0ec81d5014e02c43078605072a0e0c32b826d08b601e41b9437b8d86183c302861d191a189c22d4379801a00243c943758cae0e74917437380361e4a1b7c58712650d861c8838b0d290d6e4578dfa8683021c55d433983aa075c6098a8115f10c460278d5f0c6a35a217ac0fb0f250a5600c809a8523274411c931684f71b1c39242298fde35dc6bc80270f922792078c1d903ae03c2112c06b11f908262fe8605073e0e842c141ef83b2075400980ac83c33414009801b19a606946eb41d1802e1d420d0cd8301af0644686404f809e035a0b1c7c7102e47f2060c1d903a6075406089d702c62e740418ac682c702fc0618b6c829b18a4349404f809e07640ea81a1029a058c040807b1026375c04d801319a6376c0d2c60b0c1e074204dc1d903aa1e4c04d80ac82c7013c0d081631bae013c6ed8de502d206941044163809e34140d08de50bfa18142c2814d0aa6058c32d8235047208fc6d38de90c62007422281fb122a1a4c14f84d50ece1dec4618df082c7013c0f78da7029a0e2c1ca822504b6111448a81e102c5089600e863107220e2c0fd81e1056907be0278d0507160e540ed825503b6013c6bc839103aa0e2c1588191156a0aac0f08df083a30fe444441c3883e4bea0d0c04f1bb604540e981d702aa146c0e1412387160e0c2c080ce809f013c091811503a6075c0a982d11c7605663198e30809f048c0d0804e827b0a7c958404f81ae27ec0918115074217f40e9860503ae042409e815502a6146c26282bd0022013c0ac81d1045203ce31280f283a317f4302844b0b0d05661c58395014e096c12a8413274104f609e810983b2075c084413d8246035c2c086cb027a04541d0860b0722074c307839503ae0fe40e8879102a60af491f815903fa1afc32786530c421cf20acd23f04024ce410386fd02b1074609180d7027a04540e981d703de05520e7c0a7016104f609e83f3052905666e78db725be36fa09ec123022a074c0eb8159024604541488123022a074c0eb8155098a4b3409e85fd0c0a09ec2098586827b048c14a81d703a604540aa84c5259a14040a982bd03a204f4112862307be0e440ec81d507160e541c185810eaa029c13d807f033a09b405883dd2672080420f889711320ac4324888723be1be495081cf053107463118123022a0e842fe81d30c1e18140eb815515be074414884c504f6001403e83c70b0e48fc22f429187160e0c01d84d10d960c3a0e8c1d30246075c08a81598522055209ec123052a07640ea822503a213bc1db83b11a9204f443487c900c602b4558413d854e048c0e981d725160a6c15e82f7027a05620e8c1230f22074214ac123022a09ec0e981d7052a0552172c6cb25990a56148829485734c9c9454295800a327a148c38b070612ec067428b888a22c213dc123022a0e840e9838b0706075c0a98011057a0b4400b801d003609ec1458869048a033a146c3bb09a1091640c855313f616043e48025199e331c1228cee85170a6414e82f700761604151828587220e2c1ca83831baa0c1c6bb427b9a662ac4114c2250f9221a414c82a30c6e373a112c0250052332a0d0c1a10a3618d431b8e7883a318dc6a5417783ba141c0a6412382ee048c0d2c1dd03a6075c1688153015207420bbc1770246182c2fe81d303ae)))) (q (q (ReplayFast.packedGroup 6 0x135426d8e2702071b144c784cf081a283429240d7862204b4019809b0106291407d844d0212040c315812f03ee07d400a829f19b2035c0af92f710060482097c215020704246d88033025a04240b783110136020c226812f148a343420f823902063364011932f25f61f943444103809e0e441c18102825f3434041841f1cea08e441d87e901ae023a084c311006607640eb802b0f9a2244084812f07be087c030412f948a4eb40414109813600cc32c839f021228340978a448213053c188802b148a00cc3e4886902de04241f28ced19d2334496b8cd282df026c32c861f073e020c2268178829f00cc04d8083089a187c32c839f029e05bc0bcca770d9205da0b7c60f0c160fe41c8815d8e7a0c020a7ca4501360e7c506812f82120f940e4412d948a020c1888d83005600cc20f81d903ae04b410f842b00c104b65228d83006629a4084c311005629140e18082806701cc01980f180d233f2019c07300c6020c52280fb01020bd4019879281b72914041841f0622057c0d2882d1c69026e06d80f113f6042452286050c1e020c22e8063052a182c04d86cf09fe107c18881d303ae13940af882d150e28f40c08d768213333c03a8cdc81e3291404d80db0c0a183c041845d083e0c442728639075e008c071888b19ba283c37040df8ace29fa04dc0c90312183c302808308b611740648657148a03ec1bc809b06f61814307808308ba036c522808119d2069471a409b8fbe1814307808308ba032406d8a45083e026c005807901c61f0c44380f109aa04247298d9901be13f42a984d11cc5042630786050106116c32b8a4501f611741bc837a81e3036c52287df0c0a183c041845d013601e4071841f2611038e262831081bf475c72940db8c1e1814041845d0026291406d80fb06f2116c064865701e1020e0418a44815f0644044c311004e1f1c40b8088810f0e840b7408583b207540e7408386220e2c1c18085010e0194041830d0076154c1224083815e020c0918311010e009c042806507220e2c1ca83831b161f3446281830622142c6c14087810a02bc041831107220e2c1ca8383010e34a403e87bb00d20c6c6c185531b1602c628580b0810f02bc041831101be01f407180871a79038e32d85fd0c1e16040a340df815e020c18d81ed062204ec06f850b1bb5037e04180af0cb6106c2a9808500ce0c440ec81d3016234dc25c929b117e008c8d980e319b22f6c1308db104721eaa058c02b2535021e09d8d2e810b130c041839500f60a540ec81d501620e2c12b80af01360c6c0f78311009e182c2fe839103a60e0c0eb82e30a3e177c30f83610a0e0b4c09682a3025d020e0ec81d50212020c0e78cfc81070424042808308523622042c08104b9020e08480af062207640e980df014e020c042812b0f9a1f0c31c88af236636246cc8dfb07d2118c6c8815d01d102160438084810707540eb80831441037e18880af01be009c3e688af014e061c1f48179029d061e0538311004e1f0c8d980030fc6061c725823f045e09d405f8084830f029c18880270f9a22bc0bccdfb23ae118c2a980c10076098417b93aa82bb08fc8f440df81be34ec18880a702ba008c6658bdb010634b409582390109020e0ec81d7149e020c4be415d8f9a18e44578d4923ae0fa42a98d41007608fc17b81dc81bf0c440e981d503ae2a74510812b000618e43f18d49011e08d41f4823f1a8102260d4818701be0782043c1d903a607540438a9d010626ca043c1d903a607540448087130d0426084815d015e029c10483e9014e07540bc8e4b032210cc11f8ab88413029c0ae810902f2182c30284ff00ce07640ea8e53029e06442728341133105e64cf88af07160e0c0bc88d082bb042418881d903aa082405380b11a220ce40ae8cf286731f7c688838b07060ce21f4c6270a710ce60bc83e882bb057468d420983b2075418180a701623412084c0af0bfa07640ea8605014e02c419c810905ee00ec2c1820906063412104c2f703a607542148ba90d9600ec1048311004608e411f850f247e3382287c6cb17b648fc6df433983b2075405380b10622008c0eb8d1119ba2f6c6db8239010a04ac19c410983b2143c0e9838b0706042407180e504c2118c0bc920c8213029c00280f303b2075405380b10622008c0008109198e3344214823903b9042600281088a1f0c44013802b1a6d131601180271995130e57e8d0c892b15b48ee44718ada299221ac07d14d90ce619c897287d307640e987cd275622bc130840508c603a2042c1d903a607545908a91010a26a21e4c0c72755077618881d303ae08c45278b2103ba214219cc1d503ae285c0428a4e861f057c02042e399a206946d842458322078601381a926c5077609587c8825b07640ea8d05015a07846ed4111854e46fa057c60b07220e2c3028383061e04b408882b509fe02bc12281d503ae0fa40ee8d9903222b9c1718a1c83bb0fa40ee428589ca3002122c1d51c2635fc15383e903222b32057c0c9022204b40ec81d5015e384c6848d7f00f602c456c82350c1236aa057c0c9025a182c30284ff07160e4415a811107060c3c1e4807d015e0ce468f40af8c16181427f803b13f6013c0ec81d501620a5417a80ad046a00cc14283e9048a02ba1e4c0c907160e4415a831107060c3c01d89fb0aa6013c0ec81d5020e) (ReplayFast.packedGroup 6 0x2d7c02b80ce86ff09ac681437b8c6a3b8a1bcc44d081d0dce1cf92c480bb087c02e436f8b9e0d842c2818500fa03842d1841886c3173c9c6435387ba12c420243418a961cf219ec625025e187219cc07b0245043e15185228183196c64640958532265433f405d84020e741f9801725a623c4060805d094e00440688095021d0c5e219823f0cdd0c5603789ec86231b2426884cf0aee144406b42fb80da06a42858e2285eb10cc62342eb847a32542e5844d00360a2c31481991146151465480d685d30a9411c8d2085c7421c03d8f308527223c14942d98aa64cc215bd19d054a439214ad0d1054a45ca064c6150a360322149d1d126e90a362c084d084c70a4c17480ce818f171406386a90f3503e624586a101f222e423a425d86fe0e24136410f850e043a12bc62d0d8a4bfa126c4eb04ae0f1c97f80050c32093212bc4eb0c261854268800b049b106c4184247882a105c3098005078d091629f80d684871f743e981a0846f0cb426b4229839a167c9ce82fa84370c148a242178c460efa105c613188107ce31381f30ded08262d484a301ad02960098079014a0cf405641a1893206820f7c1ed21a608fc79f41ed847608e47b441e18d92145c26941dda3be47cc48c829b096e1b5c3a541d9892218a419080db051503c622380f083af159c1828c5d096e22fc8d98917156e08ca0eac49d01ad074e09c9028836f0bfc2e28303060a06dc3ec879683a3115c1e341cf8ad20c0c26341c984721b520e3c8511032062a0e2c2a31ea9070e15189d2835f06bc895830920dd06be1828303215506960d28f5906063cea0d2c309060a3cb20d0c28101f905561c4838f056902761af809c814f05540ad8549014d0676054861c83130c244294187842e086c067418387da0f0a0c0c6c509de00ca0bcc427177e2eb20bbc553099900ce01984ce82e70cbc0674033806622120b7c03312c905660198760829f00cc46641458066241204cc033013104be01986f4825b00cc229412b8066098a091c0330b2d048601986e8821300cc27841078066091a081c033049903ee019839281e300cc1c6409d80660272074c033062d038e019831481b700cc16c40d780660ada067c033046d0326168867081831e0c301814505d64d4a05cc07d06ed02be0aa80a785d605ca04dc39d0c5a25a2027c7cd11360f72020c6310c1900ee3e688af07921012019c5fd071618141c1804f06de013c0208033062207640ea838b0706204c04d8e8b1b3a38ec691802b00ce1f0c40a831300760c24582409b8c6e0562042c629088a124400283c2809f010405c8041009e38ec31a8e78809f18dc0278085024601f401981d503b2204c06b83111c4e143405381d10135029e713803303aa07644098d0d0f924a6c428855300760c8417b82d71c59022600b844a810b013c01981d503b2204c06b80850c6e0322042c03303aa0764027881301ae0104057404f8082013c042841f014e1abc18880c10082208445780891caa38ec23592a081130c4401380c100da1f244348089104222bc31b8e1f080605f498d8dda8183010405c40a78066006c03c80a70f25013e020804f017102be69180af1a95013e019804f01ae0c44067802b0f8e200c02080c109de135405386371a463a0c019835323ce373c14f9284819f0304019804f09de035c26a8d0d019238d40538d33000a00cc0e880f301360d4c6d8404f81ae030426a80410c16013c2fe85250622074c30281d70b06033c71d8e271b06387c28684b30ad22a240958b7c81af01cc07840cf80820c440e3802b0f8e47cc25a820a81830e2c1c180c1019d03266c181a1011234da060c0410c16013c2fe85250c0a00cc1ce92770b06030431686310c5202a47168ddb1b0636c43428e3481831b2c019839d0c1e181403f887b0c39020e22286590d15010601986230081016e003828c808300cc1ce81770d92187418881d903aa0e2c1ca8383061a00ec02088130cb21034208825b086a0ff2020c38b07060c3401d89fb0aa600cc1ce81770d92187418885fd03a6183c0eb80a70192016c041801b010a1e4c1b98079083e080424080e3040e1f343e088af0fc2100c69d8cdd038a233c020408380660e7406481770d92187432b8083000a183c1c58383061a00ec70780a70aa617f41ca847b1a6609b408380c1035e34a41818d2e810700cc1ce817707160e0c186803b0d92187406486570c1e383c02d8757014e27ec1c883c3078e4c1c5d082b524be242c324820104c2026c3e191b3010633f45ec8d9081370c44015802319b1020e3e193ab23660c0c1178d051b4e090c6f4407f800e13041e3405b80660e740bb86c90c3a032432b80a707160e0c186803b0c1e005c02d800b09821e4c70783c680b717f4019839d0192183c0eb81d908f6005c02d805902ee1b2430e865707160e0c186803b03a600440418e0f00fe0f1c0748ba10c9207f413d408383ae00cc00b81d900b2081c2fe860f08f6016c5ed80c90c0a02141b986e10762081446e82bd0a021c441c58383061a00ec4fd8311033a27fc11482651b2900ce019809b073e020c52280fb083e0c44027860b0bfa183c30280d708c2020403d82f50f260a5400380db0056069498484d509b6139466f810319d1036e0038a4501360e7c041841f0622013c30585fd19b236c401180db2612)) (q (ReplayFast.packedGroup 6 0x179611c8069107a32d2052c1010149042603e844505160c841e38ca9021213e22cfc5ad11be1a92210d03909b240ca1e5c3cb137d0ffe0e6859f18b1027e1e2809f07850fc621391d507fd0d4e2f2854501ad0b7e11d87c4850f0b7c30f83f1050e108443487c900e63cd2143c001084221844198353050e185652c81e48843043c8f0835287e30c0c79a428786a60a9408740d1860617ea02fc00500be0164068828712d506a699684271971032e36480cb09a505060d4850b02810e9641e886b14c61f321b8c2a50b110d4e312861f1e850b7e30f8f50845708ac2108d971102496495b83270e5e0dc416f87770dbd0c9e36e86d9064e1dda115c7af0f621b62113c353074a17aa087c10f129a08ac4f089c908d600a41f882db00e20edc434883b13de19d4130820504020af410381e3044e185233ac7c10fda4c3c9d54615853a27da115c22b10d220ec34083f0845708ac33f810f129a01dc33a87c88457043c4a683f10e1e02a430b8dbb0cf210a44e48355111e474411583ab079a37ea1aac83b10a239d465783548c2713442a988d08457043c4a68617015236ec56e8678821f043c03989ee821f043c33f80a9045619e41eec01306e508ae11583dd13c200a44e443dd93de27dc18183f1021e19fc34392e1107108ae1f8867b0e3d043e1f88675021e01ec33c89ef13ee08e418180030f8620cc8d98e75195e08aa087c9c90cea043c448889b0e1e02a430a861307ca03741d6841f09aa106423183dd0a02133c26d89e8821f27dc435883d021e0fc2343c3f10152185c6dd88790cf11a0608789f68cff188430f8f0a8cf70a8c4fb46798c3e18847c04675804a2722338c7c30f9a221c333c89126e90d661ac825d06191996164936e837f189c37f869309aa2eda055c0ab015a08d40df4661839232bc73a464b8c4a1b4231cc46f04ca48322aec42d0322157230dce1b0836112406b46118152002c90285b118c617942a2860f88f2035a306c4e90a22132a054c623015105b6179816c8c1704d42f6460580e601a47984125824a20ea179c2f31921180e2fe91230ada44422fec5690ad6446a297c0750a5d05f6010817c819b099406645ef854614a645080a310720af45d240cd804e03320d5c2a3114e06aa24bc955060617bc432417d80061f244198528826348cc259412789ba0aac039823b2526125c41d8837100a46cc093817d046102a62fe8131015243d22fec1310bfa187c09880a9227a188409880a9228204c4054868520f117f631280a9218917c620f88748bdf46cc18a45ed80ee1f2a2f4c65116a2192a1b1c57701ad032e399889d0e4a0d8c065422385ba088c11080ce8bc70b440ad4549860a1da42a445db8e66188434b865109520fe20ebc07703ad072603481c88bb32a5c0b945cf80de23b226bc07309ad0e2e03a838a831301cc0c4429180d20a42263c6210d55103e313840e892f137426343bb80ea20aa0a1c07702850d5603583ba808318c402041bb86aa06ea0b0c39f02c10e3e30b838e817b125c05e425789de095a146c6cb0519171603792d4833b003c0ce40838c52020a2d9c077045d16c600d88568b5f00543db45ad8c42241a104c54504110da62ed83688b4718943fd44758e661b0431086f70676241a185c7250ba61c8a16ec2af0efe064a16dc07723b501060f4845704a2046c16e86472492010400e88a30366351c3238690855301a44d14271847620ec42881e303ce08c411782db04e20a9415483470615051623a81448b3718d484c44ab895604322cbc3952715071e0398303038e46d22c1c3e5048515ce18193aa8adf10cc1f5451f854e147a0ddc5c50375153629f84ab01ad122e8f082a5091621822a5c4dd09ca43e2290c43522160aac85b451f854643b20e2c51f038a0aac79e44a584763d0222cd235031910d6151887e85e3174c22c4173886a05cc361877b0c4e1bdc1788e370d86195c19e417387d2195c313877b0d1a129436186f702e61a9439c85210b46035a0b9caf30012195c313877b0d1a1b0c37b843505e2191435d81f702e61734446875c82e7100c70a87a102e508a63d782288a93198414d454399f247821a9c7cd113622bc1a985ea8a730b3416480ce8a4b196c2c084148a473cc47b68f4b1ed21a1479f428b888a18a41458545078d147e15381c48a1f1b2426944f18ad62bb412744d788160c240e343c987922de4263cc292525058603d801902c20042262c42918e1130e03c810114e90a3e16980cf051e1a5a260c0250f9112ce03781428963128c253c54b07f10d463bd87d681cf03943e880e68303002c00280c78c5a060201fc351018d00f63bf80ce807300e401f89f2807300f401c8a7a893b05540fa448b91a61b6a0e2c1c51e8d12062d786750f1102f601a8273017a03f223dc01d025511d62fc86070a3d082e3aa820a88bb129406b445b8cb61052229c43d01ad10d6361862715d110ae00382d10719103e3bf86f71b6a1bea201c6c30cae1b4a1fec4ef131d042605c807d021211dc24843b1865e0d5c02b83b087e701f409143d589d6035a1e4c4dd0556230a0b1c06702c50ec617780ce872b127425580e4872711dc20c405b8c5a13bc36283bf00b60f121c8c3e5004a0f7420285010aa60eb426a84cc871f02a4008438d82ae153c392438b8ad247448fa83d48707) (q (ReplayFast.packedGroup 6 0x174c6e84167888e0e4c30841538036111c63181670c46036c1e140b1822a2b7a051c01b03a1027e324809e80b7005c00840579f4a18dc7cf404780ae1bec2e680470e5e028c5b0805b02a601dc0ee856701620c1402e80771d8e008c2b18abd211e091615e81e98d821ccc23e4153a01e400c0a9805d1d61016e0f4805d0df601dc0ee830500b6054c122405ba1123b1c02d80230ac6423a0f4c6fb00ee403c8039003060a017402d8eb1201a00942b141dda126050e31a90b081471cbc02385cd00ae1bec363837500ba028c1228ec6814701dc051823b0286400c31a900a8287489c41d885103c632bc0a140a381d2422a023c5cd00ae1bec3b982d102ea0d24130834506ce2d841598047014601740ba82611da22abc2348ecc8147188c03b802502a6028c3e481c92156214479d85b308ae07a411a86490c8e2d6c3474047a1261aa402385ed10a2213c8fa81dd2522423c26a862d07310ace84482b302a6428a1b3c17504c2419482d905720a62abc234905e868b0b4436383750e5e0d1403b80a301d10d1603b80a321150ace02e8eca82a70c140a942ab804a06de284929a82a7009439c4099855606c202bc7350132015c1a285cd0df60acc37d81b7068a12bc0c2809900ae17340a986fb00ee18d47d190b108d600a42b391da82a701dc0f8816902a618d485890710ace0c143a38963157e009438b8e32836f026402b85cd068a06dc37d82b380ee054c31a84e2836f1bec25786f900ee054e31a859f215902663df8057868a015c37d909320d2423426d81d680af415c2e686fb00ae41a4845823b00ee482c15e8d6f09be423a02bc34520ae173402b90030df641a403b8657095e187c37c908f09b20a9404c80a1857a0284965409984061e0c10385e71d8d015e1a290570b9a05a409482d102ea0e0c0a982f31f3e015c83485cd0d8e1c0c1a284af0df6097423f8359211a09b404c85d908de48fc1b3908f0566258415281b687071bec03b82d1241608d43b9820720d2195c257821d0c3e0e0c37c877d211e1a4c26c82a5083e30ca3aec3d723ed1d5613492e882fb0a940be47518a1a008c94d4345868a23ec84446f98c3e1b1c39985d90ef61be41ab93648ce71e2c45b43458ce617341a486fb0ea21d5452d8345005618d43a3434580ee403c18283450e72087c0128eb08eab41a43aa90930d521ce40118ec70eaf01dc2934755a01e0a5e15182968ea341947fe905300a201dc1a2821f0e72008c7604747a1621d06182873980ee2af49c493aa8b271e2c2c946738b9a19cc37d906707421b2491f907f112a415239ac92520f119ce39786fb0e7e0d2403b867309be08ec38c8cb70f9222d41ec8d851b021224847467387421b2491f908b20de1cd431a883b10d2138c33990a68e6b422c3c590088693146c1a4472f8f7e415a38cc0770f690a4e14987b48b9b1734319863721190a5e1828719057a0a5c4308865106646cc394c1e5195e17b238cc203040a081c13081e5240617b2352c0210ac518361608027256117368488635215d1726456853a8903008c958420b8d92183439a820a848b18d476640e98c6a429202dc6c9259a188c277805b08ea1a941f783ed090203a497f85a5048916e615284d923f1167e26c83ca89c7429426fc23b0351122621385cd111e474499683ab116a475c26f84e3091216e490e41a9884e167c26a81a925461d9c0cbc29f0325016e277805b032e0efc2e48ac28e2f3b348dd8f3681f316e407c45cd80ee09c2050c5bd10c21d9c05045ad80ee19c20a9c15318ca055a16ec30500de158a049c0931179088e16e8223019e1aec34b453d89aa16b21a4c6c9074204543c882d10192143c394861d0b9a1d5c9c940e98a7a065c1a4889d0b9a03a2388c3e507591c3e31785af042a11ec2ed42bf842a193415f83008dfb11d415885ac8df7166c8434461854e139404a445f873e2a920a7c6cb08c2117c27784e70cb6053c6e846f591823fba379c3050ddd1ba62e687288dcb1c8c54587248dc30a8c37742458b92091236ec06904724dc236dd091231615ac8ba46d9847608e47a846d7969e443a36ac6c909a2056428746d3a282431483c913d024e44ea24fc0770465022e077808a829b19640a643118d920c442be84d0810b127c25480848da318b4277834901c60efa35bc30705350476314865901060c8408e868e8c1f19643c3447788ee183a255c61115bd047619f811c8943006c03d81d8821b043425584a1010909362fa85f709f1091e2bb824d048d105600380a90785056e275836301ae106c20a800b09a502be057815a8d6b3d9422b91648d5f0454053454181ae15042a388dc8d57139c1b146a98d520c0c184910e8d5341a41829092866f055419b825a8d3b186420e45d18322135a29ec4ef0d8a132a1eac53d07a912962528f790472438a252c23f0949149600c837288ab13ac22a4453800e02a41e241d588a613ac29281d507850d761ae86f088a7110c22944158b92174420a439380fa0e4a34dc4ef02e5199e4578666836f2d240db8c1c8d2b12dc90083a88cff10cc33f468988661a22348c06f09091a2640f83aa8cef08fc33b43638afa0d8a21fc449087e035a1b5c36b06120c14833468780420722340c7eb075519fe9d98bd88cf7008494a467985461c7a33ac2af019d198603491c10cc1) (ReplayFast.packedGroup 6 0x3b541f2863721de01bc0148305076e1f049d588690fc2098492e8175057a405c0ff82070cf6010c09980c3009d09be31a90f1217e0c141378001004a149c76a426f816e18d487890bf02c60d9486f8dc31b8e01dc1828abd0f924eac1a6885110d208c414d826f05aa0c8c643885b04cd0d963b587fb06ca405c3c5841286cb0e84649804d8a360b443b9804d05410d8636284e90b750c6e1fd85530dc618e20c3c51b02ea1dcc2f18365030d0bc632b86cb25fa13442d882f10b561e3209ac78f0ada04d2172c51b02ea0b941b085e2809b01340ab415982b2134a189c33306250a86364851b0855058e02881630c6a43941ea9017082a42fc864807700561f343e487bd115e0a8442884d9186243a48768261063510560b1863500a243941ea841488ab01bc0348faf1b763d1220ad0172192437c1ee8f4509b601a43de43d582c61e7c3fe43c38f060bb4618821f1b72194432981050c3e4e3a12ec41f2491061e12e8186863717b424f85b30c2243c20b1c0510c6a432476a83e5004a439485f905f00e60c0c72e87c9112221a431b8baf053643bc876829f0a7a17aa028c0510c6a437c20a8163022a42fc023901700ee2dba0b1c05d0c6a3b5420a8051217e115480b8047060600940b190df00ee1e2c434931b21de1b241e18adf1e8a1d04401831b21e10f0e7d7846b00ee1f3445792a10c6e476c20f90ef0aa61b2431184d10a1e07841e183ed07a9058e023830321be01dc00d87c91e8a204c434816321d22554577869b21d9115631a841503d21fea20ac63500a2437c1c690e5082a00940548007087a417a1c6c635217e017431a90e500a2437c76a802520be0c0c1c68f4515be11f47d7438d8ad2058a18dc37521d10b9628d850e83d31b24168851b071904d618485c8821b005c314845700f2040405286f881df10b406940518c6a42fc0f490e9026a0bf487881f100a2017417e86d1217e3b541b1807d00f63ebc0868f4501de052c28f89d8826b0e8c31a90bf03d21c54874839d0c6e43bc54d8635217e07a487487ed05ca0bac7a290f1082a0c1403484c102690b9601480250fd507a60f4831b21e2196c172431b8636105602e8ed486370c140f48025063618b42779205102507a602e81e9073a3b5418d90f10cb618dc877862324890c6e01290ed060a200c7a28623240a135428f854883d3177c02e90f1060a18b476a802510063d1490284d50c6e43bc87890e5103e07a480b82bd19ce47b492e42fd888a18a432c86cb06360bf40ad80050bf207521b1c6d1088a0c8408e808506c61aac1f784aa882721441c7c3050466104c3e342d780d20b5a18fc01b088e01ec225838f00fe105422a9205063e151423b4821860e1f7a40fc2d103d1204e7a2880380d208fc9b847ef80d21fba279c447240a13cc4384801857a04fa3fec6350ff718dc87747f3861214ca3f8c0730ec51fbe9038bd88fdb001c005810903b11fae76a80891f5d1f9e18484f08da311142778181048e1b423efc56b02c51b46368849086e7006c1b947d98cb201f423b843f0831105e23b841680d701ac3e547d784721efa343c2650d0d1f4e0108b068fa309845f247cb84724b62252c23b094a2b7c7f447c5a44e2bda3dfd21105d1186e11c82308b6b009c2da8b09000622bc42887e30c351eee26d830709e10d561aa91d104491ede89283a72259047e08f86b68f6315b418491fc8f430c14181900e8f3701dc242479780ee01cc37d47938f1e2ffa2b0c0690ac118ee181863a8f1309ac169409989ca02623c3c26107711e1605281868eff208c7c6477791a210a48ea47758cb241ba09ad3ab10d204d23b8c0e318691dbe364861c86830d04326476386124eaa2b0c23924160af42b0476186062bea3adc3071069033623780cc8e8f2acc0d843ff884e0ffa30dc225085a2f64061827482ef13540bb43ff98160eaa16ec02105b90afe13c82be865b0cb41ff41d589ce07520adc4e702b50c3e011830e8a970e8c2a5411d888a04722aec0670ab904263148108841713a4105410d89420432221c6590c350536222814c848f110c12343518cae0d420a2c4bb028901fe054807e8e6b189468043c981522a820e5c4dd079101c60e587fc807701c401d472f80de253a2b9c0730ae5104e13091df08251c86959886888e344c418484708e2f19847a946f9878e281c05646498c923bb2371c303008d1b067a58dbb1db517ee2b48075060612f447b87710bf5192656f8e968c2308d417b84248be3441408a901c8bb32b1424986968a97152c26d91208ba701ac2854591883e174a2a1cef31b763d9a178c75b05e21d8a285c7cd115e10a498688d08a130a942a144b58a12142c817448f907600be44791f51b9212d41d783ad0b6e1644296848f005d109670a931107d108ae212822a8ba737ec8e583ae80b70e7402d45b19c2a0bc420145a988d217522b1c0a7099d13f62a3872089c710a437143c591e20f1496944ab8c520efa23ec569033510f621184d5078e107c27e43c589aa17c20a7c6c30bb1038e36585810cb6002c00380a9063610740a784430996038c1e2438387060fca1ccc339070702a419240db8036036c2d8436780d23c521a2d0c50276404a159c6b90905066600d8c63033212aa0a7c6cb087a16a422285810566002c0a742b38b020ff461a83d503bb))))) (q (q (q (ReplayFast.packedGroup 6 0x42343dd8f6a80c34244886918b22861eec7b7404b807a016456f8089009601848bb908920663d9c77983090c0a08e42df406180962b7c01e807d01060c841bb85530b0a16940a6823500c22cac28684b9117e46cc319918508164232041c03d00962b7c044805903de01843198491206d018684886db231617447b7404b95be00f402c80b103de041402582f30c661d24884404b9ed2422c8bf8191042d00f601e844b073e020c0258dbb00c218d484f90451e0a447c31d919e80c318d4215404b80a21d5400f8c31043e1e0c135806105a60e1c1e182ed04aa0fdc02581d707aa18d41f941d780fa196430f817f03ae1b3423c8477088610fc1a985a503e50f56028863508aa0fd2041c75500fa2b7c20a865906420ddc22292cd0b0a1b342d285a10106053425582550c86103a01ec4f108a20dfc97c8635089601441fa845507aa1964226803c89e302c420ac0510c6a1052274d0a91f0646ac1b7c1910472085e2b584d682c73cd47a881631f0902c60448adf00fa19641908377088a161405885a50b420dbc04182170c8e0802248cf6b09223bda24bd1750c6645c2248c0230cc1016602c90d488a318d4228446d8c6e41321a0c3410c9d1176015866088ab02d47b0856122c102d6151867d0169114631b919e885718dc8af8f0f0fea413220ac3d507eb18dc89743f3a23e466446091a087ab18dc1e2d1a5118246ba1c2d1450b1244f21b2c4d502650d363199174863718cc886918b05f30c1452342f3a21a23048c542f18c66450a16ac6350c660976886918b118245f201ec1210c3e1a4c347817f0d7600f43664105a20a45dc460916e80c3181c1fa81050e4e01820f4c783043e30c41e182ed07ea28220ebc07d01ca0dbc20e4199855e1bfa058c0b10b0a01f42fc8479271502c62fa85ff0a3a02ba051c02115f5026e86c92df21a50246011843c80b301640288091218a028c7d590b70136099405890cf08de0c6c82b8303019a30b48098427022a0d2417890d281633eac82b84970d05024602e809081470164028809b216e024405190cf18621e0c13082bd097a415a051c3a107e6196c054924510cd024602890b71da6028c02c805101224314058809a81df04540f440b1a16e021c8698383219e01dc76986cb25be4364058811501dd02c676981e90ce2008c809409180a23b4c85b80a300b2014404d808721a6029486780771da642dc96f90d9043a024405880efa0261f1482b409180b2014404d808721a63b4c85b8f3f04b207bc048811520ae404c181834c81230164028809b010e434c8678f3f085a188c76986cb03d20244809802302be1fbc0778a4f0d420e1442382d508ba295a052c3f30cb6059c071405980a2026c04f819903ae434486290b700a201dc26d80591f5611bc53390d3043e30c43c185270c3e0d7c17b826d078a1aec141825c80b301dc028821f18621e0c293826b04d20af417b82f906ca434c1e2841f08523cfc0098101014a016417980ce878b0af426d8051078a213486b43c58cae1b0c3bd8e15151a154c56283df0d290d9626d8db31b5e1cfc96f925b084e299c86c888b11222f34715846508da1a643b988d510d6155480986692516141462c41d7a1a2431485b90cf02d20f7479f8069038f149c18190568333017404f411f854e06c204fc051216e027c0288ed301474bcc7d5876120ad027e02890b721a23b4c04d905700e6027c86284db15ee1db401b8dc9086a15a42ef90ce813f014482b90b721a2026c051807915be006c0548117023e433c2fd82bd0332434c96f90d90ee64764280827b0e661cdc04f41998036195c22b88a309aa175c6468434823f196c0cc40a386063cfc31990d90d8e0dd486981ef05ae0ca442884350fd203042ae90ce8137014485b90db20ae026c1838ad28137014404d8ed321b642dc82b80a3202604540f48866814701cc408409b80a242dc86d90d120ae026c0518fab0ad62c041328851109e071c8fa91df023e12da051d057060e434405190c502d2136c0eb84f1219e0f7479f40a3a0ae434438e90d701460f1486740a38c5a005c86890570ad604242798364813701447699057216e026c7d592f30ec1026e02890d120ae436c85b856b01362154862409b80a242dc86d90d120ae1c7486b862d07aa433c0eb84d5013610540518f3e882b014486d90d10e3a435c769856b060e20848fe80231032404c48d881f0f26436204dc05121b61c7486b865d0136219a1eac051216e436c86890570ad60c1c1ea8f3f23fa206457b43d580a242dc86d90d120ae1c7486b862d0ad60c1c56f9205022e135440f824f21b222fc48b8bf486cb3cfc0f785d0869b008c401432387420454649418388a2060a08ec6d102390b561f787370bd104762488377023a0214241426f88d2212a0b1c56b060e14ca028c04300a2045431a90bf20be405c0398b6e80a3010c0288635219205a48724133843a1bf2021c63500a2058c02183231f5e4324014826f21be0e84099845505a90c8e3fd83a10266115486483f321be0b540158349202d0b5636582d48267432476a802506463ebc037826f21be11ac3e6813284df0a3419c84d51e8a26741374323804a1b2c1f990df00ee0b56338826f810e43a2099c89b115e22441c840438c6a43c402890bf04de3ebc021804f80de0c142934043a192) (ReplayFast.packedGroup 6 0x230405886b4821b0184023404b80ba3b6a01fc0d900c2012410b81f1007e007c0548007022e093c1fb843d10a2009420583bd047609840ba804b0c6e44a40868ee6849f01843dc403f830a01cc01f421781b2012452d8061060a166c03b816b8ace0a8c14d886923a247d43e4875d08090366030801f001602dc06c9185221e390c8b6807721262c641818af70bf620648e891f5031a062c2ea84b9096e17041a7859908ca01c609c852b00e103660308313008d02ce015866103ad02b6003800b061201cc2058437031501860308049003e05a410b824f06d611540b48007001602b483c856b00e62bdc40c818b031e14cc22680b3046a14da056c1690152001c005836f047a325432c844d0aa611e42c2816b0b4a169c12582530d1602b406c8201040a098c15e8539059612d494e436f86de18d48ab436f86e218dc31a915f2102457415884d515e1093e10b80610092007c05480070212481426a836f072e1aa4834910700e6093c11d8be8872f0e5c21fc63522490e5e054920509aa08ec52d824f2532102a1b7c01f0152018490284d5000e042410b804915e20c6c054920509aa2bc400381090c6a2304852421796d201240b189fd2125058e31a821680c3012400f816900c2058c1cb906706de3d221cbc1690ac214320b1c0610092007c003810902c606ec1cb8f530c6a3d2a1cbc25f072e1b6422e824584be482c31a82d12045058e00f80070212018402481630ac2147c7988f690a46091453941638ac210ac28288c102c613a2030c01f02d210fc024801f000e04240308b690a3601a411c850f24160af45cf86a908ba1e82287c23900d2273a030c6d700c23cec2bf8f8480c3018431b850e8a67230489e451f8c6a14121cbc05d072d147603487ca8a37075c7b8450f847201a496c910e8a1b25747ad45059ea623047bf44f3901a45da1cbc2390ac2198490583971db513c621980dc8923130457b446d89aa0ac222ad0fd0c6a43d2025c04b0c6e3d5a025c30900960fdc428443fa28a18d48b0442b9ed618cc7b744239dee18cc77d42f185e244fa20ac8eb2209103e02890d0871f10cc03492fa837706ec31a8778867746242b08f6c85632d7c3aa821d08ea033a137c7c323660e3a0ddc3f5221101260288058807f0c0c2b58136803f007c01f804921a245dc8b182972209012600f803f03760164023818500921e5c0f886a90562258c19d80b1026e3d2c3608adf21ea136c1378423072f0b44011901c8677443c15185d70652136c11c914515be3dc2158d16d026e440a0ddc03f0376125a137c3091b9222fc8d988e2846f43d456f8f4a837709bc00f803f00b2011c0c280490f2e07c43548b37026f02dc15188c115ee1c743ad8c05103247d43e4886505de0ac419d818b031a12e448b8c6d046e04dc3a6891f18ae06ea137c03f165106de319918a807f007c1cb81b7008e0144381880d06121e5c0c283c30ada02c401f911f1e9e11a413782db004a3b7a01fc56d06121d043ad8af70056219440c91d12366245c0c68bf3077a00fc3a643f780ea47448fa87c914ba2fca1cbc01f036e07c40288797008e0614189856b0612258c1cb838b061215ac058886f07ee09bc7a98f1d08d21e1c0ba43f790de0c241fb84691dc6408c012817504c2483a1fbc3b9109609840ba872c872f15ac05883971b76203a1cbc56b01621ee41518af70a6a1f2426d80250c910c4e593838b168506de0db845084df36ec03c81010026258c0558357062506de00f8051030a07c40db826f008e15a41c58397226e0c2405889631b763d5a1cbc39708d20fd21c5c38b15ed09be3cb86fb0ab217f488c91150fe6446a0dbc79707e6011c1fb81b71dce44bc012826e87ef18dc57b91d10f9216a40f9c0251e1d06de2b48397036e11a40f943f38c6e1542155c5fd22320aac76e43d58c6e3afa1e1c63523190e1e151928e86ff18d482142918c6a11b212ac101002620a2118c0251d75075e31a8f8a82cb18dc2ad403d8c6a413a00fc39f007a095402c86a9003e4224882807305464c4c14d823910d221942a191b3244e238c1689032803f00f45af8755043a033c12a86a9089601640b2861f08be075c290801f22160a447a5401f8c0a19f49898527123a08d411c801f029a3cc47b887670ad61d2a0b2c03d04aa1aa402c839f02ca443c88390690ad608ec03980b10462482c360885105a2489c80e4165807a09543548059073e05946dd8adf063601cc3b68af706fe135409984db0da50dfe12791451dfa0a8c01b431ba1260bce460908a82cb18140f6816484ab00f4028825516be1d5410e80cf0c6a46841f9911f0c3e15840eb8f7a84ab18d42258051042e095483880730ad6272c05890fd15be3d4a12ac56104aa206c12e42d38f920f6c25c425d816a420212acadf260a3cdc0128b4c842f44c4858830315ee01cc29387c9004a3c420f9c0251dc5075e32c823d192a04843d484790f021612058c2390ba1022611c840a80c342cc3bf9136809701a430d403d807a01640258061092e0e7c6dd808903ae02c411e855306360bc20ebd037230a460c8468ef70ad601cc3a840b1965618cc8488efb152a45f2044d2f906fe022432c861f047a3254226812108f22c54349408984ba18cc3ce9108810723048bc4061807a125c025803d00c218cc8849185227e)) (q (ReplayFast.packedGroup 6 0x1c412e424b8bca10a41ad41c5846a092c1298539241501c603b80710c6a0adc0e28593208907160ba877304c2081c0f2883723661b8c24f4071838a01c2162c5e509c5097602d8017078507165af81c5003d01c612e80470c6a01c212ec3c30c6a466426f91508397016c00b840f02722b7c05b801f0d8e0dd425292db1ee601a490582d1207e00ac33c4139802e125c00b8450817711a411240178272005c02d801f0176072c884825d22160b1487a8b37008e15a449884c5083e3d2c090cb5f0cae1d5430f821d019e04843be8692858b0e74314827d95361de212ec017039604e402d801f166e2d7c0e241cb802e02ec09c825d039601dc31a827ba1fa09de2cf912c84bb005c09c801f073a08de314822995361c220e5c1cb00ee272c4ee41cb803e1b0c1ba40bb802e016c05d4139802e016c05d81270272072c883910b008e0e9c12e82368397011c1148adf0c6a1edc87e4139802e049c02d80bb008e04e4883825d1e962b7c87a81cb04ed0976216827b0e3108ae0ba9020827308a456f8138845318d48928f53085a19841ed92408397474438c413b8f921c6209cc63521fa449495e823b035244ba093c051216d02ee3dc9102802f007c02d80470396049c12e80170d8e0dd403a85690606476457b82630a0220648e891f5031a175425b81a70bc602ec09d8139227e1a9c25e40bb884240a200bc01f00b6011c12e81cb024e167403a85690cbe1cfc1818af704c620648e891f50316063405d85d511ea12dc0d3841f08c6170c24384d50a5608a400b822b0c661c1c2459180845708ac8a1401795be228c2558005002e165a13dd1d10175098e2b4817309aa21d425b841f117e277c1f4425d803e016c02381cb0cae197c09390cf22ce2bdc447863322d61d7c3638b5f0eaa087496680cf038a44e43be91690c121364403422b9c72461c15281d389b219f44628891120624bc25b8baf075e157c296822a8397049c02d81ca839f433c53991648397011c0e5825d039e01d42b4830315ee476440c91d10a0206340d385e304c6074c89e813b2069074e539827703a5098e56f81ef0a6d073e2b490d30606476438685011e7e2b7c1a290c50bc6109c0d381ce84bb2dac86741cb96f609742b48af715b6072a12ecadf03de14dc04d424f854a47c210bc52123e1072e89e92df2285049e02d81270716011a0a2c55302e61ccc0c984d5028a0a7c25b88d704f507160a7830d0efa053c1978192824f0714093805100b6007c36383750c6a02d48a541c580b60144023879706062bdc1c584c10a4e15fc77f416b88da464a09bc635208d049e1f9805b80b6105402d801f0cb60e7c0939171026e197c3199175104e491209bc05b024e45c4207801f0cb60e7c8b7863322ea491441786852111049e02d840f003e0e7c22886350d8e177c91f82b7233215e484f405b8092016c03e801f0cb60e7c093813721ea05ac7a581c5220e08f42268af30aa6442c30f81ca838b43d432d823b0bbe442c33187f682d7196c1cf85e5112205348838af30fee442a0a6c433075e13642ef910a826f01f432d8137029a177c29084db0cfa155a0a6c39f029a44f411e8af320f2154c8a0876d0bb905362bf9078826f01f432d839f026e06140a6865f15e6460431981c5230d05360f7860525b104de28e8f5a824f012402d801f026e053409383dd00fa0e7c4ee807302d6167c32f8af3042e3b920b5c07d0cb601cc0b54127829a016c00f865b073e093c09342178cb60e7c0128e5d0c6e1fdc10b424f95e6197c12f89dd0a9618dc1e58217a266071608792448387019c278416b8bbe05ac012837a82d739743e487f70f6a449a093c259029a04dc024805b003e1b6409385df029613ec2a58ba7038a27040e14127a1f6049c2ef90fe829b04dc024805b029a05ac11e855315ee01cc8fa82d2829b053400f4185854a19f43fb414d80fa05ac1cf8af30cb618d431b814c82d718d405a857f22ad04de52d804900b604da0a6c2c322be3e248d685e50fed04de31a825c80b7007c32d814d00b5027e0e5912c80b705ac03e805b013e2b7c00f80c1026e06ac3848184835706240f785210651062631b8635235a1a148d24185a216049c883416b803e196c2e6814d8d8e4b3209bc07d06ea0c8422283770ea6154c2bd814d0fb208d41f784ab09aa151c25b863d06d9027e1c6809f21a904d626a8710822f00ac16d40d98c6a40cc8448af70a4e00fe9138ef2803f00fc20a801f007e103c2798117060a04d406c8772826b00fc09b813522e104de01f834d026b00fc228410d860a27c206cc207035502462b683bb083e02b2038d1990d0a4672030c02b0f16072441d826124622d1a01fc061003e05a400580b7007e024406c91451bfe43d410d91390ace01dc0238af70bf62bc440c91d123ea06340c591d70a7623d42e0834f0b32121c03840eb84fa475a06cc01f02d20364581818503e20dac0b489dd00e605a41c581372299036600f816913ba007c06c807701d60c140b540eb82d2421206cc1690b15024601f801f02d20144862403f807e0364024810d03e203aa025c04b0152001c04840eb803e018458c8185042e4424881800b022e03ac0ba826107721a8c0c440eb861201cc886878f153204d4637826108c60b1407542178152001c5788af709aa47441e3841f0776) (q (ReplayFast.packedGroup 6 0x1cb41648138832f3c7412f8b748287045400384af028607a40158163063e1e5c32e84570f16228c983800310761354505911682c73d3432c8f508287197c11d865d063e3c740d2825f080d01860218017013600f40b180810d92067408a84af00a201840f983fb02d6065c023802b028507ce58681e900561b740d783090cb241aa0b1c0170136045401e81f307f6011c0408051048a00ac0b14245a04e08a62b680b083e7010c00b86c90136067408a803d095e01440308b0d03d200ac36e81af061208a483541e9a03e19642c6406180a201a403082390102091209bcee107ca4a5a04dc051026e01d404d41b7858a179426a88af0c2501d603b8017008602cc01e83a1036e36ec39680e90c6a43f47718099000644b48e48074836f271c0b5802b00ee1b2431a850b21f9065e0db84692261048689290fb02423d420b5d0232036048478e4137802e010c01e809b026e01420b1c63522623d4c0a1c3090db904de0598adf01d200ac03b863516161e940a1912c813700f404d87b900e600f4028801700862d7c0cb81370056000c3e4883310a2058c205823b087d058e3ff912a826f02cc074c6352045026e52d803d802e010c01e838301d2011c028879716de005c1c180470792045404d412188d2092a074c03d0086005c1c180470f2e01445b78017010e02cc04dc2a30af204da03ac3650e2100f602880d90086005c364803d033a0454028865902c603a404d403d807a01d40288121005605ac00b83a11b760c1436e86350e723dda0b5c03d002e0e8403a8dbb00a2010c5af819703e5048601e8017074201d46dd80430166014409083050eae15847904121807a005c1d080751b76010c059805116be065c46085611e4502ce0268323069100f60288017074201d46dd804302420d24059803c8243010c0288075002e0e846dd8b5f0896065c0268121005605ac1d08dbb00d2075a0b5c7c9107622840f441219e5201a43eb849b20a101d602880430242005c1fd834902d61d04015807482d701dc00b83fb069219cc01e414389de0ac2090c121028600ac028804304ba18d4780914b05460e94448887d02d61c4212ec0510242050c593830515be0a8c487880e8287010c00b8b5f0286065e03e86c9032d050e028814301d32304182802b0dc201cc07441f38ac2147a0a1c05103e601cc0a141f38056236431a91a683d319e47c2412180a2010c00b812106920dfa090c0170d922d7c03e8121032f196436a85770afa1f643d386070a2213f41884121802e112c026803d0137230409b4075804a18d475d40438376005c090808700ea005c02180a9022a07a203ac0170242021c00b80430136065c1fd8047022a016403a82a303e609f4160863304ba4ac213ec57922f907ce2bf903483d330c43c181e90f11026e0dd819707f6011c4fe80508087010c0dd404b8ab2011a021c19707f6005c0908043008e012c04d857f010e45f204dc1970242010c00b92df010e2cea025c017010e026a021c121032e0fec00b80470086021c2bf804a836f3d641259100824306ec0f98197024206dc14b9184836f04840cb8297036d07ce0cb81650c6a0c1403b86370a4e07cc3a0425987421b144f14197832e06ac00b838304b206ea12ec0231ded09660908259054a09742e6827d0d6e2184432883323660794103820104c20ef213ec55b231509760908259054a196431b86330b9a1aa48c2861f1256182433e8f6b046a247411e87a90aa629ba0dcc0a90cb20e8430e84c90d8a08f40dc833a84b3005c12c81cb0372461a12cc1cb0372257a114c07d06c5072e32c83a10d8a4ec2025c637009506e631b86352359065e0cb81ab0706005a0d5c3f316f5065e09081bb032e0b541e241978c6e173431981898afe45e2090c0510b39016e0af82591491012e31a91a4803f08ec33740178096105402580170152003c00f840f00b6048454d850722de22548b141218096005c207849700b7114400f80a90a0e003c54d8635231a22548cc404b80b6005c054800f003e0484884804b04fa441a0b3c1732215012e093801f0476059c881807726f64434834818902d2012c87a4189939e40720b3d1090152003c32d92450ef1048602d80170242007c054800f0451048600b805b024e048452d807302ce00ac31a9115027704ec89241678e1218d489281b9204504e610382548243007c054847280b7016c02480d993fa011a02dc01702d202a4007801f0cb6491402d80d90fda0bc206cc01700b602a4007801f0cb649140b482f1002e02a4007801f0cb649140248167018206ac2e6405b803e012402d81690152003c00f865b248a1fb4038405b8152003c32d924502d2016c038c6350c6e457a02dc0a9001e196c92280c10c6a18dc0c490ae802f005c02d841480d705cc1f484d50b21016e00b840f00e2016c09c9171039644ec8b18e251c52007c39f806b1ece065c8b9825322de458c03b81c5003e195c5af86c70eaa0874090861f019e1df4346812d0dc60362096c2d10ee61914392830b0a2a04b2129c6850911065e00b807100b6103c09c81cb227601ac7b3916300ee007c26f916f0cae189c0b9877b038a1354349841f075e22440cb867c80d701ac8b141cba2c601dc00f86c715be0dd40f7916f0e32482c1689033244e017477940718272005c207805b0396) (ReplayFast.packedGroup 6 0x9c204dc0912206026c883805f0589026e11c809122064b7c04d910d09b206a4885409b88660ebc2f28890812344241328091220a021c1929107015212cc146833910a213547a5888f088102468848265073e01bc0b480911e960f7476d92b310a212cc0dd82c3220d02461cf82390b8a18cc428910d111e1b1c0a6923f220d012e025829280bf135426c8166809717c43979108805f00347da839d0c4600bc025910715362cda025c05d1db608ec8818021221217145838850805f003402e8edb1f6a196c0a98f4b00421982006c05900be003401786c31fa601dc31088951fae1dec1ba8fc502420a7c0c98090805f00347ed82a500be3f4c03b802f1faa021c2948fd6805f017c0068fd31fb60a9403b8d350e7e3f648f8863304763f747eb86c706ea074c7e2402d9f8a006c31481d0801b017c03780470606149c01686210d86026c02f802f0cae021c579814f02fe00341ab830d0de20e241998798805f011c01780470222045c3b09178805f3bc4010802e805b00b402f804700de0c0c293830300de050c025808722e61a94779404ba2f61a9477a402d80de00b402f804a805b00b404d805f0142036c023411780423bd4088d2df0221036e181856904c618e40c440a180de3bc401092b310a21b0c8b3826515f617140d584b305ee08d48b28e1507d20d443bd812d028900be3b09166805b017c050805d0f0630c415e802d04c200bc25e8046805f1cfc710916922720a9496584d90cfa21a406d8903005e08ec9ae81cf0ebe1d9c32b85bc8143017c08b80a1008d045e037811722d104860b984d50ef6195c8f8867d0b7a08d44578891057a10941d881be822308ec037871924164acc5848efb05a23ada050c569060601bc57b881923a21f240c680c51785026e04d81111ece01bc04382a303da47c204dc05f013602840888f651eb604847b48263008d048696f84df1edd044603787ca814301bc0888f6d1eb60a9426c91f1047607bc143865702423a540508782824301bc0be411180de08e410b40db9c3a388489c9169054a136428481e70606123a04dc05f01361b0c1ce806f01b63dac02e923f1d2a07b495988510b89036e361839d00ba48fc11c806f0cc2482c013802101b63bc409b8ef481b7459c8bc903725be0b448c1409b80de026c7b6805d02fa3a5204dc06f047201741278ef90d0e460202fc65b00be3eac04d80a90222036c192812082230e7c32d809b015249147ee8f1700d208e40888fd5022a4b747c94111813612bc09087ed0bde3f5a04dc09b0cb6044478b833900f63f5409c81851f8904e62508fd70afe3e7a088c2390a120c0c7cf405f80b20e7c32d805f015249cc1cf865b00be02a49228007001601bc08880db02720c9489d829522e645d40be860d0cfa3bcc81988910f062fe45bb892c827305a4178411180be02a409c813b02220c943c191731ece0af4174413b82d245047ad82a5047225ec18190788273017c03780e3027245cc3eb8f668273017409c405f80be177c32d90d702760ce403d83dd21a23b4c0108163218a2ed43fb416386e604ee09d90c51e7e01bc0b190d1064a415c18180870c9607bc21985271a1e3b4a0b1cf3f0276431486b806f02c6071c769416389b236bc6d9806f0cb60e7c39f80210f922ed4154930910d2240446288910c9610c4217892f096e2ebc82b92450b6e0f9c18190d911b60a743858929064d04ee02e8ed320ae00843b090d480bf177c09d816307ba087c3c18c31057a05ac0918c350346017a0b5c3dd22e60ba47b3416382220ce48b98ef30042159484441118222021c0b5411180de07b40b18ec7211e0084088416b852a3bcc7b380210e3d04ee2ef813a82c70c0c0a1850922f5050e03786850c823be49598850827701bc09c83dd0a4e0c0c79887d7211d04e6037813b028604e4846806f256621441328633096605f48c3810f0a0d050e1cf83fb0e7e3bac66d8ef719ae3be426c86331df61b1c91f8ef50d0a00bc138413b8cb6188c0a985070846008409c8143230204ec7b541438d0e3cc209dc2a50e3d04e601087610aca460209bc46f06a9036e054800b18c6111c06d841a82433f540b48fc4822f05f477840b39dea37dc8bc409b8bbe3f6a048cfd90c663f7203ac02700463a82030c6c9036d00f600b804300c2014401e86c9095e024403a81150792026c05980e9805601dc08b40b380ee2d7c449858d140a11a411d8719241647443e482c91bf61cb412a841f0f09026e08a807701d2026a03ac0b30122014401e807515be271a059c0b30056005c021809100ee0184028803d0d92020409b87c90e32021c090413780ee0dd408bc635027503a63c586350e324492059c017008602cc01e80e88137408c234808106aa05ac1ba90208123005c0308383007a1ee2030c061002e026c08a803d095e04dc1fd8077008e045c09c802b07661f243e188af10a220540488b42827318d444941179ea63d6478e84690ada045a09bc05100c2010c00b86c90136067408a803d095e050c09c8163026e01cc3ba8796826f005c257803d022a010c364819d03d200ac586800b16be1f043f081370cb2011c3b18261040229d4261820701da0c3c76e4137805641bc87d876304c208042618207026d04e60cb813900562d8c0398a5a827308ec120902700e60c245b1920b05be)))) (q (q (ReplayFast.packedGroup 6 0x1dc40ee81d480d7017400d40658c6a1bd47fc40558e661b1437b847500a900ee31a80871fdd006e035810500d60034382801b00d60034032803b0ff222bc0448091013718d4647911517e644c2048c7f9112222bc44d84af00e6026c31a809f21fa1c4404884d508d60e440b980e90b19027e87e809f2229026e0148edd1db211ac06982db116a107c2a98ee107d238541ae840281131fe4457802900e618d4647911508020b6c20f855304ad00ee006801b00d6042c42885df0e12117c01d843e80cb003400d806b00ca0224301819b0f710226044911508fa447a044c10b10a200a41328afb09660bdc0a7808880cb006c035800d02162144032809b08be00ec89581af223a0ef417d82610455026e006810b10a22d3c58083f480cb177c00d403b847618d4098401b80d60034382801b00d60034032803b0135027e23583e507fd00ee3fc80a10ff222bc76e8ed908d600ec45a8ee9010e3b8204dc06b0136019604f801b00d600343fc810b115e019489681110c6e045c1a4902308e2445208bd13700764462088c503224a1b2c1ba409f803601ac00680730ff2042c4628851013e180c0cd911122360aac43683bd0576407a04fc39d013e08dc044d11308fa447200dc06b001a1c1400d806b001a04440908117021621440448635024e449432c8c95047a11342e5812d046a04c62059130825b187c159868e824f160411e91248113042c428883b0ff2224431a812701122c2c94941278cb61b2c043819d21f604d41464121813e003208bc1171dc2042c42881210816021c77441218216214411c8e93047a16047748b011dc5045e11d810b10a217147714111801a006c0358029021620ec42881110c460c9408b92930472048457d8f5309424492090c1a5094206ba08bd12709420222088c10b10a220ec11d85c5252644b200dc07300d6003400d81111d3a3efc7dc934f1f660094062411180d6006c04dc00d11d600a4039809b0c6a0442044cf55011244d2088d12d21fa0f94062409f805201cc3e48851107608ec098409b80e63b942cf8ed8803701ac006870500d6006c76f800d223e042c42883fb04ca2c0434384b3161a026a00dc00d0c6a00a400d807b0e2d006e006801b0c6a10fc32c8629088a0c842a9809e803718d401480730f8e202c3e48851107608ec25981e304c2081c384817503fe0af400d9022820b296c00640db8e0a0032062d2c9175d0286448892310fa277204dc1531e9d01ae00680830dce020c006809b0f2e02840358aca814302840128ea507163a8a050c797159501ae01580251d360d24035409b81060034050809b010600342ef8b4d004a00b47528af723ea2cf204dc083001a026c050cb4d0056009474d811505ca01aa04dc303013602840128eab1d4a1a1428485b91d4e08e42a9823d1d1d028604d85651cba3aac44885310e21026e039849106063a7c75586850a123a9c11c84a11d1d02468c78f01026a05ca041c939001901ae31b8eac80cb18d4006405f804a3a6a01dc46b17e500b601480251d5d009e01286351d51006e0148140801b016400d80271f6a0034881910f00de41a4354856d0076008476d8c3104c20ee41de80c508b1009e00d8fb5005a003402f9109095e009c3548afa804f009c01085f107ba3b6a02fc01b005a3d2c11c84af1f6a44242e78687203a17c476d81870ef100ee83486a9007500b600d800d220a3ed488790690ad61aa401691030c72442201dc06d0f8e00ec3a7402d8ad602c47a58fb500be3b6c1ee81690059017e0108afb221100b602e90f48037003400d8fdf060a0a8c4878f1711823f5c016805f052e3f4a02fc61f0742003432c823d0942096430e8fc51fb6052c25f81f1050900b600d8fd5001a3f7c02f8fd30ace0c1415188c1121e47e47eb8f1709aa136c016405f801a006c7ef8fd5060a0a8c460890f1fae3c5c11e84a10aa60be47e2401b80360362017c5110bb5006e02f802f001a006c03283dd0d5201ac18d806d13e101ae05486cf073e19644b481b880cb017c00d81cb001a0a8c354831b053601b44348861256620cc4508ef4809f1b140ac898e803700bc006801b07ba0174027917702d2451200dc05f005e003400d82a300ca08f42a9806b01060be4779802100de1bca041c2a304363bac0378721053501ae8bb91451dfa372403792ea80cb0a8c0828065070a2b8426d88c5112212dc1d683af0aa60f7c20f827f0106131c16a401b85d618b400d8447078e019408284d5054614d418d4065a2fe3bf4037823b18bd017e006802f00be01ac0488659047a154c354908f00de0a9404d931300ca0f7411a876701521ea2048c09100bd026e16e8ec681230244460917a81230dc4845406b801a017c181806d086a1adc43088330c29019624691e080bf4624849830323c221948d98315230900be02f804f00be15840178e9480bf00347b8805f06561e0a02fc00d1ee2019477e92b310a208e42e29184805f008403792b308250036006802f024d012e03785b4805f00347da806f005e43d4048910300be441436580870096441a02fc00d1f6a00bc87a8091220601bc04d8f4b0142441c30f90f51f6a02447da90f500be12bc8818c8f08fe01ac0dd8a9b09f6259a035c06f00d607140dd40a19bb2377439f823b084e4b7c88681a92216136449883af111e) (q (ReplayFast.packedGroup 6 0x76c01e906900860104054817f0a0e441c88180730e32489c4478edb093603e203fc1a303b6002c01e90f4801704540ed803d220e002c881809103b61484834814b0152003c00380a5221e07c435480ab0ada3d2c602845700fd045604881db008204a405480070cbe066c8348521001a010c5af807304761e54055920b0046148c1648edb04aa07f4261406b89ba17ca02bd06910ea440a020c007008204540c9404180ae010401e806b13fa404a020c03d026a010401e902880d7066480e40418082407423d803c808301040358057008e15fc0cec03d202501060208007025606a2020c19900d602a4007819d08ae010405280170122052c023807f2062148481e86a903e2227a0cec19900d602a4007805903b6029402390311e3e08a481e40598332015c02c416988f6005a035c06b02d2022623d804880bf062c02f406b82d2002c0ed81690152068c257808900d606a40ce803d203906760ce8685034a412a0d4c03d2069069634286352071068e0ed80168017001c00587ed017207620cec8a914220dc4807419b83b600f20b4c1992052066404d8169000e407481980a9001e1b24192861d207a196481a88c1025601220ccc007025600f20cbc057002d064e0958016831f13540e0418b816e00a403a80211d6d062635c83950e69061e107849c8307085439a84b10c99060639a84a70c9905fe00b83a1014905560438016814b2a6c0214089812202940444133803a02440798215010e2b8c628833702aa0ad40c186bf018f31dc326409188f613bc04840b181623d2a048c133008501ae36284ef012201ac063800708a64c1c251840d099614fc06b851708f6010a063c06b012205fc0c086c50c5a13bc1fe84cf018e10342be8411001a0efc2a680e682ff13bc08a8791018e010a0acc3d30f9902e632c844501220e4c05c80d707de05620b5c4db01e903de11f8991075e222c3f291b304ea34e411782d701ee1f741a38c5a82bb36ec1d086170b5e005a04ec60702b900260068009042a0272004c00d001205ac00c817f1e2e3ed47ef800d030b4ce49b78261057a2baa0b5c16b15e619520bfc00d02d61954359817d843a085411182cd040505de00c825101e505ae367816a813b18ac100811b040607dc0fc837d013905ae006821504060034315820106be09b4124849c81df1ab439a4057800e04aa016c02d1f6a03242c7402d8192015c013812b04f24ce49b7801904c20af4077816b005a15ca0b5c307053a21948d983bc81df3f7c78b830700ce320a064c0c90b5e03ba013c0270019017e03a805f1f25009e312808702d616bc10a847b02564ce49b7801904c20d7c13682890c9e0f7c01381759fae3f1433f8f1682d705ac312800c82d705ac0ba8fc5001a021c7eb81531fa61b2c2d78fd90c6601dc7ee80ef0b4619c20bac47b001905ae31a800d07421acc16181531fc63fbc31285af00ee05ac7548f19085a11ec06e8fca82d7003400c816b0d6605ce10a86650bc105ae00683a10d6631d40adc20b0e1d054e32d815a8113196c09381530111058e10882ef03e904de1638136807300e44e18b9482b71b2c1c1833d0019056622284e70955053e08a8360826f0b2c08141018c5616ba055c23903ce370441d84d50fd204dc1e3407980522ed2009c101002601e42b68309015503ee07d8ef481d701dc0378fd2805f00bc06540ad883e214440a80ac815702ac0c7818b09ae205c11a88ab01d5050603b8140829b01f43ec85770885041e00c93450c5e041c07881fb044219d207cd10722164cf487a40d3847e10b403b80030f86034c47091b3110e19b407c8bd8828f1394154413180de04c20a2c65b073e23fa078c01901e1050e9a38eee82130e7c32c93a081d31964315801d088a03a408483c7049a13d40a3403f807e40ca049c4dd012624220a0c0691ec904ee3d387b309fa13fa09cc4e50dbd04de20f91fe826b05a417040e3821204d2044c6cb05fa038c044828c826b111414583c709f209343008ca90906116a098c07306cd04b603980691e5d031e00e80c6824f0014003812281bf10a406f4121885223440bb83a8823b0e843b7411789521932088c88f23a20412085c07717b21f3c333410588520b6446840f1820e07da03dc07b0cb603c207dcfd71b763da207cc0f923ad03a622783ed1161036e31282be816b1ebc196407180e20bc204fc62f0331013608a804c81370a445954075805601d201ec03d0019010e021800c812313ac123408581f60032041c1db0019005e00b800c80db08fc1e0406b87421b1442c40518da2196408e8629088a0014451860f010a056a01dc6351f2d006e11d8e4e801b0034028806d01b6006c006803b008e18d42978558807701ac1d080910d9200ec032c659247900ee006806d00ca00ec03680da807701ac036800d0106011c2bf803a812301b4359800c8107003400d806b0cb61604365819d186a1e0c6188d4f06b21d92035c06d01b601b4006866b00d602d4006406b801a01ac38d806d813e020c048800d005203a403680470f9a22bc043809a81d30e8432c861f0c3a028636481ba813f020c006809f18fa01ac01489dd11d601bc3e68635222a089c069409f81060244006806b00de18d40dd845f04f6447a048c083001a10fc014809080db01b4023409180de2d8a044c4eb0b02) (ReplayFast.packedGroup 6 0x83406d40278082020403f8027042a07dc62892710401009e10a82010026010400d8279024e02540d681f5055a029414f80690062009c067c26904d6033a013c6cb004e01d4306819922d502961d0815b24890256009812704f2006c03486cb006208d410082610f56214491381111de101fe04380128037004c02080070092006c01883a100fe0b0c2d78325227a3bac89c80230096034a03fc0070092006c03840659dea047c8bd4041800e010431286232189010600986cb000e00c431281530c96433c055810b004609846188ed28037026c009c069000e00c40098305006e149c4088ed28027001c86d8069006209e477e80230d520702003c2a30106076c03280430062025400d800708be004c487804105362184432883323661ca47b2811503ca081c0174041810645b47b88077022a01fc77e401380361aa2003c01b000e1aa4487400780361aa400d804100620e844bd823b000e45fc01180130ddd006e04a803107422bcc052890f01060e0c07d8797003503ee02083a1000e45940118077238632bc9d540a581060e0c0ed86e2812b025403482391242482c15e8d6f211d0256032808303b6010c5af86c9006202547b69141022a3be40b6814b0046057c3aa821d019e02948c483050b1209bc4bd8a5f22f6043c03b8235066a0de48b440a58706021c8b481a522f5025603281db010600c404a82bd040608141038261014a04540f2883b106e20e440291b323be1ac48f0830501f60e0c02340fb9dfa279c10d40a583ca20dc8d986b11e6102560ed80430d92020c1d08095022a1c4c6b78207047607bc100828702fe098430e8f710cb205042424095a5962184469806503b6010c01887131ade081c11a823b0402098404a8eeb1d2a3bd40aa813903961d9c30f8378812b4b2c43188090d92025407d813e80cb020c0188091001e181403282070402080c13082bd014a017408684811d2904360e482e900463be2052c1db01221482032c09103b61484041800f0c0a0244018805d0bce3a54034823903be20ec91387bf1df100ee2be814c80671964315811c80630194018837f00ca029401d8033014a019402f806f0c6a0434137904e821b019401e8127025502960328383007a04a400c803d0c6a413c0c28f2480cb40dc01980312062029403280331d6e00c4818903d060a028c7c981290032061478f406580ca40e4018903120260034021838308be40f4460903480cb00c481883a1021a404c006804307061b2481e837100ca40d2086c0312062043478f8019073204a481e8f9300de00da086c033206e00c48188185207a02961c1802700be1d848014033806640dc046c279007900ce13c80310c6a40c4809800d014a0e0c78f8561207900c6019810d0b5e062c046803100ee04cc1f2802500064724934826f208e021c827413382660f5401841338d9204340468031031604cc0188077046209ba0c5c635006104ce1d0904f1d7601dc54d8025032e411a086c6250065023604688cb0061026e3188132811b11ec019c03d006300c46ae8d61095e02340ce800d008600cc78f800f20520a8c310861f207206a42c48252811b1894018c0310e06026a01bd36f0fa24ce2018d03b074200c40ce80370e3221a481a8a9b070e40f201bc031033a062c7c9903b00663c7c00790290546045475b8077006e135427282b1207100ce03b823900c240a404887bf207100c60c58f9320761b2403b83a10b5e04d475b8f1f039e1fa4402888f23a21f240e89035047e10b4086808d205200c4048801d0066063c81c41d190320e8409a8f1f058640f43d89002839f062c7c983a1026a3c7c81d885110d2073c81a82c30c1640f20e7c70117b1062e81b8265031608d42d98851016e00342d787d31d6d062e13280b7001a2d540c58573200501661a4832300b1072e77e879b1de1071e0ed8f4b00c2010a0e2c2150c5e1c3c02a8545158907063e391df14e24eaa0dfc2c70596033a0abc1570a2e1ba2056c0ad02c506e625486be813b02b431282150682124c04e9350836f181c39e40ad8c4a02b463b8493060106c644583ab035f0f4c3e140fb8a0213540644007800e03ea0d2c0070b5904460038110805f001c0174121800e0482085c0070215032e00380ca820b001c082404f800e013a030c00700c1015600380548347001c2b1419b800e1b020ccc0070a15065e0038670815f001c0574167800e15020aec0070ccd055e00381e0814f001c0534033800e00ca029c00700a504d6003933e8253001c2254123800e048a08ac00702b90436003937481f3001c97e40ed800e237206cc00702ad032600384ce818f001c26640b9800e1342058c00709a500460038010815b084406340ab800e174a054c0070a49029600383dc80a302e4028405981920032020c0b70105003e56f8007800e0162005c4d502cd001e0cb81db015200f4021800f0d921874003800b0082036203fc46d0361010632c8325212615fc8bf400b800e02a4007819703b6010c364861d007a002c3cb8659002701cc179400b821a001e054800f032e076c02186c90c3a003401e80410252001c834807f0016029488786a900e6004c8818659220e1ed411d82df244e482c1038edb0592080412a882904c23d2c076856e802741a42b680410162004c76d8023244e4cbc0568494814b))) (q (ReplayFast.packedGroup 6 0x214408881531e0500c633b8ee6805b00bc003802d00ce00248d58433011a0374789402f8006019c004803d005e00ac31f88e5008210fa017c03d204210cc06e8030805b0c24017802d00120004003817a805b000c0048309005a408416b803d10a2223c17a803184f23aca016c309001200ac3f8881d0dba098411a823f005a42f2017c23f08660b5c42887e923fd00b6312821508750056012802b1d7500460298170801f003c0064009805e00b404383a1001200340218b5f0d92001c001901d21ea42dc30f811d0cb2440c03080770336008c3e080991012442c39980cb0dca14044004009801206ec01780090c561b2401980070b5e440c76d807702fa442c016802f21ea407401180ab09ca1d1c7a54009805e021c00486a90f2e4db2004c011001201bc043802f0c561aa40188213002a4dfa018c02f010e1aa4008800900de00c401080371df900c6004806f0381004632c800300fa00c4001807d0cb2004420d8e1b083a112423c84770a26031c1a98547060100c60a78030805f000401e8177014200f401d8635020200b40438ee31ea60f940dd8109042a445401787770aa64dbc03f80b0807700b44ee40318076013a016c08903b6021c0418043007a003c00386c9000601448878f4b220608a402340278bf20862008c011037615dc2be803b0a260e0c364879100a2014c06c82cf027500460948011009a010a008c00107060e8409a86050d524db2003c04d00b10006001803d25f204ac23d933926de189413c82150542006413082bd000e004458780cf005a004c000812d00621b2c0a9808701f2068c0138553034e0d040d682350092034479740498f5621442608ec5097a3bb2018c12d06d6320a013c03d000604ac00c82790226001c008847b05422c3c97c9339019e00b40098001025a067c18c8261000a08540ed936f26661afc0728607095205241b483010e7a06b4157823506620122009c12b0032001413c936f26721464289815101ae06241ca873502264ccc0724001807a000c9b782bd26720984095827905420854000813707360a7c14c886523661ac42e640018026000c01e827902560a8400282150c4a4ce497c80010192186436283412666329420c4001807a001c008801300064be499c80cf161e04ac13c82a1000a0854312847b0d5e038402584bf00620cf401381ad046a000451b85cc80971a740584031807a000c99c8007002209e409586af01c2035497c8e6b09aa004c1c181f126de0b2c15087a300322c3c067802d033e0c6413082150c4a076c23d84bf067a00c4013c3410e620652009c03d000604ac0038011003209e41508b0f25f24ce4067802d033e098410a862526de11ec3cb8013029206f41b480d501c2009c07686cb010e03e426a833d0eb2012c1a087310d7d012e18c803d03b600c60d682af046a01241ef80f507b60f64018404980924d7c1eb83d115ea303408c8a7880934d7c01883cd18fe2e5c62489f514fa1eb41a5840880632bfc60c8119150900b610a827926de11ec97c85ff0c020fe439a83010d7e1cf409b81ac804f03b42c380b10d8a1cc427f81670a8a0c02009c0af014e17fc2fb80ec802300b40014007800600f49b782cb057a04ac00c8215267202dc014826d05060e6c14f81312561000e003803d006a009c0018007007a00c4015821515c60a7c56792b08007000c0438007007a009c00980310f1621a4567836b0539000e003803d002600c4013878b10a20044015826f000611ec99c826117b245240a9915a800700c4003802b004e09bc3e1888700061f8c3c58851002212bc02480bb047e10b402582d717b219dc1128275011e475c17f846704e61654133857111922172024c031000e009c015803d04de004c31a91a70136455a009c031000e00ac01387c3110e000c8e4878b11ca004401e806300264dbc020826f057a0124365810516e2001a009c087000e00f410a80310056009c9b7826f057a18dc2ad8665059a040c00940638062001c01580270f162394008803d26de054c13782bd0082012401981648093001c01e8031005618dc8d581c5057246a2020c23f08660e3c33683df01dd009e03480118062001c01580110f16214401e821526de0af499c8261045e08d4009c13d073500461d080630022001c01e801d12ba001c03180130f2e048c0eb4013800e00f499c936f057a098410a8625003a0054039830524ba21a4432888f236608b411a816327063a441f2873f005e18d41d684e51f0d001e0098007004e010402483831ee2181401b4049802601040038f1704f2004c0208e9500260104798830301463daa013c013000e019402480271eb6026c01b8f70804f001c23d800700ca01241d081351f8a009c83c8031019a44fa013c0070032004c0328049074244e43188027042600449bf830305c5009e0038031074204d401340658742050409a80ea8093004c01883a100823d940248e950046489c4348f3106064c6c7b786c9032e0a1c7b4826f15363dc2024c279000d01060038035803204aa013c07522ce3f4c3b086fa80371aa46414007800e0122009c0070092004c10a801a8027054c009401b80261b2c19e809509aa01042d780130cae009c00d80690d9600c4100806504c210cc08583eb055219fc01a8ef0812b009c00d801307461b2c064820300ff) (q (ReplayFast.packedGroup 6 0x1408d812f0e0600443b982c3002600749b782bd001e01a401b9145231240f41da9176800b000400b821500121cd49c79333051217e4256800d0ee6004c002936f06be039c136400f8002003a006c001002e00241808c770e6a085400a800d26de06b40b7400d8002005400b80090e6a4e3c3038ca50366180427b830118ee0984001812b26de006415e816f067e027c36186050035002600083df001a00541308017042a18940018009028a007c15e847b025602b40548071000a008c0fa81ad053e033c14c817510d21a44447887322ed008e000801709261cec013401f80024dbc00b40158002005c016936e801b000400b821500061c0c00887730026007400c936f057a0034034800f9ece3d6c7b683b51e3d002600083df002e00240098acf001d004e0008192801f000400b800300320504006c001002e007410a8773002209e4312800d054e003c958872b00be19340178b0f0d7d0036000800322e64504006816a801f000400182a7251621a4430803f11a6244a006cef9004640e2004c00104c2005c0d5936f057a12f42e640038002003431a8017042a004c3b98011001201a4037800f1f7a000400b80130022005400e8002802b000400b8215001218d400680130ee60044034800f00de195415380151f8e024c7c840158002002400683e50c6a005c00982150ee60044034800f00de14c41d6889110d62b3c14c400f8002005c097813526de11ec7a98f251ec23e1c15e84608013000400b80130022085400680250c6a003c9b79339057a09843e48851045e08d41cd829f2562002487e40138002005c23d8001002e04bc31a863722be11444e5806900de3e2409a86b28023000400b8215025e1dcc34b8203158a283425482c9059a0c74157828f02de00c2007c00102d1003600086370c6a005c13c8f0f0002003431a801704f200443128215025e1dcc1618507001e00547848f01003a01dc0a1400d800200340098635002e09e478840138002005c13c8635006e01dc0348001002e3c040548e988023000400b82791e09003e000801701e6085409782c30bb2000a006c001002e09e41bd4009800209dc88f400784f2005a001c62502e50006000800326de00f2000c003007a0024006802d08f60b2410a8625059a03c431a800300020024892800721f90036001803d00120964006870f04160712006c003000206ea003c0291ea5000e00182bd0025000e001936f0085000e006936f000e000c80e8011043a003c87a400d800e000c80e87831db6008c00491070d92055c0488733040643d43918215034a00348818b5f02a61e9a009c00900261b2400382c9059a000c80e9107001e43d400f86210e66126c76d8023034a440c0a981c50196015400685170a2213b401584bb00fa105a00fc009220e442c008862504f208540788edb1e96008c0a34011a216002488383a1216e003411d8011010214840f384e5024a066a008c009220e3d2c0e385e50866440c473801f02a61da4887400f800e000c80e86c90012024402e847b001e004476d814b0a4207bc02d4013801200b40488009005a09640218013004e4d449c7831d006332040794027842a09e431281808027010c13c8215001200b43628625005e004c1c083890eaa1af40838735030608041ef826124e205d41cd806f0dda1bac05c802702a61aa49d582330042213c76d8efd23be4972013c55304b200241d0865d03d600c4013908d1bee3b1a018c0091eca44e433f9164804f009c018913f1bee3baa018c17907e20c0c6474027801202ca009c043005e0bb4004802d004e004a017c2150c4a045c18040138c02010c13c8215001200b43628625187e07d40028019046a4ce412d826106be4e0c136833f0026025c05884d50aa600cc35787350c0a069c1ef822f10a2213c40c888f23a22464017815300620634181910321ea04847a540338c02010c00980b10aa64ce4130800925e212b40728605034e08bc428884f0f9e206448c802f02a600c40c68303220643d40ae910680630024845907908721bea017c6a9031a42348488bf52125009e36282af0dda06fc01380c8805b010c10a8625013a061c1cd82e7068200b40db86be805b0d040dc8650805708242f44029805213940174029886601a411f80290d02023c3f281ae805300bc0348433005a12bc014831711ca223c1a183aa8053166411f8069086600c402284e1124e03743ea802b07561a241c7888b00521f940d08274805701144938a830faa247c4638c5700d210cc06e823f07c202d4019856f04ea1f943f487e30f86214447288a5005200ac1e683d105ae19b4112834701fe15d40da869f0fb500ce11f80690066214442483b711c206843364033847e01a45ec8273017a03f43e485c511ca1f743364031847e01a4219803304ea00c4344866d02b2239a019c06908661f940d8403180d210cc01883ab006600ec16b4033886600c41d58069006600ee1a1885080671d0c3a2843300620eac1f1823f17b200cc31a8582806712643d78599039a171406180bf0fba23e446d8079079e171a018c2810866222c448888f236601b45ec82d7068e1f74477885b00f2099a017c23f00d210cc1d789911116224444787e504ea01b407b8079048500b631b802d005e001c0048001225100b604681c3005a1b2c01780070062) (ReplayFast.packedGroup 4 0xc0008017006a001c0028f4a800f0014000847b000e441488190f50852002406f910e801300040039103220a002483480571262002a004c009006a11ec006800521ea4d6400080351e9608fc88284db14ce264434c9108801b001c0029102801300148834007800e001483440078002001c0029104800f0034003800f0012001476d8fb500420304354910f0fbe02a47a5400f8022001c00780051db5003e006800f118a00140a28b3f221d003e72e802109b600140098fb4801b0004007800d0746001c039800509f6152c8828edb00263ed401080c507be085404283010a9e00e2009c001000a44141cf813503763d2c3f3910f0c4a3462006c00d001f0014885400d801e0034008c00521e900360038011001201cc0028edb220e3ed40068021221e1f0c03d87e51e9608fc0c8808a802300040038ef3001201cc7ea80210f8e477c4aa9104801f0004315801122760074071800e8023004400980010c5600740714013802218ac32c839f248a01c2008c161001e3d6c26e87e72289003e00080e8801b15ac184806a800f000400340098002005c00e8128800b000400b82150402000400b8215000a046c004800f00d22b3c006400f800610aa006c00904c2320c18185cc801300040018017042a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39189 : (runProg 6 (evenMask 217) (s39189,get4 s39189 0) p39189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h21 h50 h51 h57 h67 h74 h77 h83 h85 h89 h99 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s39189 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R Z7297 u77 77),(R u1 Z8 1)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4875,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5601,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2478 112),(R Z6536 u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z247,Z3618,(R (R Z7449 u77 77) u119 119),Z247⟩,⟨(R u32 Z1221 32),Z5022,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2027 u119 119),Z5784,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2776,(R Z6700 u119 119),Z2776,Z2776⟩⟩,⟨⟨Z380,Z3848,(R Z7696 u89 89),Z380⟩,⟨(R u21 Z1480 21),Z5167,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨Z2998,(R Z6859 u119 119),Z2998,Z2998⟩⟩,⟨⟨Z633,Z4744,(R (R Z7791 u99 99) u119 119),Z633⟩,⟨(R u96 Z1645 96),Z5304,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2338,(R (R Z6313 u77 77) u99 99),Z2338,Z2338⟩,⟨Z3204,Z7028,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,(R Z7348 u89 89),(R u1 Z89 1)⟩,⟨(R u116 Z1028 116),Z4912,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1925,Z5633,Z1925,Z1925⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6571 u99 99),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z288,Z3658,(R Z7471 u77 77),Z288⟩,⟨Z1309,Z5066,Z1309,Z1309⟩,⟨(R u112 Z2065 112),Z5836,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2797,(R Z6739 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z3874,(R Z7715 u89 89),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1523 32),Z5213,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2238,Z6092,Z2238,Z2238⟩,⟨(R Z3046 u115 115),Z6924,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4765,(R Z7829 u119 119),(R (R Z720 u74 74) u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5427,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2375 112),(R Z6346 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3253,(R Z7077 u77 77),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3510,Z7372,(R Z162 u2 2)⟩,⟨Z1113,Z4934,Z1113,Z1113⟩,⟨Z1954,Z5704,Z1954,Z1954⟩,⟨(R u116 Z2670 116),(R Z6598 u99 99),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z309,Z3703,(R Z7519 u89 89),Z309⟩,⟨Z1376,Z5101,Z1376,Z1376⟩,⟨Z2116,Z5934,Z2116,Z2116⟩,⟨(R u113 Z2921 113),(R Z6779 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z538 u9 9),Z4080,(R Z7738 u99 99),(R Z538 u9 9)⟩,⟨(R u96 Z1561 96),Z5234,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2274 112),Z6150,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3108,Z6952,Z3108,Z3108⟩⟩,⟨⟨(R Z772 u77 77),Z4783,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1760,Z5476,Z1760,Z1760⟩,⟨(R u48 Z2408 48),Z6384,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3319,(R Z7126 u89 89),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3553,(R Z7408 u77 77),(R Z192 u67 67)⟩,⟨Z1148,Z4981,Z1148,Z1148⟩,⟨Z1976,Z5733,Z1976,Z1976⟩,⟨Z2748,(R Z6640 u119 119),Z2748,Z2748⟩⟩,⟨⟨Z346,Z3810,Z7543,Z346⟩,⟨(R u32 Z1430 32),Z5138,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u10 Z2151 10),Z6010,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z2978,(R Z6834 u89 89),Z2978,Z2978⟩⟩,⟨⟨(R u10 Z568 10),Z4524,(R Z7765 u119 119),(R u10 Z568 10)⟩,⟨(R u96 Z1604 96),Z5263,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2309,(R Z6259 u99 99),Z2309,Z2309⟩,⟨Z3155,(R Z6997 u119 119),Z3155,Z3155⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4843,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1819,Z5508,Z1819,Z1819⟩,⟨(R u48 Z2458 48),(R Z6501 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3352,Z7147,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,(R Z7302 u77 77),(R u65 Z23 65)⟩,⟨(R Z1010 u19 19),Z4896,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1900,Z5606,Z1900,Z1900⟩,⟨(R u112 Z2482 112),Z6542,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z267,Z3633,(R (R Z7454 u77 77) u99 99),Z267⟩,⟨(R u96 Z1236 96),Z5042,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z5794,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2780,Z6708,Z2780,Z2780⟩⟩,⟨⟨Z392,Z3860,(R (R (R Z7701 u89 89) u99 99) u119 119),Z392⟩,⟨(R u21 Z1486 21),Z5184,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2203,Z6062,Z2203,Z2203⟩,⟨(R u51 Z3008 51),(R Z6874 u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z640 u9 9),Z4752,(R Z7795 u99 99),(R Z640 u9 9)⟩,⟨(R u96 Z1649 96),Z5309,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2346 u77 77),(R Z6318 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3208,(R Z7032 u119 119),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,(R Z7353 u99 99),(R u1 Z101 1)⟩,⟨(R u21 Z1050 21),Z4917,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1931,Z5648,Z1931,Z1931⟩,⟨(R u113 Z2554 113),(R Z6575 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z293,Z3665,(R Z7481 u77 77),Z293⟩,⟨Z1325,Z5070,Z1325,Z1325⟩,⟨(R u112 Z2073 112),Z5852,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2807,(R Z6744 u119 119),Z2807,Z2807⟩⟩,⟨⟨Z512,Z3878,(R Z7725 u89 89),Z512⟩,⟨(R u32 Z1533 32),Z5218,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2242,(R Z6110 u77 77),Z2242,Z2242⟩,⟨(R Z3051 u115 115),Z6931,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z735,Z4769,Z7847,Z735⟩,⟨(R (R Z1734 u2 2) u33 33),Z5453,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2385 112),Z6361,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3262 u119 119),Z7085,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z179,Z3517,Z7389,Z179⟩,⟨Z1134,Z4953,Z1134,Z1134⟩,⟨Z1958,Z5711,Z1958,Z1958⟩,⟨(R u116 Z2674 116),Z6609,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z321,Z3735,(R Z7527 u119 119),Z321⟩,⟨(R u83 Z1395 83),Z5107,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2128,Z5956,Z2128,Z2128⟩,⟨(R u113 Z2933 113),(R Z6785 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z544,Z4116,Z7743,Z544⟩,⟨(R u32 Z1575 32),Z5239,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),Z6158,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3128 u57 57),(R Z6982 u89 89),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z777,Z4802,Z777,Z777⟩,⟨Z1770,Z5480,Z1770,Z1770⟩,⟨(R u112 Z2428 112),(R Z6388 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3325,Z7132,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3560,(R (R (R Z7435 u77 77) u89 89) u99 99),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u83 Z1180 83),Z4992,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1989,Z5743,Z1989,Z1989⟩,⟨(R (R Z2755 u50 50) u53 53),Z6648,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z351 u67 67),Z3823,(R Z7557 u119 119),(R Z351 u67 67)⟩,⟨(R u96 Z1444 96),Z5142,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2165,Z6018,Z2165,Z2165⟩,⟨Z2984,(R Z6838 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z590,Z4720,(R Z7773 u99 99),Z590⟩,⟨(R u96 Z1608 96),Z5267,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2313,(R Z6278 u119 119),Z2313,Z2313⟩,⟨Z3163,(R Z7004 u99 99),Z3163,Z3163⟩⟩,⟨⟨Z920,Z4851,Z920,Z920⟩,⟨(R Z1843 u52 52),Z5538,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2464 48),(R Z6514 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3378,Z7153,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3436,(R Z7309 u89 89),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u83 Z1017 83),Z4903,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1911,Z5615,Z1911,Z1911⟩,⟨(R u112 Z2487 112),(R Z6556 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z275,Z3641,(R (R Z7459 u77 77) u99 99),Z275⟩,⟨(R u96 Z1244 96),Z5058,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z5812,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2784,(R Z6716 u77 77),Z2784,Z2784⟩⟩,⟨⟨Z404,Z3864,(R Z7705 u89 89),Z404⟩,⟨(R (R Z1515 u77 77) u89 89),Z5192,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2218,Z6070,Z2218,Z2218⟩,⟨Z3028,(R Z6880 u119 119),Z3028,Z3028⟩⟩,⟨⟨(R u10 Z676 10),Z4757,Z7809,(R u10 Z676 10)⟩,⟨(R u96 Z1653 96),Z5368,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2350 48),(R Z6330 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3225,Z7058,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z146,Z3467,(R Z7362 u99 99),Z146⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4923,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1942,Z5661,Z1942,Z1942⟩,⟨(R u113 Z2558 113),(R (R Z6586 u99 99) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z297,Z3672,(R (R Z7485 u77 77) u119 119),Z297⟩,⟨(R (R Z1354 u74 74) u89 89),Z5078,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2084,Z5868,Z2084,Z2084⟩,⟨Z2844,(R Z6764 u77 77),Z2844,Z2844⟩⟩,⟨⟨Z520,Z3885,(R (R Z7729 u89 89) u119 119),Z520⟩,⟨(R u96 Z1547 96),Z5224,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2249 48),Z6130,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3078 u52 52),(R (R Z6937 u77 77) u99 99),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z739,Z4774,Z739,Z739⟩,⟨Z1749,Z5457,Z1749,Z1749⟩,⟨(R u112 Z2389 112),(R Z6366 u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7092,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3524,Z7396,Z184⟩,⟨Z1140,Z4958,Z1140,Z1140⟩,⟨Z1963,Z5720,Z1963,Z1963⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6617,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z329,Z3757,(R Z7532 u99 99),Z329⟩,⟨(R u83 Z1406 83),Z5120,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2134,Z5974,Z2134,Z2134⟩,⟨Z2958,(R Z6792 u77 77),Z2958,Z2958⟩⟩,⟨⟨Z557,Z4196,(R Z7750 u119 119),Z557⟩,⟨(R u32 Z1580 32),Z5247,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2292,(R Z6234 u77 77),Z2292,Z2292⟩,⟨Z3133,(R Z6987 u89 89),Z3133,Z3133⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4808,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1774,Z5490,Z1774,Z1774⟩,⟨(R u112 Z2432 112),Z6396,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3331,Z7136,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3578,(R (R (R Z7440 u77 77) u89 89) u119 119),(R u1 Z207 1)⟩,⟨(R u32 Z1206 32),Z5008,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1996,Z5747,Z1996,Z1996⟩,⟨Z2763,Z6684,Z2763,Z2763⟩⟩,⟨⟨Z356,Z3827,(R Z7563 u119 119),Z356⟩,⟨(R u96 Z1452 96),Z5146,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2176,Z6029,Z2176,Z2176⟩,⟨Z2990,(R Z6848 u99 99),Z2990,Z2990⟩⟩,⟨⟨Z616,Z4735,(R (R Z7778 u99 99) u119 119),Z616⟩,⟨(R u32 Z1632 32),Z5281,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2318,Z6290,Z2318,Z2318⟩,⟨Z3179,(R Z7008 u99 99),Z3179,Z3179⟩⟩,⟨⟨Z927,Z4858,Z927,Z927⟩,⟨Z1859,Z5561,Z1859,Z1859⟩,⟨(R u48 Z2469 48),(R Z6522 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3386,Z7164,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3447,Z7317,(R u65 Z67 65)⟩,⟨(R u116 (R u83 Z1022 83) 116),Z4907,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1920,Z5626,Z1920,Z1920⟩,⟨(R u113 Z2515 113),Z6566,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z282,Z3647,(R (R Z7464 u77 77) u119 119),Z282⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5062,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z5830,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z2793 51),(R Z6727 u119 119),(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨(R u10 Z471 10),Z3870,(R Z7710 u89 89),(R u10 Z471 10)⟩,⟨Z1519,Z5203,Z1519,Z1519⟩,⟨Z2228,Z6084,Z2228,Z2228⟩,⟨Z3035,(R Z6897 u119 119),Z3035,Z3035⟩⟩,⟨⟨Z680,Z4761,(R Z7823 u119 119),Z680⟩,⟨(R u96 Z1657 96),Z5414,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2361 48),(R Z6338 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3235,Z7066,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z158,Z3493,(R Z7367 u99 99),Z158⟩,⟨(R u21 Z1101 21),Z4928,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1948,Z5679,Z1948,Z1948⟩,⟨(R u116 Z2665 116),(R Z6593 u99 99),(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z302,Z3680,(R Z7514 u89 89),Z302⟩,⟨(R (R Z1358 u74 74) u89 89),Z5093,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5872,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z2878 116),Z6774,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z531,Z4032,(R Z7733 u99 99),Z531⟩,⟨(R u96 Z1557 96),Z5228,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),(R Z6136 u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u116 Z3092 116),(R Z6943 u77 77),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z748,Z4778,Z748,Z748⟩,⟨Z1755,Z5462,Z1755,Z1755⟩,⟨(R u48 Z2403 48),Z6372,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7121 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3533,(R Z7403 u77 77),(R Z188 u67 67)⟩,⟨(R Z1144 u85 85),Z4969,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1970,Z5727,Z1970,Z1970⟩,⟨(R u113 Z2713 113),Z6626,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z336,Z3761,(R Z7537 u99 99),Z336⟩,⟨(R u32 Z1420 32),Z5128,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,(R Z5994 u99 99),Z2144,Z2144⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6829 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4220,Z7760,(R Z563 u67 67)⟩,⟨(R u96 Z1600 96),Z5259,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2303,Z6253,Z2303,Z2303⟩,⟨Z3151,(R Z6991 u89 89),Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4827,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1784 51),Z5501,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2436 112),(R (R Z6497 u89 89) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3339,(R (R Z7141 u99 99) u119 119),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3614,(R (R Z7444 u77 77) u99 99),(R u65 Z221 65)⟩,⟨(R u32 Z1215 32),Z5013,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,Z5751,Z2018,Z2018⟩,⟨Z2770,(R Z6694 u119 119),Z2770,Z2770⟩⟩,⟨⟨Z374,Z3831,(R Z7690 u89 89),Z374⟩,⟨(R u21 Z1471 21),Z5158,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R Z2185 u74 74),Z6040,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2994,(R Z6853 u99 99),Z2994,Z2994⟩⟩,⟨⟨Z622,Z4740,(R (R Z7787 u99 99) u119 119),Z622⟩,⟨(R u32 Z1637 32),Z5291,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2327,(R (R Z6306 u77 77) u89 89),Z2327,Z2327⟩,⟨Z3184,Z7017,Z3184,Z3184⟩⟩,⟨⟨(R Z933 u81 81),Z4865,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1866 u99 99),Z5585,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2474 112),(R Z6530 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3394,(R Z7169 u119 119),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3417,(R (R Z7298 u77 77) u99 99),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4878,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5602,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2479 112),Z6538,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z261,Z3619,(R Z7450 u77 77),Z261⟩,⟨(R u96 Z1229 96),Z5028,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2028 u99 99) u119 119),Z5785,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2777,Z6702,Z2777,Z2777⟩⟩,⟨⟨Z385,Z3849,(R (R Z7697 u89 89) u99 99),Z385⟩,⟨(R u21 Z1483 21),Z5173,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2192,Z6048,Z2192,Z2192⟩,⟨Z2999,Z6861,Z2999,Z2999⟩⟩,⟨⟨Z634,Z4746,(R (R Z7792 u99 99) u119 119),Z634⟩,⟨(R u96 Z1646 96),Z5305,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2343 u77 77),(R (R Z6314 u77 77) u99 99),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3205,Z7029,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3455,(R (R Z7349 u89 89) u119 119),(R u1 Z90 1)⟩,⟨(R u116 Z1030 116),Z4913,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1927,Z5634,Z1927,Z1927⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6572 u99 99),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z289,Z3660,(R Z7473 u77 77),Z289⟩,⟨(R u10 Z1315 10),Z5067,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u112 Z2067 112),Z5837,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u51 Z2804 51),Z6740,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z3875,(R Z7717 u89 89),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1530 32),Z5214,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2239 u99 99),Z6094,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3047 u115 115),Z6927,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z721 u77 77),Z4766,(R Z7843 u119 119),(R Z721 u77 77)⟩,⟨Z1712,Z5430,Z1712,Z1712⟩,⟨(R u112 Z2376 112),(R Z6348 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3259 u119 119),(R (R Z7078 u77 77) u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3512,(R Z7373 u119 119),(R Z164 u2 2)⟩,⟨Z1114,Z4935,Z1114,Z1114⟩,⟨Z1955,Z5706,Z1955,Z1955⟩,⟨(R u116 Z2671 116),(R Z6599 u99 99),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z310,Z3704,(R Z7521 u89 89),Z310⟩,⟨Z1383,Z5104,Z1383,Z1383⟩,⟨Z2119,Z5943,Z2119,Z2119⟩,⟨(R u113 Z2924 113),(R (R Z6782 u77 77) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z539,Z4088,(R Z7739 u99 99),Z539⟩,⟨Z1570,Z5235,Z1570,Z1570⟩,⟨(R u112 Z2275 112),Z6151,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3109,Z6954,Z3109,Z3109⟩⟩,⟨⟨(R Z773 u77 77),Z4792,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1761,Z5477,Z1761,Z1761⟩,⟨(R u48 Z2410 48),(R Z6385 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3321,(R Z7127 u89 89),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z194,Z3555,(R Z7409 u77 77),Z194⟩,⟨(R u21 Z1163 21),Z4984,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1977,Z5734,Z1977,Z1977⟩,⟨Z2749,Z6642,Z2749,Z2749⟩⟩,⟨⟨(R Z347 u67 67),Z3813,Z7547,(R Z347 u67 67)⟩,⟨(R u32 Z1431 32),Z5139,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2153,Z6012,Z2153,Z2153⟩,⟨Z2979,(R (R Z6835 u89 89) u119 119),Z2979,Z2979⟩⟩,⟨⟨(R u10 Z569 10),Z4536,(R Z7769 u99 99),(R u10 Z569 10)⟩,⟨(R u96 Z1605 96),Z5264,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2310,Z6261,Z2310,Z2310⟩,⟨Z3156,Z6998,Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4848,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1820,Z5511,Z1820,Z1820⟩,⟨(R u48 Z2460 48),(R Z6502 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3372,(R Z7148 u119 119),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3427,(R (R Z7303 u77 77) u119 119),(R u65 Z28 65)⟩,⟨(R (R Z1014 u19 19) u52 52),Z4897,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1901,Z5607,Z1901,Z1901⟩,⟨(R u112 Z2483 112),Z6550,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z268 u2 2),Z3635,(R (R Z7456 u77 77) u99 99),(R Z268 u2 2)⟩,⟨(R u96 Z1238 96),Z5053,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z5795,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2781,Z6710,Z2781,Z2781⟩⟩,⟨⟨Z395,Z3861,(R (R Z7702 u89 89) u99 99),Z395⟩,⟨Z1489,Z5185,Z1489,Z1489⟩,⟨Z2204,(R Z6065 u99 99),Z2204,Z2204⟩,⟨Z3009,Z6875,Z3009,Z3009⟩⟩,⟨⟨(R Z643 u9 9),Z4753,(R Z7796 u99 99),(R Z643 u9 9)⟩,⟨(R u96 Z1650 96),Z5312,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2347 u77 77),(R Z6322 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3210,(R Z7033 u119 119),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,Z7357,(R u1 Z103 1)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4919,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1932,Z5649,Z1932,Z1932⟩,⟨(R u113 Z2555 113),(R Z6576 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z294,Z3666,(R Z7482 u77 77),Z294⟩,⟨(R u10 Z1327 10),Z5071,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2074 112),Z5859,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2811 u53 53),Z6745,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z517,Z3879,(R Z7726 u89 89),Z517⟩,⟨(R u32 Z1534 32),Z5220,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),Z6113,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3052,(R Z6932 u77 77),Z3052,Z3052⟩⟩,⟨⟨Z736,Z4770,Z7848,Z736⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5454,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2386 112),Z6362,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3264,(R Z7086 u99 99),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z180,Z3519,(R Z7392 u119 119),Z180⟩,⟨Z1137,Z4955,Z1137,Z1137⟩,⟨Z1959,Z5712,Z1959,Z1959⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6610,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z323,Z3741,Z7528,Z323⟩,⟨(R u83 Z1403 83),Z5110,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2130,Z5958,Z2130,Z2130⟩,⟨(R u113 Z2936 113),(R Z6786 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z545,Z4124,(R Z7744 u119 119),Z545⟩,⟨(R u32 Z1576 32),Z5240,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),Z6162,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6983 u89 89) u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4804,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u51 Z1771 51),Z5484,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2429 112),Z6390,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3326,(R Z7133 u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3561,(R (R Z7436 u77 77) u89 89),(R u1 Z201 1)⟩,⟨(R u83 Z1191 83),Z5001,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1990,Z5744,Z1990,Z1990⟩,⟨(R (R Z2756 u50 50) u53 53),Z6652,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z352 u67 67),Z3824,Z7558,(R Z352 u67 67)⟩,⟨(R u96 Z1445 96),Z5143,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2167,Z6020,Z2167,Z2167⟩,⟨Z2985,(R Z6839 u99 99),Z2985,Z2985⟩⟩,⟨⟨Z600,Z4732,(R Z7774 u99 99),Z600⟩,⟨(R u32 Z1628 32),Z5272,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2314,(R Z6280 u119 119),Z2314,Z2314⟩,⟨Z3165,(R (R Z7005 u99 99) u119 119),Z3165,Z3165⟩⟩,⟨⟨Z921,Z4852,Z921,Z921⟩,⟨(R Z1844 u52 52),Z5540,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2466 48),(R Z6516 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3380,(R Z7154 u119 119),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3437,(R Z7311 u99 99),(R u65 Z62 65)⟩,⟨(R u83 Z1018 83),Z4904,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1917,Z5618,Z1917,Z1917⟩,⟨(R u113 Z2507 113),Z6558,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3642,(R (R Z7460 u77 77) u99 99),Z276⟩,⟨(R u96 Z1245 96),Z5059,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z5813,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2785,(R Z6720 u89 89),Z2785,Z2785⟩⟩,⟨⟨Z405,Z3866,(R Z7707 u89 89),Z405⟩,⟨(R (R Z1516 u77 77) u85 85),Z5194,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2219,Z6074,Z2219,Z2219⟩,⟨Z3029,Z6883,Z3029,Z3029⟩⟩,⟨⟨(R u10 Z677 10),Z4758,(R Z7812 u119 119),(R u10 Z677 10)⟩,⟨(R u96 Z1654 96),Z5372,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2351 48),(R Z6332 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3226,(R Z7059 u99 99),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z147,Z3488,(R Z7363 u99 99),Z147⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4924,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1943,Z5662,Z1943,Z1943⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R Z6588 u99 99) u119 119),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z298,Z3675,(R Z7488 u77 77),Z298⟩,⟨(R Z1355 u89 89),Z5083,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5869,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2864,(R Z6768 u89 89),Z2864,Z2864⟩⟩,⟨⟨Z522,Z3886,(R Z7730 u89 89),Z522⟩,⟨(R u96 Z1548 96),Z5225,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),Z6132,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u116 Z3080 116),(R Z6939 u77 77),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z740,Z4775,Z740,Z740⟩,⟨Z1750,Z5459,Z1750,Z1750⟩,⟨(R u112 Z2390 112),(R Z6367 u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7118 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3525,(R (R Z7400 u77 77) u89 89),Z185⟩,⟨Z1141,Z4960,Z1141,Z1141⟩,⟨Z1966,Z5721,Z1966,Z1966⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6618,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z330,Z3758,(R Z7534 u99 99),Z330⟩,⟨(R Z1409 u89 89),Z5122,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2135,(R Z5986 u89 89),Z2135,Z2135⟩,⟨Z2959,(R Z6797 u99 99),Z2959,Z2959⟩⟩,⟨⟨(R Z559 u67 67),Z4200,Z7751,(R Z559 u67 67)⟩,⟨(R u32 Z1581 32),Z5253,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2295,Z6237,Z2295,Z2295⟩,⟨Z3137,(R (R Z6988 u89 89) u119 119),Z3137,Z3137⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4811,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1775 51),Z5491,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2433 112),Z6398,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3333,(R Z7137 u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3579,(R (R Z7441 u77 77) u89 89),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1209 32),Z5010,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1997,Z5748,Z1997,Z1997⟩,⟨Z2764,Z6686,Z2764,Z2764⟩⟩,⟨⟨Z357,Z3828,Z7564,Z357⟩,⟨(R u96 Z1456 96),Z5147,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2179,Z6030,Z2179,Z2179⟩,⟨Z2991,(R Z6849 u99 99),Z2991,Z2991⟩⟩,⟨⟨(R Z617 u74 74),Z4736,(R Z7779 u99 99),(R Z617 u74 74)⟩,⟨(R u32 Z1633 32),Z5287,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2319,Z6292,Z2319,Z2319⟩,⟨Z3180,Z7009,Z3180,Z3180⟩⟩,⟨⟨(R Z930 u81 81),Z4861,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u116 Z1860 116),Z5564,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2471 48),(R Z6524 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3388,Z7165,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3449,(R Z7343 u89 89),(R u65 Z68 65)⟩,⟨(R u83 Z1023 83),Z4908,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1922,Z5630,Z1922,Z1922⟩,⟨(R u113 Z2516 113),Z6568,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z283,Z3651,(R Z7465 u77 77),Z283⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5063,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z5831,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z2794 51),Z6732,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R u10 Z472 10),Z3871,(R Z7711 u89 89),(R u10 Z472 10)⟩,⟨(R u32 Z1520 32),Z5208,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2231,(R Z6086 u119 119),Z2231,Z2231⟩,⟨Z3037,(R Z6917 u77 77),Z3037,Z3037⟩⟩,⟨⟨Z695,Z4762,Z7824,Z695⟩,⟨(R u96 Z1658 96),Z5417,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2362 48),(R Z6340 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3236,(R (R Z7071 u77 77) u89 89),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z159,Z3495,(R Z7368 u99 99),Z159⟩,⟨(R u21 Z1102 21),Z4929,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1950,Z5686,Z1950,Z1950⟩,⟨(R u116 Z2666 116),(R Z6594 u99 99),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z305,Z3688,(R Z7515 u89 89),Z305⟩,⟨(R Z1359 u74 74),Z5095,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2110,Z5875,Z2110,Z2110⟩,⟨(R u116 Z2879 116),(R Z6775 u119 119),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z532,Z4052,(R Z7734 u99 99),Z532⟩,⟨(R u96 Z1558 96),Z5230,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),Z6138,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u116 Z3093 116),(R Z6945 u77 77),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z749,Z4779,Z749,Z749⟩,⟨Z1756,Z5463,Z1756,Z1756⟩,⟨(R u48 Z2404 48),Z6376,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7123 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3536,(R Z7404 u77 77),(R Z189 u67 67)⟩,⟨(R Z1145 u85 85),Z4971,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1971,Z5728,Z1971,Z1971⟩,⟨(R u113 Z2724 113),Z6633,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z340,Z3762,(R Z7538 u99 99),Z340⟩,⟨(R u32 Z1424 32),Z5132,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u10 Z2145 10),(R Z5995 u99 99),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6830 u89 89) u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4228,Z7762,(R Z564 u67 67)⟩,⟨(R u96 Z1601 96),Z5260,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2304,Z6254,Z2304,Z2304⟩,⟨Z3152,(R Z6992 u99 99),Z3152,Z3152⟩⟩,⟨⟨Z883,Z4828,Z883,Z883⟩,⟨(R u51 Z1785 51),Z5504,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2437 112),(R (R Z6498 u89 89) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3340,(R Z7142 u99 99),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3615,(R Z7445 u77 77),(R u65 Z227 65)⟩,⟨(R u32 Z1216 32),Z5014,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2024 u99 99) u119 119),Z5752,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2771,(R Z6696 u119 119),Z2771,Z2771⟩⟩,⟨⟨Z377,Z3832,(R Z7692 u89 89),Z377⟩,⟨(R u21 Z1474 21),Z5160,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R Z2186 u74 74),(R Z6041 u77 77),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2995,(R Z6854 u99 99),Z2995,Z2995⟩⟩,⟨⟨Z626,Z4741,(R Z7788 u99 99),Z626⟩,⟨(R u32 Z1639 32),Z5293,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2329,(R (R Z6308 u77 77) u89 89),Z2329,Z2329⟩,⟨Z3189,(R Z7018 u119 119),Z3189,Z3189⟩⟩,⟨⟨(R Z934 u81 81),Z4866,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨(R u112 Z2475 112),(R Z6532 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3395,Z7170,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R Z7299 u77 77),(R u65 Z20 65)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4884,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5603,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2480 112),Z6540,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z262,Z3620,(R Z7452 u77 77),Z262⟩,⟨(R u96 Z1232 96),Z5030,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2029 u99 99) u119 119),Z5788,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z2778,Z6704,Z2778,Z2778⟩⟩,⟨⟨Z386,Z3854,(R (R Z7698 u89 89) u99 99),Z386⟩,⟨(R u21 Z1484 21),Z5178,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2193,(R Z6058 u89 89),Z2193,Z2193⟩,⟨(R u51 Z3004 51),(R Z6865 u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z638,Z4749,(R (R Z7793 u99 99) u119 119),Z638⟩,⟨(R u96 Z1647 96),Z5306,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2344 u77 77),(R (R Z6315 u77 77) u99 99),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3206,Z7030,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,(R Z7350 u89 89),(R u1 Z92 1)⟩,⟨(R u116 Z1031 116),Z4915,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1929,Z5635,Z1929,Z1929⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6573 u99 99),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z290,Z3661,(R (R Z7479 u77 77) u119 119),Z290⟩,⟨Z1316,Z5068,Z1316,Z1316⟩,⟨(R u112 Z2070 112),Z5848,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u51 Z2805 51),Z6741,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z3876,(R (R Z7723 u89 89) u119 119),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1531 32),Z5216,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2240 u99 99),Z6098,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3049 u115 115),(R Z6928 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z723 u74 74),Z4767,(R Z7844 u119 119),(R Z723 u74 74)⟩,⟨Z1723,Z5432,Z1723,Z1723⟩,⟨(R u112 Z2377 112),(R Z6357 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3260,(R Z7080 u77 77),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3514,(R Z7379 u119 119),(R Z165 u2 2)⟩,⟨Z1121,Z4942,Z1121,Z1121⟩,⟨Z1956,Z5707,Z1956,Z1956⟩,⟨(R u116 Z2672 116),(R Z6600 u99 99),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z318,Z3706,(R Z7522 u99 99),Z318⟩,⟨(R Z1385 u19 19),Z5105,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2121,Z5951,Z2121,Z2121⟩,⟨(R u113 Z2927 113),(R Z6783 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,Z4092,(R Z7740 u99 99),Z541⟩,⟨(R u32 Z1573 32),Z5236,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),(R Z6154 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3115,(R Z6955 u119 119),Z3115,Z3115⟩⟩,⟨⟨(R Z774 u77 77),Z4799,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1762,Z5478,Z1762,Z1762⟩,⟨(R u48 Z2411 48),(R Z6386 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,(R Z7128 u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3557,(R Z7410 u77 77),(R u1 Z195 1)⟩,⟨(R u21 Z1164 21),Z4985,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1980,Z5736,Z1980,Z1980⟩,⟨Z2750,Z6644,Z2750,Z2750⟩⟩,⟨⟨(R Z348 u67 67),Z3816,(R Z7548 u119 119),(R Z348 u67 67)⟩,⟨(R u32 Z1432 32),Z5140,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u10 Z2156 10),(R Z6014 u119 119),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z2982,(R Z6836 u89 89),Z2982,Z2982⟩⟩,⟨⟨(R u10 Z580 10),Z4596,(R Z7771 u99 99),(R u10 Z580 10)⟩,⟨(R u96 Z1606 96),Z5265,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2311,Z6273,Z2311,Z2311⟩,⟨Z3157,(R Z7001 u99 99),Z3157,Z3157⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4849,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z5534,Z1822,Z1822⟩,⟨(R u48 Z2461 48),(R Z6506 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3375,Z7149,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3433,(R Z7304 u77 77),(R u65 Z30 65)⟩,⟨(R Z1015 u52 52),Z4900,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1905,Z5609,Z1905,Z1905⟩,⟨(R u112 Z2484 112),Z6552,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3637,(R (R (R Z7457 u77 77) u99 99) u119 119),(R Z270 u2 2)⟩,⟨(R u96 Z1241 96),Z5056,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z5810,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2782,Z6712,Z2782,Z2782⟩⟩,⟨⟨Z401,Z3862,(R (R Z7703 u89 89) u99 99),Z401⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5186,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2205,(R Z6066 u99 99),Z2205,Z2205⟩,⟨(R u51 Z3016 51),(R Z6878 u119 119),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z644 u9 9),Z4754,(R Z7799 u119 119),(R Z644 u9 9)⟩,⟨(R u96 Z1651 96),Z5342,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2348,(R Z6324 u77 77),Z2348,Z2348⟩,⟨Z3211,Z7036,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z113 u19 19),Z3464,(R Z7358 u119 119),(R Z113 u19 19)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4920,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1934,Z5652,Z1934,Z1934⟩,⟨(R u113 Z2556 113),(R Z6582 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z295,Z3668,(R (R Z7483 u77 77) u119 119),Z295⟩,⟨Z1348,Z5072,Z1348,Z1348⟩,⟨(R u112 Z2076 112),Z5862,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,Z6746,Z2840,Z2840⟩⟩,⟨⟨Z518,Z3880,(R (R Z7727 u89 89) u119 119),Z518⟩,⟨(R u32 Z1535 32),Z5221,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2247 48),Z6114,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3075,(R (R Z6935 u77 77) u89 89),Z3075,Z3075⟩⟩,⟨⟨Z737,Z4771,(R Z7849 u119 119),Z737⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5455,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2387 112),Z6364,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7088,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z181,Z3521,(R Z7393 u119 119),Z181⟩,⟨Z1138,Z4956,Z1138,Z1138⟩,⟨Z1960,Z5713,Z1960,Z1960⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z6614 u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z326,Z3750,Z7529,Z326⟩,⟨(R u83 Z1404 83),Z5116,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2131,Z5966,Z2131,Z2131⟩,⟨(R Z2942 u89 89),(R (R Z6789 u77 77) u119 119),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z548,Z4148,Z7747,Z548⟩,⟨(R u32 Z1577 32),Z5241,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),Z6166,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6984 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4805,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1772,Z5486,Z1772,Z1772⟩,⟨(R u112 Z2430 112),Z6392,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3327,Z7134,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3572,(R (R Z7437 u77 77) u89 89),(R u1 Z205 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5002,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1991,Z5745,Z1991,Z1991⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6676 u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z353,Z3825,(R Z7561 u119 119),Z353⟩,⟨(R u96 Z1446 96),Z5144,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2168,Z6022,Z2168,Z2168⟩,⟨Z2988,Z6840,Z2988,Z2988⟩⟩,⟨⟨(R Z612 u74 74),Z4733,(R Z7775 u99 99),(R Z612 u74 74)⟩,⟨(R u32 Z1629 32),Z5277,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2315,Z6282,Z2315,Z2315⟩,⟨Z3175,(R Z7006 u99 99),Z3175,Z3175⟩⟩,⟨⟨Z923,Z4854,Z923,Z923⟩,⟨(R u116 Z1856 116),Z5541,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2467 48),(R (R Z6518 u89 89) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3384,Z7155,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3445,Z7315,(R u65 Z64 65)⟩,⟨(R u116 (R u83 Z1019 83) 116),Z4905,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨Z1918,Z5624,Z1918,Z1918⟩,⟨(R u113 Z2508 113),Z6560,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,Z3644,(R Z7461 u77 77),Z277⟩,⟨(R u96 Z1247 96),Z5060,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z5815,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2786,(R Z6722 u99 99),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R (R Z7708 u89 89) u119 119),(R u65 Z447 65)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5197,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2225,Z6076,Z2225,Z2225⟩,⟨Z3031,(R Z6886 u77 77),Z3031,Z3031⟩⟩,⟨⟨(R u10 Z678 10),Z4759,(R Z7813 u119 119),(R u10 Z678 10)⟩,⟨(R u96 Z1655 96),Z5375,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2352 48),(R (R Z6334 u77 77) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3228,Z7063,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z148,Z3489,(R Z7365 u99 99),Z148⟩,⟨Z1095,Z4926,Z1095,Z1095⟩,⟨Z1945,Z5671,Z1945,Z1945⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z6590 u99 99),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z299,Z3677,(R Z7512 u89 89),Z299⟩,⟨(R (R Z1356 u74 74) u89 89),Z5089,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5870,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2865 u52 52),Z6769,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z529,Z3976,(R Z7731 u89 89),Z529⟩,⟨(R u96 Z1549 96),Z5226,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2255 48),(R Z6133 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3081,(R Z6941 u77 77),Z3081,Z3081⟩⟩,⟨⟨Z745,Z4776,Z745,Z745⟩,⟨Z1751,Z5460,Z1751,Z1751⟩,⟨Z2401,(R Z6368 u99 99),Z2401,Z2401⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7119 u89 89) u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3528,(R Z7401 u77 77),Z186⟩,⟨(R Z1142 u85 85),Z4961,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1968,Z5723,Z1968,Z1968⟩,⟨(R u116 Z2680 116),Z6622,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z334,Z3759,(R (R Z7535 u99 99) u119 119),Z334⟩,⟨(R u32 Z1414 32),Z5125,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2136,Z5990,Z2136,Z2136⟩,⟨Z2962,(R Z6802 u119 119),Z2962,Z2962⟩⟩,⟨⟨(R Z560 u67 67),Z4212,Z7753,(R Z560 u67 67)⟩,⟨(R u32 Z1582 32),Z5257,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2300,Z6238,Z2300,Z2300⟩,⟨Z3139,(R Z6989 u89 89),Z3139,Z3139⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4812,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u51 Z1782 51),Z5492,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2434 112),Z6400,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3335,(R Z7138 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3589,(R (R Z7442 u77 77) u89 89),(R u1 Z212 1)⟩,⟨(R u32 Z1210 32),Z5011,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2002,Z5749,Z2002,Z2002⟩,⟨Z2768,Z6688,Z2768,Z2768⟩⟩,⟨⟨Z359,Z3829,(R (R Z7688 u89 89) u99 99),Z359⟩,⟨(R u96 Z1458 96),Z5149,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2183,Z6037,Z2183,Z2183⟩,⟨Z2992,(R Z6851 u99 99),Z2992,Z2992⟩⟩,⟨⟨Z620,Z4737,(R Z7780 u99 99),Z620⟩,⟨(R u32 Z1634 32),Z5288,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2320,(R Z6293 u77 77),Z2320,Z2320⟩,⟨Z3181,Z7011,Z3181,Z3181⟩⟩,⟨⟨(R Z931 u81 81),Z4862,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u116 Z1863 116),Z5565,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2472 112),(R Z6526 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3392,(R Z7167 u119 119),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3451,(R (R Z7344 u89 89) u99 99),(R u65 Z71 65)⟩,⟨(R u116 (R u83 Z1024 83) 116),Z4910,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z1923,Z5631,Z1923,Z1923⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z6569 u99 99),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z286,Z3654,(R Z7469 u77 77),Z286⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5064,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z5833,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2795,(R Z6737 u89 89),Z2795,Z2795⟩⟩,⟨⟨(R u10 Z475 10),Z3872,(R Z7713 u89 89),(R u10 Z475 10)⟩,⟨(R u32 Z1521 32),Z5211,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2236 u99 99),(R Z6088 u119 119),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3041,(R Z6921 u89 89),Z3041,Z3041⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4763,(R Z7827 u119 119),(R (R Z718 u74 74) u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2363 48),(R Z6342 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3249,(R Z7072 u77 77),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z160,Z3496,(R Z7369 u99 99),Z160⟩,⟨(R u21 Z1104 21),Z4930,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1951,Z5692,Z1951,Z1951⟩,⟨(R u116 Z2668 116),(R Z6596 u99 99),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z306,Z3697,(R Z7517 u89 89),Z306⟩,⟨Z1360,Z5097,Z1360,Z1360⟩,⟨Z2113,Z5879,Z2113,Z2113⟩,⟨(R u116 Z2885 116),Z6776,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R Z533 u9 9),Z4064,(R Z7736 u99 99),(R Z533 u9 9)⟩,⟨(R u96 Z1559 96),Z5231,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),Z6142,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3101,(R Z6948 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z768,Z4780,Z768,Z768⟩,⟨Z1757,Z5468,Z1757,Z1757⟩,⟨(R u48 Z2405 48),Z6381,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3317,(R (R Z7124 u89 89) u119 119),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3538,(R Z7406 u77 77),(R Z190 u67 67)⟩,⟨(R Z1146 u85 85),Z4979,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1972,Z5730,Z1972,Z1972⟩,⟨(R (R Z2731 u85 85) u119 119),Z6636,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z341,Z3763,Z7541,Z341⟩,⟨(R u32 Z1425 32),Z5133,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u10 Z2146 10),Z5998,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6831 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z4240,(R Z7763 u119 119),Z565⟩,⟨(R u96 Z1602 96),Z5261,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2305,(R Z6257 u99 99),Z2305,Z2305⟩,⟨Z3153,Z6994,Z3153,Z3153⟩⟩,⟨⟨Z894,Z4831,Z894,Z894⟩,⟨(R Z1787 u33 33),Z5505,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2456 48),(R (R Z6499 u89 89) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3341,(R Z7143 u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3616,(R Z7446 u77 77),(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),Z5015,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2025 u99 99),Z5766,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2774,(R Z6697 u119 119),Z2774,Z2774⟩⟩,⟨⟨Z378,Z3842,(R (R Z7693 u89 89) u119 119),Z378⟩,⟨Z1476,Z5164,Z1476,Z1476⟩,⟨(R Z2187 u74 74),(R Z6042 u77 77),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2996,(R Z6855 u99 99),Z2996,Z2996⟩⟩,⟨⟨Z628,Z4742,(R Z7789 u99 99),Z628⟩,⟨(R u32 Z1642 32),Z5298,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2332,(R Z6309 u77 77),Z2332,Z2332⟩,⟨Z3193,Z7019,Z3193,Z3193⟩⟩,⟨⟨(R u83 Z967 83),Z4868,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1873,Z5592,Z1873,Z1873⟩,⟨(R u112 Z2476 112),(R Z6534 u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3397,(R Z7293 u77 77),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3420,(R Z7300 u77 77),(R u65 Z21 65)⟩,⟨Z989,Z4894,Z989,Z989⟩,⟨Z1899,Z5604,Z1899,Z1899⟩,⟨(R u112 Z2481 112),Z6541,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z263,Z3632,(R (R Z7453 u77 77) u99 99),Z263⟩,⟨(R u96 Z1235 96),Z5037,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z5792,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2779,Z6706,Z2779,Z2779⟩⟩,⟨⟨Z391,Z3859,(R (R Z7700 u89 89) u99 99),Z391⟩,⟨Z1485,Z5183,Z1485,Z1485⟩,⟨Z2202,Z6061,Z2202,Z2202⟩,⟨(R u51 Z3007 51),Z6866,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z639 u9 9),Z4751,(R Z7794 u99 99),(R Z639 u9 9)⟩,⟨(R u96 Z1648 96),Z5308,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2345 u77 77),(R Z6317 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3207,(R Z7031 u119 119),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,(R Z7352 u89 89),(R u1 Z99 1)⟩,⟨(R u21 Z1044 21),Z4916,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1930,Z5636,Z1930,Z1930⟩,⟨(R u113 Z2553 113),(R Z6574 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z292,Z3663,(R Z7480 u77 77),Z292⟩,⟨(R u10 Z1317 10),Z5069,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u112 Z2071 112),Z5849,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u51 Z2806 51),Z6743,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z3877,(R Z7724 u89 89),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1532 32),Z5217,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2241 u99 99),Z6106,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3050 u115 115),Z6929,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z724,Z4768,(R Z7845 u119 119),Z724⟩,⟨(R (R Z1733 u33 33) u50 50),Z5436,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2378 112),(R Z6358 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3261 u119 119),(R Z7081 u77 77),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z178,Z3515,(R Z7388 u119 119),Z178⟩,⟨Z1133,Z4945,Z1133,Z1133⟩,⟨Z1957,Z5709,Z1957,Z1957⟩,⟨(R u116 Z2673 116),Z6601,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z320,Z3733,Z7524,Z320⟩,⟨(R u83 Z1394 83),Z5106,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2122,Z5954,Z2122,Z2122⟩,⟨(R u113 Z2930 113),(R (R Z6784 u77 77) u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z542,Z4104,Z7741,Z542⟩,⟨(R u32 Z1574 32),Z5237,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),(R Z6156 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3121,Z6956,Z3121,Z3121⟩⟩,⟨⟨Z775,Z4800,Z775,Z775⟩,⟨Z1763,Z5479,Z1763,Z1763⟩,⟨Z2427,(R Z6387 u119 119),Z2427,Z2427⟩,⟨Z3323,Z7130,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3559,(R (R Z7434 u77 77) u89 89),(R u1 Z199 1)⟩,⟨(R Z1173 u19 19),Z4989,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z1988,Z5737,Z1988,Z1988⟩,⟨Z2754,Z6646,Z2754,Z2754⟩⟩,⟨⟨(R Z349 u67 67),Z3817,Z7549,(R Z349 u67 67)⟩,⟨(R u96 Z1440 96),Z5141,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,(R Z6016 u119 119),Z2164,Z2164⟩,⟨Z2983,(R Z6837 u89 89),Z2983,Z2983⟩⟩,⟨⟨(R u10 Z581 10),Z4624,(R (R Z7772 u99 99) u119 119),(R u10 Z581 10)⟩,⟨(R u96 Z1607 96),Z5266,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2312,Z6274,Z2312,Z2312⟩,⟨Z3158,(R Z7002 u99 99),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4850,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1833,Z5537,Z1833,Z1833⟩,⟨(R u48 Z2462 48),(R Z6508 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3376,Z7150,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3434,(R Z7306 u77 77),(R u65 Z32 65)⟩,⟨(R u83 Z1016 83),Z4902,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1906,Z5610,Z1906,Z1906⟩,⟨(R u112 Z2485 112),(R Z6554 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3639,(R (R Z7458 u77 77) u99 99),(R Z272 u2 2)⟩,⟨(R u96 Z1242 96),Z5057,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z5811,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2783,Z6713,Z2783,Z2783⟩⟩,⟨⟨Z403,Z3863,(R (R Z7704 u89 89) u99 99),Z403⟩,⟨(R (R Z1514 u85 85) u89 89),Z5189,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2209,(R Z6068 u99 99),Z2209,Z2209⟩,⟨Z3026,(R Z6879 u119 119),Z3026,Z3026⟩⟩,⟨⟨Z671,Z4756,(R Z7808 u119 119),Z671⟩,⟨(R u96 Z1652 96),Z5362,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2349 48),(R Z6329 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3222,(R Z7057 u89 89),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z141,Z3465,Z7360,Z141⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4922,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1937,Z5658,Z1937,Z1937⟩,⟨(R u113 Z2557 113),(R Z6584 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z296,Z3670,(R (R Z7484 u77 77) u119 119),Z296⟩,⟨Z1351,Z5077,Z1351,Z1351⟩,⟨Z2083,Z5865,Z2083,Z2083⟩,⟨Z2843,Z6747,Z2843,Z2843⟩⟩,⟨⟨Z519,Z3881,(R (R Z7728 u89 89) u119 119),Z519⟩,⟨(R u96 Z1546 96),Z5222,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2248 48),(R Z6126 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3077 u52 52),(R Z6936 u77 77),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z738,Z4773,(R Z7851 u119 119),Z738⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5456,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2388 112),(R Z6365 u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7091 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z182,Z3522,(R Z7394 u119 119),Z182⟩,⟨Z1139,Z4957,Z1139,Z1139⟩,⟨Z1962,Z5716,Z1962,Z1962⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z6616 u119 119),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z328,Z3756,(R Z7531 u99 99),Z328⟩,⟨Z1405,Z5117,Z1405,Z1405⟩,⟨Z2133,(R Z5970 u77 77),Z2133,Z2133⟩,⟨Z2946,(R Z6790 u77 77),Z2946,Z2946⟩⟩,⟨⟨Z550,Z4172,Z7749,Z550⟩,⟨(R u32 Z1578 32),Z5242,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),Z6168,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3132,(R Z6985 u89 89),Z3132,Z3132⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4806,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u51 Z1773 51),Z5487,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2431 112),Z6394,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3328,Z7135,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3575,(R (R Z7439 u77 77) u89 89),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1203 32),Z5007,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1993,Z5746,Z1993,Z1993⟩,⟨(R (R Z2759 u50 50) u53 53),Z6680,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z354,Z3826,(R Z7562 u119 119),Z354⟩,⟨(R u96 Z1450 96),Z5145,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,Z6026,Z2170,Z2170⟩,⟨Z2989,(R Z6844 u119 119),Z2989,Z2989⟩⟩,⟨⟨(R Z614 u74 74),Z4734,(R Z7777 u99 99),(R Z614 u74 74)⟩,⟨(R u32 Z1630 32),Z5280,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2316,Z6288,Z2316,Z2316⟩,⟨Z3176,(R Z7007 u99 99),Z3176,Z3176⟩⟩,⟨⟨Z926,Z4857,Z926,Z926⟩,⟨(R u116 Z1858 116),Z5558,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2468 48),(R (R Z6520 u89 89) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3385,(R Z7163 u119 119),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3446,(R Z7316 u119 119),(R u65 Z65 65)⟩,⟨(R u83 Z1021 83),Z4906,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1919,Z5625,Z1919,Z1919⟩,⟨(R u113 Z2509 113),Z6564,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z281,Z3645,(R Z7463 u77 77),Z281⟩,⟨(R (R Z1275 u9 9) u17 17),Z5061,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2048 48),Z5816,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z2792 51),Z6723,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z3869,(R Z7709 u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5198,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2227,Z6081,Z2227,Z2227⟩,⟨Z3032,(R Z6892 u99 99),Z3032,Z3032⟩⟩,⟨⟨Z679,Z4760,(R Z7814 u119 119),Z679⟩,⟨(R u96 Z1656 96),Z5376,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2360 48),(R (R Z6336 u77 77) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3234,(R Z7064 u119 119),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z150,Z3491,(R (R Z7366 u99 99) u119 119),Z150⟩,⟨(R u21 Z1096 21),Z4927,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1946,Z5674,Z1946,Z1946⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6592 u99 99),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z300,Z3679,(R (R Z7513 u89 89) u99 99),Z300⟩,⟨(R (R Z1357 u74 74) u89 89),Z5091,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5871,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2866 u52 52),(R Z6770 u99 99),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z530,Z3984,(R Z7732 u89 89),Z530⟩,⟨(R u96 Z1556 96),Z5227,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),(R Z6134 u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u116 Z3086 116),(R (R Z6942 u77 77) u119 119),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z747,Z4777,Z747,Z747⟩,⟨Z1753,Z5461,Z1753,Z1753⟩,⟨(R u48 Z2402 48),Z6370,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7120 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3531,(R (R Z7402 u77 77) u99 99),Z187⟩,⟨(R Z1143 u85 85),Z4962,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1969,Z5724,Z1969,Z1969⟩,⟨(R u113 Z2712 113),Z6624,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z335,Z3760,(R Z7536 u99 99),Z335⟩,⟨(R u32 Z1419 32),Z5127,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2139,(R Z5993 u99 99),Z2139,Z2139⟩,⟨Z2965,Z6803,Z2965,Z2965⟩⟩,⟨⟨(R Z562 u67 67),Z4216,(R Z7759 u119 119),(R Z562 u67 67)⟩,⟨(R u96 Z1599 96),Z5258,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2302,(R Z6250 u89 89),Z2302,Z2302⟩,⟨Z3145,(R Z6990 u89 89),Z3145,Z3145⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4817,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1783,Z5493,Z1783,Z1783⟩,⟨(R u112 Z2435 112),(R Z6494 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3337,(R Z7140 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3613,(R (R Z7443 u77 77) u89 89),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1212 32),Z5012,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2007,Z5750,Z2007,Z2007⟩,⟨Z2769,(R Z6692 u119 119),Z2769,Z2769⟩⟩,⟨⟨Z365,Z3830,(R Z7689 u89 89),Z365⟩,⟨Z1466,Z5152,Z1466,Z1466⟩,⟨(R Z2184 u74 74),Z6038,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2993,(R (R Z6852 u99 99) u119 119),Z2993,Z2993⟩⟩,⟨⟨Z621,Z4738,(R Z7781 u99 99),Z621⟩,⟨(R u32 Z1636 32),Z5290,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2326,(R Z6294 u77 77),Z2326,Z2326⟩,⟨Z3182,(R Z7012 u119 119),Z3182,Z3182⟩⟩,⟨⟨(R Z932 u81 81),Z4863,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u116 Z1864 116),Z5583,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2473 112),(R Z6528 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3393,(R Z7168 u119 119),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3452,(R Z7345 u89 89),(R Z87 u74 74)⟩,⟨(R u116 (R u83 Z1025 83) 116),Z4911,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨Z1924,Z5632,Z1924,Z1924⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6570 u99 99),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z287,Z3656,(R (R Z7470 u77 77) u119 119),Z287⟩,⟨Z1307,Z5065,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z5834,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2796,Z6738,Z2796,Z2796⟩⟩,⟨⟨(R u10 Z478 10),Z3873,(R (R Z7714 u89 89) u119 119),(R u10 Z478 10)⟩,⟨(R u32 Z1522 32),Z5212,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2237 u99 99),Z6090,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3044,(R Z6923 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4764,(R Z7828 u119 119),(R (R Z719 u74 74) u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5423,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2364 48),(R Z6344 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3250,(R (R Z7073 u77 77) u99 99),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z161,Z3509,Z7370,Z161⟩,⟨(R u21 Z1105 21),Z4932,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1953,Z5697,Z1953,Z1953⟩,⟨(R u116 Z2669 116),(R Z6597 u99 99),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z308,Z3701,(R (R Z7518 u89 89) u119 119),Z308⟩,⟨Z1363,Z5100,Z1363,Z1363⟩,⟨Z2115,(R Z5895 u77 77),Z2115,Z2115⟩,⟨(R Z2890 u119 119),Z6777,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z536 u9 9),Z4068,(R (R Z7737 u99 99) u119 119),(R Z536 u9 9)⟩,⟨(R u96 Z1560 96),Z5233,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2273 112),Z6149,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3105,(R Z6950 u99 99),Z3105,Z3105⟩⟩,⟨⟨(R Z771 u77 77),Z4782,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1759,Z5473,Z1759,Z1759⟩,⟨(R u48 Z2407 48),Z6382,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3318,(R Z7125 u89 89),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3543,(R (R Z7407 u77 77) u119 119),(R Z191 u67 67)⟩,⟨Z1147,Z4980,Z1147,Z1147⟩,⟨Z1974,Z5731,Z1974,Z1974⟩,⟨Z2734,(R Z6638 u119 119),Z2734,Z2734⟩⟩,⟨⟨Z342,Z3764,(R Z7542 u119 119),Z342⟩,⟨(R u32 Z1426 32),Z5137,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2150,Z6002,Z2150,Z2150⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6832 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u10 Z567 10),Z4512,(R Z7764 u119 119),(R u10 Z567 10)⟩,⟨(R u96 Z1603 96),Z5262,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2306,(R Z6258 u99 99),Z2306,Z2306⟩,⟨Z3154,Z6996,Z3154,Z3154⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4833,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1818,Z5507,Z1818,Z1818⟩,⟨(R u48 Z2457 48),(R (R Z6500 u89 89) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3351,(R Z7144 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3617,(R Z7448 u77 77),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1219 32),Z5016,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2026 u99 99) u119 119),Z5778,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨Z2775,(R Z6698 u119 119),Z2775,Z2775⟩⟩,⟨⟨Z379,Z3847,(R Z7694 u89 89),Z379⟩,⟨(R u21 Z1477 21),Z5166,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R Z2188 u74 74),Z6045,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2997,Z6858,Z2997,Z2997⟩⟩,⟨⟨Z632,Z4743,(R Z7790 u99 99),Z632⟩,⟨(R u96 Z1643 96),Z5303,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2333,(R Z6310 u77 77),Z2333,Z2333⟩,⟨Z3202,(R Z7027 u119 119),Z3202,Z3202⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4871,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5597,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2477 112),(R Z6535 u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3399,(R (R Z7296 u77 77) u89 89),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39189 ok39189)
