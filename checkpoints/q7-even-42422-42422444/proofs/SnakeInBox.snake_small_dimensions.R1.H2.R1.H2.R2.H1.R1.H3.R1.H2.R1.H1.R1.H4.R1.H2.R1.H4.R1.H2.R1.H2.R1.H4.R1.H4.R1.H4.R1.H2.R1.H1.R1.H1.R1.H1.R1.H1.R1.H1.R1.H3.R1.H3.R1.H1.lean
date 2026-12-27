import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s16549 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 130852219371546) (lf 141841429446666) (lf 141841429446666)) (lf 1531963) (lf 66528037642281) (lf 3449251)) (node (node (lf 30238650343447) (lf 115462009143366) (lf 30238650343447) (lf 30238650343447)) (lf 14430101703) (lf 16846315699) (lf 1134999473395925027)) (node (lf 125356406571173) (lf 16174948553) (lf 139105000128700) (lf 1144046255204073539)) (node (lf 16174686353) (lf 121510733439179) (lf 3162419) (lf 9076545759876487626766))) (node (node (node (lf 1006739467) (lf 1343524) (lf 1006739467) (lf 1006739467)) (lf 8389107741) (lf 1925227) (lf 783705504496336912)) (node (node (lf 14496768150) (lf 137453047332946) (lf 14496768150) (lf 14496768150)) (lf 99740291233317385788735498) (lf 9150688575524852891828) (lf 963865983540813870)) (node (lf 57727649128487) (lf 120960776315090) (lf 1148555360443547838) (lf 6198817661073102192664)) (node (lf 3557187621) (lf 8389369947) (lf 3293511) (lf 111060204470286))) (node (node (node (lf 1171471) (lf 97867675353126) (lf 1171471) (lf 1171471)) (lf 8523341879) (lf 1957999) (lf 819738698689306648)) (node (node (lf 1286173) (lf 127556637229126) (lf 1286173) (lf 1286173)) (lf 44535523106831) (lf 2039929) (lf 1144014369366392867)) (node (lf 103915460010125) (lf 122609976631495) (lf 3293449) (lf 7600959365160463040542)) (node (lf 65424633258007) (lf 8523604055) (lf 3424599) (lf 7453223278585886048278))) (node (node (node (lf 13892837519) (lf 1458226) (lf 13892837519) (lf 13892837519)) (lf 1564849) (lf 1080995317913600174) (lf 837756396606275614)) (node (lf 999903581552459918) (lf 131405532717199) (lf 68727732002875) (lf 1080977167783411747)) (node (lf 1071953480082833550) (lf 14564384969) (lf 3490079) (lf 134149814779916)) (node (lf 9076626847213796245654) (lf 1810649) (lf 3342691) (lf 115458787917846)))) (node (node (node (node (lf 1368215) (lf 108861986488346) (lf 1368215) (lf 1368215)) (lf 103916399648923) (lf 1621361843598065704) (lf 3244411)) (node (node (lf 1252030385236410391) (lf 135253218738246) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 12101532535098593321030) (lf 66528305913909) (lf 927836086473351212)) (node (lf 1324087979945549858) (lf 1522263958689046594) (lf 2089087) (lf 1144052852273938499)) (node (lf 1378131176279400482) (lf 121510733373595) (lf 3326259) (lf 111060204470286))) (node (node (node (lf 5033287691) (lf 127554355527716) (lf 5033287691) (lf 5033287691)) (lf 16980091067) (lf 8255299691) (lf 1080943082922598416)) (node (node (lf 17044376608779) (lf 134156391448686) (lf 17044376608779) (lf 17044376608779)) (lf 129207314800843) (lf 66528440148023) (lf 1116988373152940067)) (node (lf 97318121824421) (lf 1761367) (lf 3195139) (lf 6715371531134182948888)) (node (lf 101716973740197) (lf 14832853197) (lf 3195211) (lf 134149948997646))) (node (node (node (lf 25840603766799) (lf 130853024677926) (lf 25840603766799) (lf 25840603766799)) (lf 12819325103) (lf 69826438094895) (lf 954846689523687448)) (node (node (lf 121506572230797) (lf 115462277578826) (lf 121506572230797) (lf 121506572230797)) (lf 52232104501263) (lf 136905775554777) (lf 981886979388497978)) (node (lf 103365704188044) (lf 118211661586583) (lf 3244303) (lf 7600959370658021179432)) (node (lf 135802102669491) (lf 17114587355) (lf 3391835) (lf 1228822))) (node (node (node (lf 114908697059469) (lf 130853829984306) (lf 114908697059469) (lf 114908697059469)) (lf 104466222612656) (lf 132507192074417) (lf 954849988058570782)) (node (lf 417827) (lf 8781650092566125297806) (lf 139105067032763) (lf 963886874261880867)) (node (lf 1450033) (lf 16711885013) (lf 3309861) (lf 6124994650483552600078)) (node (lf 3825655849) (lf 876579) (lf 3342697) (lf 8781559988681230073878)))) (node (node (node (node (lf 2751668241) (lf 134150754304026) (lf 2751668241) (lf 2751668241)) (lf 138001260109979) (lf 136904835899561) (lf 3441023)) (node (node (lf 12282224791) (lf 130855440597066) (lf 12282224791) (lf 12282224791)) (lf 127557309112518) (lf 1675407238955171892) (lf 1135001672419213347)) (node (lf 12282306727) (lf 119861130461395) (lf 14093884496544365527102) (lf 7822104113566684741648)) (node (lf 102266796671155) (lf 122610245001371) (lf 3375425) (lf 134149948997646))) (node (node (node (lf 95118293082253) (lf 137449960325156) (lf 95118293082253) (lf 95118293082253)) (lf 12684992669) (lf 16040943819) (lf 1143993478645571600)) (node (node (lf 10404368998033204142090) (lf 137455463252086) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 128657491853515) (lf 1684415537855774774) (lf 1144009971319988270)) (node (lf 128105521160359) (lf 65426780905495) (lf 3260675) (lf 7600842268271616311320)) (node (lf 134702322573477) (lf 16980353237) (lf 3457359) (lf 9224281842053018107918))) (node (node (node (lf 43432789794827) (lf 7453286337776762372134) (lf 43432789794827) (lf 43432789794827)) (lf 12819292319) (lf 132507192090799) (lf 1116976278524944408)) (node (node (lf 1302559) (lf 127557442535506) (lf 1302559) (lf 1302559)) (lf 114912858300615) (lf 1121531563521933528) (lf 1144016568389754938)) (node (lf 11142328850567662002214) (lf 9076770979996205891734) (lf 3326229) (lf 84671790792716)) (node (lf 135802505322675) (lf 14967038111) (lf 3440993) (lf 127553416003606))) (node (node (node (lf 114361021636748) (lf 1654858) (lf 114361021636748) (lf 114361021636748)) (lf 1630279) (lf 16577896691) (lf 1116979577060089886)) (node (lf 1315079681447600162) (lf 5436465225) (lf 9372081034555501134010) (lf 1117010363385823267)) (node (lf 11879702697) (lf 16711884953) (lf 3227943) (lf 9076473702282449567758)) (node (lf 12416639145) (lf 1990891) (lf 3178869) (lf 90170288537626)))) (node (node (node (node (lf 145138219417616) (lf 91270471270436) (lf 145138219417616) (lf 145138219417616)) (lf 1548349) (lf 1117024664621449384) (lf 711647910458277904)) (node (node (lf 1253401) (lf 127557442535506) (lf 1253401) (lf 1253401)) (lf 58829979639883) (lf 139104664330421) (lf 918829986596020270)) (node (lf 26940786663461) (lf 1744981) (lf 140204578889919) (lf 7600815242275805528080)) (node (lf 133053390700723) (lf 138003407790235) (lf 3162439) (lf 7453286324582622838798))) (node (node (node (lf 94568470151309) (lf 115459727441956) (lf 94568470151309) (lf 94568470151309)) (lf 4228341815) (lf 8389533773) (lf 756688302966595608)) (node (node (lf 119857371906203) (lf 8781560004074392862770) (lf 119857371906203) (lf 119857371906203)) (lf 121509793849485) (lf 1144050661371822262) (lf 963870381587218467)) (node (lf 1044936280432255140) (lf 119311441748167) (lf 3326211) (lf 7895963155152276619294)) (node (lf 1098981675520925860) (lf 16980353181) (lf 3227987) (lf 84672461881366))) (node (node (node (lf 9961593097067841052682) (lf 130853024677926) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 9371806279240076607646) (lf 140203773485231) (lf 1116978477548199964)) (node (node (lf 105014032031887) (lf 134156391448686) (lf 105014032031887) (lf 105014032031887)) (lf 122609439695047) (lf 1121530463204868280) (lf 1144024264971190339)) (node (lf 131404458746023) (lf 5973401673) (lf 3326231) (lf 97865930522636)) (node (lf 135802505322663) (lf 1585318752055656528) (lf 3195235) (lf 137449020801046))) (node (node (node (lf 151738242007064) (lf 1998964) (lf 151738242007064) (lf 151738242007064)) (lf 1468220762355195970) (lf 16846348531) (lf 774711497837576227)) (node (lf 98967590600869) (lf 14027448465) (lf 9372076526007534436538) (lf 1144034160575987779)) (node (lf 11879686289) (lf 67626072694811) (lf 3375401) (lf 7453223274187839537166)) (node (lf 16711622837) (lf 16443547813) (lf 3252619) (lf 108861986488346))))) (node (node (node (node (node (lf 1237135) (lf 134150754304026) (lf 1237135) (lf 1237135)) (lf 67624193450035) (lf 66527500509225) (lf 3539321)) (node (node (lf 47830836387863) (lf 127556637229126) (lf 47830836387863) (lf 47830836387863)) (lf 117661570236615) (lf 16309182643) (lf 1144006672785104936)) (node (lf 1368103) (lf 14027399313) (lf 1139548161054572732) (lf 1135043453861691427)) (node (lf 8855234388183685070992) (lf 138003542139091) (lf 3195187) (lf 97866064740366))) (node (node (node (lf 1812045835) (lf 108862657576996) (lf 1812045835) (lf 1812045835)) (lf 12685107381) (lf 909419) (lf 900799095143424016)) (node (node (lf 118759605084310) (lf 130857453863016) (lf 118759605084310) (lf 118759605084310)) (lf 120410416455883) (lf 2023543) (lf 981880382318731310)) (node (lf 7046766631) (lf 134154915848402) (lf 1148555359906676926) (lf 6420178589958019465240)) (node (lf 64324987412517) (lf 6241820749) (lf 3342663) (lf 115458251046926))) (node (node (node (lf 17043571204107) (lf 1359910) (lf 17043571204107) (lf 17043571204107)) (lf 4228243487) (lf 69826572574799) (lf 819738699561877528)) (node (node (lf 1946378253) (lf 130855172161606) (lf 1946378253) (lf 1946378253)) (lf 61028197556295) (lf 66528440393833) (lf 1144014369366499382)) (node (lf 103365905588388) (lf 135804653068499) (lf 3326217) (lf 7896107270340352737310)) (node (lf 65424633159703) (lf 6376054815) (lf 3473751) (lf 91269531746326))) (node (node (node (lf 927837191354318991) (lf 108863597101106) (lf 927837191354318991) (lf 927837191354318991)) (lf 1548473) (lf 1144046262788145326) (lf 900806791725080606)) (node (lf 999903581552427150) (lf 131406606491847) (lf 68727731871803) (lf 1117005965339246659)) (node (lf 1071961176731410574) (lf 16711885015) (lf 3178789) (lf 135249326424076)) (node (lf 9076653869361651826838) (lf 1810641) (lf 3178857) (lf 130851950936086)))) (node (node (node (node (lf 1630359) (lf 111061009776666) (lf 1630359) (lf 1630359)) (lf 138001394393267) (lf 136905372803301) (lf 3416479)) (node (node (lf 1252047977422454807) (lf 137452242026566) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 128107132035271) (lf 68727329169461) (lf 954857684640038947)) (node (lf 1324087980348203042) (lf 1522266157712302146) (lf 69827243729007) (lf 5829855753602429288464)) (node (lf 1378133375302656034) (lf 122610245066955) (lf 3359031) (lf 115458251046926))) (node (node (node (lf 5033385995) (lf 130852890460196) (lf 5033385995) (lf 5033385995)) (lf 12685058221) (lf 7449960523) (lf 1116971880478433296)) (node (node (lf 50029725442059) (lf 135255903092846) (lf 50029725442059) (lf 50029725442059)) (lf 1053962173398221003) (lf 69826975031351) (lf 1116988373153112110)) (node (lf 101716168335525) (lf 65426781003847) (lf 3219847) (lf 7600815246673852039192)) (node (lf 134702591025331) (lf 16980353243) (lf 3244363) (lf 135249460641806))) (node (node (node (lf 43432789811215) (lf 135251071254566) (lf 43432789811215) (lf 43432789811215)) (lf 12819325087) (lf 13503521126143666798638) (lf 963853888912646168)) (node (node (lf 120958896808090) (lf 130855440597066) (lf 120958896808090) (lf 120958896808090)) (lf 61028197523471) (lf 136905775456473) (lf 1116994970222805027)) (node (lf 1433647) (lf 135804116164759) (lf 3178773) (lf 7600959373956556062766)) (node (lf 135802102669479) (lf 14967070879) (lf 3490139) (lf 108861718052886))) (node (node (node (lf 114910844559501) (lf 135251876560946) (lf 114910844559501) (lf 114910844559501)) (lf 581699) (lf 132507191877809) (lf 963857187447529502)) (node (lf 1351717) (lf 8781650092566125265038) (lf 140204578791611) (lf 1080980466318344227)) (node (lf 3288719405) (lf 14564368537) (lf 3326245) (lf 82472901722126)) (node (lf 3825639465) (lf 194620672196642) (lf 3244399) (lf 9224281846451064619030)))) (node (node (node (node (lf 4899151889) (lf 135250265948186) (lf 4899151889) (lf 4899151889)) (lf 1126004373065261210) (lf 136905372803273) (lf 3506559)) (node (node (lf 14429708439) (lf 134153975529546) (lf 14429708439) (lf 14429708439)) (lf 127557845983430) (lf 136905641205973) (lf 1144008871808360492)) (node (lf 12282355879) (lf 133055269994707) (lf 14093884494345342271550) (lf 6198817656675055681552)) (node (lf 1089973376620331187) (lf 138003407855819) (lf 3473729) (lf 135249460641806))) (node (node (node (lf 112710479126669) (lf 7453286336677250744356) (lf 112710479126669) (lf 112710479126669)) (lf 16980091053) (lf 16846250187) (lf 702645107102547992)) (node (node (lf 10404369013426366930954) (lf 108863597101106) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 128657491869899) (lf 136905775308983) (lf 1116991671687872547)) (node (lf 128104984289445) (lf 103366625961301253300994070) (lf 3285391) (lf 9371729699350954491928)) (node (lf 134702591025317) (lf 14832803997) (lf 3490127) (lf 9076743918260092289038))) (node (node (node (lf 43433863536651) (lf 8560090982201348735014) (lf 43433863536651) (lf 43433863536651)) (lf 17114325175) (lf 140203907735759) (lf 1134990677302861848)) (node (node (lf 17044242358287) (lf 135254024044626) (lf 17044242358287) (lf 17044242358287)) (lf 131405666967755) (lf 1121531563521933496) (lf 927851479636181059)) (node (lf 11142328850567662002190) (lf 9076798002144061472918) (lf 3211543) (lf 90169349013516)) (node (lf 100617327796375) (lf 17114587343) (lf 3473761) (lf 130851950936086))) (node (node (node (lf 5704687641) (lf 1720402) (lf 5704687641) (lf 5704687641)) (lf 47834058006599) (lf 16846332147) (lf 1134993975838007326)) (node (lf 99517413531813) (lf 5436448841) (lf 9372081034555501002938) (lf 1117010363385823299)) (node (lf 11879702673) (lf 1794139) (lf 3260711) (lf 84671925010446)) (node (lf 16711622839) (lf 16242262244) (lf 3309941) (lf 91269800181786)))) (node (node (node (node (lf 145140366901264) (lf 6567788577942053109796) (lf 145140366901264) (lf 145140366901264)) (lf 4094124085) (lf 1080992018976014504) (lf 756683904920084496)) (node (node (lf 204823) (lf 130855977467986) (lf 204823) (lf 204823)) (lf 58829174300683) (lf 134705544077493) (lf 927837185984806947)) (node (lf 2751782949) (lf 7852433491) (lf 140204310388927) (lf 7379481334988652527632)) (node (lf 1482805) (lf 9224371956933029675162) (lf 3211591) (lf 8560090969007209201678))) (node (node (node (lf 112160656195725) (lf 134151425392676) (lf 112160656195725) (lf 112160656195725)) (lf 4228341807) (lf 8389533741) (lf 774702701744513048)) (node (node (lf 981886983952629915) (lf 9224281861844227407922) (lf 981886983952629915) (lf 981886983952629915)) (lf 120960239378634) (lf 1117028513516011702) (lf 1116992771199516707)) (node (lf 1417261) (lf 135804250415315) (lf 3350935) (lf 6862972508620426952734)) (node (lf 1499191) (lf 6376087631) (lf 3277139) (lf 84672461881366))) (node (node (node (lf 9961593105863934074890) (lf 134151559610406) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 1441185969646010416) (lf 140203773255855) (lf 1144000075715338268)) (node (node (lf 855771350710796430) (lf 137455329034356) (lf 855771350710796430) (lf 855771350710796430)) (lf 131405532717255) (lf 2056315) (lf 1080976068271767587)) (node (lf 131403384938639) (lf 5973385289) (lf 3244315) (lf 1146892)) (node (lf 135801968320663) (lf 1827037) (lf 3228003) (lf 97866601611286))) (node (node (node (lf 151738242203672) (lf 2015350) (lf 151738242203672) (lf 151738242203672)) (lf 1468220762757849154) (lf 16577880275) (lf 954855485616750627)) (node (lf 1026919682631073957) (lf 14027432137) (lf 2072701) (lf 1117024657037197347)) (node (lf 16174686381) (lf 67626072629275) (lf 3359023) (lf 8560027918612425900046)) (node (lf 12416524441) (lf 134155989721252) (lf 3277175) (lf 111061009776666))))) (node (node (node (node (node (lf 1368207) (lf 135250265948186) (lf 1368207) (lf 1368207)) (lf 67623924949019) (lf 1621361844068098088) (lf 3187075)) (node (node (lf 47832447000599) (lf 130855172161606) (lf 47832447000599) (lf 47832447000599)) (lf 1646665) (lf 2007157) (lf 783720897659125804)) (node (lf 30239724216359) (lf 16174948497) (lf 139104999932092) (lf 1144050653250650147)) (node (lf 1466419) (lf 121510733439131) (lf 3277107) (lf 1163278))) (node (node (node (lf 5033271307) (lf 111061680865316) (lf 5033271307) (lf 5033271307)) (lf 12685107373) (lf 1007723) (lf 927820693310300176)) (node (node (lf 118759605084310) (lf 134155988795496) (lf 118759605084310) (lf 118759605084310)) (lf 129206509478091) (lf 69827109511255) (lf 1080959575597105187)) (node (lf 7046766629) (lf 134155184283858) (lf 1148553160883421374) (lf 7600770210677578252312)) (node (lf 7852171315) (lf 8389369933) (lf 3424585) (lf 127552879132686))) (node (node (node (lf 25839664226315) (lf 111061815083046) (lf 25839664226315) (lf 25839664226315)) (lf 8523341871) (lf 69826572574767) (lf 900803493189935128)) (node (node (lf 10478164998020038606860) (lf 134153707094086) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 43435743043599) (lf 13872496543862660726840) (lf 927843783054745658)) (node (lf 96768634421388) (lf 122609976631447) (lf 3358987) (lf 7379481348182792060968)) (node (lf 93696104730989123407855654) (lf 14967070935) (lf 3539287) (lf 91269531746326))) (node (node (node (lf 1140973581) (lf 111062620389426) (lf 1140973581) (lf 1140973581)) (lf 1548465) (lf 1144045712696787118) (lf 927828389891694622)) (node (lf 303139) (lf 8191291231262545068174) (lf 13946306041455445884986) (lf 1144027563506122787)) (node (lf 8781505959783715618958) (lf 14564384921) (lf 3195173) (lf 9224281840953506480140)) (node (lf 9076653868811560468630) (lf 1777873) (lf 3211625) (lf 134150485868566)))) (node (node (node (node (lf 1630375) (lf 115459056353306) (lf 1630375) (lf 1630375)) (lf 105015911276699) (lf 132506789388489) (lf 3359103)) (node (node (lf 1252047979033067543) (lf 115462277578826) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 128107668906183) (lf 1675407239156768820) (lf 1080958476085461027)) (node (lf 100617059377319) (lf 1522266157846519874) (lf 69827243728991) (lf 6420151563962208682000)) (node (lf 1378133375436873762) (lf 122610245066907) (lf 3359035) (lf 127552879132686))) (node (node (node (lf 9814001127880497659915) (lf 134151425392676) (lf 9814001127880497659915) (lf 9814001127880497659915)) (lf 12685058205) (lf 8255266891) (lf 1134986279256350736)) (node (node (lf 50031738724379) (lf 137454926381166) (lf 50031738724379) (lf 50031738724379)) (lf 119860593524939) (lf 1684415537923153974) (lf 1135002771931029550)) (node (lf 128104447402149) (lf 47834326425623) (lf 3227907) (lf 7895963151853741735960)) (node (lf 103915996995749) (lf 14832853149) (lf 3342667) (lf 137448483930126))) (node (node (node (lf 43433863553039) (lf 137450094542886) (lf 43433863553039) (lf 43433863553039)) (lf 17114325179) (lf 13503584176538449985582) (lf 981868287690563608)) (node (node (lf 990895282651873420) (lf 135253487173706) (lf 990895282651873420) (lf 990895282651873420)) (lf 100949364644900102929465414) (lf 136905775456441) (lf 1116994970222878778)) (node (lf 61026049777679) (lf 8191327264458147414166) (lf 3277077) (lf 78074720927756)) (node (lf 105015642841255) (lf 14967038159) (lf 3318163) (lf 111060741341206))) (node (node (node (lf 936845489248256140) (lf 137450899849266) (lf 936845489248256140) (lf 936845489248256140)) (lf 614467) (lf 132507124760752) (lf 963857187447791646)) (node (lf 1315075283132653602) (lf 8781650092016033906830) (lf 140204578660539) (lf 1117009263874179107)) (node (lf 3288703017) (lf 16711885001) (lf 3162407) (lf 82472901722126)) (node (lf 8120639513) (lf 1925349) (lf 3285391) (lf 9076743922658138800150)))) (node (node (node (node (lf 4899282961) (lf 137449289236506) (lf 4899282961) (lf 4899282961)) (lf 1126003273486450842) (lf 136904835670185) (lf 684626310546522128)) (node (node (lf 118209782210711) (lf 135253487173706) (lf 118209782210711) (lf 118209782210711)) (lf 1044953874766045382) (lf 136905641205941) (lf 837765192699297838)) (node (lf 100067236446375) (lf 133055538430163) (lf 140204578889967) (lf 7379409277394614468624)) (node (lf 133053122248883) (lf 120410684874907) (lf 3522881) (lf 137448483930126))) (node (node (node (lf 112711552868493) (lf 8560090981101837107236) (lf 112711552868493) (lf 112711552868493)) (lf 16980091037) (lf 7584178221) (lf 711652306357305368)) (node (node (lf 10404369013426501148682) (lf 130853829984306) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 5167996941) (lf 140204310192311) (lf 837769590745808950)) (node (lf 128105521160357) (lf 103367511432038939215151126) (lf 3293443) (lf 7822320290746845429784)) (node (lf 134702859460773) (lf 16980353229) (lf 3162451) (lf 9224416950041839468558))) (node (node (node (lf 43433863667727) (lf 108862791794726) (lf 43433863667727) (lf 43433863667727)) (lf 17114325167) (lf 140203907735727) (lf 1143997876691820568)) (node (node (lf 10551960982613777399822) (lf 137453047332946) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 114912858300559) (lf 1121531563521802424) (lf 954873077803057187)) (node (lf 97318524477583) (lf 9076798001593970114710) (lf 3277079) (lf 7453223273088327909388)) (node (lf 135801968418983) (lf 14966972575) (lf 3514795) (lf 134150485868566))) (node (node (node (lf 5704687645) (lf 1900648) (lf 5704687645) (lf 5704687645)) (lf 12027664488512367419458) (lf 16443662547) (lf 1144001175226703902)) (node (lf 125906229469349) (lf 14027448525) (lf 9372081034554964132026) (lf 1144031961552699427)) (node (lf 16174686383) (lf 67626072694859) (lf 3309863) (lf 90169483231246)) (node (lf 12416622761) (lf 16443580645) (lf 3342709) (lf 91269800181786)))) (node (node (node (node (lf 145140367032336) (lf 7453232293481722200100) (lf 145140367032336) (lf 145140367032336)) (lf 4094124077) (lf 1117020815994978472) (lf 774698303698001936)) (node (node (lf 3825410071) (lf 134154512400466) (lf 3825410071) (lf 3825410071)) (lf 58829979607051) (lf 9298276040563618513108) (lf 927837185984978990)) (node (lf 57727112241189) (lf 134704738771155) (lf 1148555360443678942) (lf 7600959357463881646096)) (node (lf 64325255864371) (lf 9224371956933029609626) (lf 3227975) (lf 8781451897892126474254))) (node (node (node (lf 112161729937549) (lf 8781559996377811468324) (lf 112161729937549) (lf 112161729937549)) (lf 8523341883) (lf 7583932461) (lf 783709902542848024)) (node (node (lf 119859250954395) (lf 111063962566726) (lf 119859250954395) (lf 119859250954395)) (lf 120960239378572) (lf 1144050661371592886) (lf 1116992771199623222)) (node (lf 3020201997) (lf 135804250415303) (lf 3178761) (lf 7379481342685233922078)) (node (lf 30239992635415) (lf 8523604059) (lf 3293523) (lf 9076491721079005593622))) (node (node (node (lf 9961593105864873598986) (lf 135251071254566) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1564861) (lf 1144046262788374734) (lf 783713199668355102)) (node (node (lf 999886538786652302) (lf 9224444004624952574026) (lf 999886538786652302) (lf 999886538786652302)) (lf 113813078204559) (lf 69827377979483) (lf 1135019264605519907)) (node (lf 855780697969049742) (lf 5973286937) (lf 3277083) (lf 108861046964236)) (node (lf 7010591510958326464662) (lf 1827033) (lf 3260771) (lf 108861718052886))) (node (node (node (lf 151738242203676) (lf 2048122) (lf 151738242203676) (lf 151738242203676)) (lf 118211393167559) (lf 16577880243) (lf 1080956277062172707)) (node (lf 125355869667493) (lf 16174948557) (lf 8389615733) (lf 1135039055815114787)) (node (lf 11879653521) (lf 104576584825608357357961290) (lf 3457327) (lf 91268994875406)) (node (lf 16711622825) (lf 1908841) (lf 3309943) (lf 115459056353306))))) (node (node (node (node (node (lf 1630351) (lf 137449289236506) (lf 1630351) (lf 1630351)) (lf 11585104751533025091610) (lf 1621357445551554600) (lf 3219847)) (node (node (lf 47832447049751) (lf 134153707094086) (lf 47832447049751) (lf 47832447049751)) (lf 7047028807) (lf 68727597867093) (lf 918828887084204067)) (node (lf 1324083581899038754) (lf 1728595) (lf 139104597278908) (lf 1144050653250650179)) (node (lf 32439284441139) (lf 138003542139083) (lf 3309875) (lf 108861181181966))) (node (node (node (lf 1812062219) (lf 115459727441956) (lf 1812062219) (lf 1812062219)) (lf 12685107357) (lf 876619) (lf 927820693310562320)) (node (node (lf 1269787) (lf 135255500439656) (lf 1269787) (lf 1269787)) (lf 129207314784459) (lf 69827109511223) (lf 1080959575597277230)) (node (lf 89464347826477860678582308) (lf 134155184308437) (lf 3162371) (lf 6420223625954293252120)) (node (lf 7852171301) (lf 14832853205) (lf 3457353) (lf 130851414065166))) (node (node (node (lf 43431850270731) (lf 115459861659686) (lf 43431850270731) (lf 43431850270731)) (lf 12819325111) (lf 62129856700463) (lf 927825091357073432)) (node (node (lf 103914386186381) (lf 137452242026566) (lf 103914386186381) (lf 103914386186381)) (lf 61028197556239) (lf 136905775554793) (lf 963872580610580538)) (node (lf 103365905588364) (lf 135804116164807) (lf 3211535) (lf 7896026211044618059816)) (node (lf 101717107957927) (lf 14967070927) (lf 3359067) (lf 7453232285785140805654))) (node (node (node (lf 97316511015053) (lf 127555295051826) (lf 97316511015053) (lf 97316511015053)) (lf 1515697) (lf 7584211049) (lf 927828389891956766)) (node (lf 319523) (lf 8781587041621250719886) (lf 13946306040904549089338) (lf 1144027563506122819)) (node (lf 1071961176664227982) (lf 14564368585) (lf 3260709) (lf 6051207674188580175886)) (node (lf 1515577) (lf 122060556402896) (lf 3309929) (lf 135249997512726)))) (node (node (node (node (lf 108862792450190) (lf 130852219371546) (lf 108862792450190) (lf 108862792450190)) (lf 138001528610995) (lf 132506789388457) (lf 3383707)) (node (node (lf 1252047979033116695) (lf 127556905664586) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 118761216090310) (lf 1675405039931916340) (lf 1116987273641295907)) (node (lf 11745435815) (lf 120410953392339) (lf 14093884496544902398014) (lf 7600743184681767469072)) (node (lf 102816619602099) (lf 138003676356811) (lf 3350935) (lf 130851414065166))) (node (node (node (lf 1155085) (lf 135250937036836) (lf 1155085) (lf 1155085)) (lf 16980091061) (lf 16846282987) (lf 1143993478645309456)) (node (node (lf 32437673615371) (lf 135256305746036) (lf 32437673615371) (lf 32437673615371)) (lf 128656686547147) (lf 1684412239320891446) (lf 1144009971319816227)) (node (lf 128104984289447) (lf 65426781003799) (lf 3252619) (lf 7379481339386699038744)) (node (lf 134702859460787) (lf 14832804045) (lf 3440975) (lf 8781559984283183562766))) (node (node (node (lf 25840603750411) (lf 97867675353126) (lf 25840603750411) (lf 25840603750411)) (lf 12819292335) (lf 132507192090831) (lf 1080947480969109528)) (node (node (lf 120958896808076) (lf 137452510462026) (lf 120958896808076) (lf 120958896808076)) (lf 100949364644899552838074382) (lf 136905641238713) (lf 1135009369000796218)) (node (lf 11142112670088899641358) (lf 9076798002144061571222) (lf 3293461) (lf 82472767504396)) (node (lf 105015642841239) (lf 17114587351) (lf 3408225) (lf 115458787917846))) (node (node (node (lf 114361021636750) (lf 1622086) (lf 114361021636750) (lf 114361021636750)) (lf 680003) (lf 132506722107568) (lf 1080950779504255006)) (node (lf 1315079681179164706) (lf 1712209) (lf 9372081034555501134042) (lf 1135023662652096547)) (node (lf 11879702701) (lf 14564270233) (lf 3211559) (lf 8559964868217642598414)) (node (lf 12416639157) (lf 1990885) (lf 3482023) (lf 9224443976037650251798)))) (node (node (node (node (lf 4899282969) (lf 9076743924857162055706) (lf 4899282969) (lf 4899282969)) (lf 1126004372998078618) (lf 1117024664621449416) (lf 711647908310794256)) (node (node (lf 963870386419859607) (lf 137452510462026) (lf 963870386419859607) (lf 963870386419859607)) (lf 1663051) (lf 136905641074869) (lf 900815587818102830)) (node (lf 1384489) (lf 133055538446547) (lf 140204578889951) (lf 6420223621556246741008)) (node (lf 133053390684339) (lf 138003407855771) (lf 3547567) (lf 97866064740366))) (node (node (node (lf 112711552966797) (lf 108862657576996) (lf 112711552966797) (lf 112711552966797)) (lf 1564735) (lf 8389484589) (lf 711652308504789016)) (node (node (lf 102265185861787) (lf 135251876560946) (lf 102265185861787) (lf 102265185861787)) (lf 114912724082829) (lf 1144050661371822294) (lf 954863182198259747)) (node (lf 1044936280432255142) (lf 103367511432038389123694614) (lf 3318163) (lf 6715371534432717832222)) (node (lf 1098981675520925874) (lf 14832738461) (lf 3195219) (lf 9224443971639603740686))) (node (node (node (lf 9961448981879765196810) (lf 115459861659686) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 17114325151) (lf 140203773485263) (lf 927827290380328988)) (node (node (lf 87421577519247) (lf 135255500439656) (lf 87421577519247) (lf 87421577519247)) (lf 131405666967751) (lf 1121531562716496056) (lf 1117002666804314147)) (node (lf 131403519221927) (lf 1777753) (lf 3293463) (lf 7453232280287582666764)) (node (lf 135801968418967) (lf 17114587295) (lf 3162467) (lf 135249997512726))) (node (node (node (lf 151736094523416) (lf 1949806) (lf 151736094523416) (lf 151736094523416)) (lf 1468216364308684866) (lf 16443662515) (lf 1144001175226966046)) (node (lf 125906229502117) (lf 16174948559) (lf 9298289549712696230074) (lf 1144031961552699459)) (node (lf 11879686313) (lf 50033349713947) (lf 3326247) (lf 6567779558648170446862)) (node (lf 12416622745) (lf 15638241445) (lf 3211639) (lf 1261594)))) (node (node (node (node (lf 145140367032344) (lf 97867541135396) (lf 145140367032344) (lf 145140367032344)) (lf 4094009373) (lf 1117024664621220008) (lf 783705503086960656)) (node (node (lf 12349284502) (lf 135254024044626) (lf 12349284502) (lf 12349284502)) (lf 99740291233316286277107722) (lf 9298276040563618513076) (lf 954858784151855150)) (node (lf 3288670247) (lf 134705007206611) (lf 1148555360443678910) (lf 7822320286348798918672)) (node (lf 64325524299827) (lf 6241869909) (lf 3260743) (lf 108861181181966))) (node (node (node (lf 112161730035853) (lf 9003083054849314373668) (lf 112161730035853) (lf 112161730035853)) (lf 4228309023) (lf 8389238829) (lf 810731499300347928)) (node (node (lf 119859250970779) (lf 115462009143366) (lf 119859250970779) (lf 119859250970779)) (lf 1695823) (lf 1144050111280234678) (lf 1135007169977540662)) (node (lf 97318390243469) (lf 135804250415255) (lf 3211529) (lf 9371729702649489375262)) (node (lf 65424633258023) (lf 6376054863) (lf 3342675) (lf 90170020102166))) (node (node (node (lf 13892722831) (lf 9224281855247157641254) (lf 13892722831) (lf 13892722831)) (lf 1564857) (lf 1144046262788374702) (lf 783713201077731358)) (node (node (lf 999903581552459926) (lf 9224480053213180903534) (lf 999903581552459926) (lf 999903581552459926)) (lf 122609439694991) (lf 69827377979451) (lf 963883575726948419)) (node (lf 1071961176731410598) (lf 14564384981) (lf 3375389) (lf 111060070252556)) (node (lf 9076653869361651925142) (lf 1827025) (lf 3309923) (lf 111060741341206))) (node (node (node (lf 1237015) (lf 111063962566726) (lf 1237015) (lf 1237015)) (lf 13893181639) (lf 16846315731) (lf 1116985074618007587)) (node (lf 125356406538405) (lf 14027432081) (lf 139105000128732) (lf 1144046255204073507)) (node (lf 16174686377) (lf 104576584825608357357895706) (lf 3506479) (lf 7453232281387094294542)) (node (lf 16711622809) (lf 66528037642313) (lf 3342711) (lf 127553684439066))))))
set_option maxRecDepth 524288 in
private def p16549 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16f42f949d3822e03fa4e8c2dd0565273e2418316939b17642e78966929b039c4a649cb8246041a02dc54700b5272601582a085cf0b9c48e49c7920a271647d88e09387119c08b899e9383039c2b7810a937f0e5415849bd801a0d4a4ddc11d020d26e60d380ee8bd314ec2f449b78376066c0ca49b5822e2612480c90104f526ce2d0850e82cb001c00681649363053408349af804e14d24d6c0e70bb526ae0de857e8acb159447281088a87150c2d149a9874e0e720a3c231028d269e0ba846c934b00340b049a386ce0d7c14149a188fe0e5c18a499f898610124cec32b04f5266e0f781de933306fc0844997838604224cac39712e1264e0e0818c932308ac0b7826892f713e427883ab12f5263e239849909ed26360df88e093170bf42374731890206b4398498986d602924c3c17b08d926160cd80fe930706fc4b5c109022e25aa2b9c5cb0ae525ae4b580fe8c1b0cac13c45118c1a14420d9c1b1032904d609a81b3126d252e17f894a93030ca413d497f89ee13c4129894892fb13e427782290a0d25ee117850683cb07cc26a41e183ca097c0f04979838625de091810892eb0dcc194897092e713dc283825d0a4925c623f831692df0b144b6c5a104f525ae0cd88e092d30bf423642f785ee11b24b3c467080d259618d830892c711cc49e44f583822562279c4f507e213ca4b0c2c304f5257e003876d80161db22d8c1c311c5035e1b980d68b5316a415043d98b620f624aec36309a9256e1b9830c92b3068c47049578236152249ac28704f1247e261848e8bab17541f549018b360c2247fc53511cf161c47047318416065a391c1a511c1183e17f806e8c17164c2c0460784a2038a302c2c511e501de04d80768c03049407645f1863606942f7c309121a23822f6c42f0ba517962be825a8bc709bc00045df890208440cb45d58b7a0c222e9c473123d154e470855301191746162827a8b9b03a447f45b38e461cc20fdc1fb014903b607280ec84eb09ac13a427984d609e2077c0e501dd0a7e136829e854309b4150458f8baa16ca000c58f000116262c785888ab3163c2ac45518b1e15422a1c58f0a85155e2e685568a9f17342a745418b9a15022d8c5ef0b6115f62f7857c8b8318042e045a58c0216922e4c60b0b9100b6307802c8b8f183c2e3455d8bda15722a6c5ed0a99173e30385e48a7f181c29f45938c0a17c22a2c6050bc50fae2ef83ea87b3174c1ec45398ba20f621dec5cf07b1096e2c9825a805b151401640018a7200021bec3bd09ba0e841be430984de0c22186c26f061917ae0748900831703a40c5410981ce0422083c0e7020d09ee135827a8b2f08943a0459581ca24d227dc4fb09ed16462c8825a85db096c2cb859481af035c05f42e787d6239c2f5416785da0f7c173416182c209840b3491d885224722bbc26b0aed15ee307857a92ab23b42b2457781ce15da13bc8f104ed254e1fb81b892a30cc413d452d804e14b24a7c4c3095d24661ca82b28bf712bc2cf85cb8bda17ea078c0e501e10636074818c8a1f09ac13b437d86fa143c2e585d50c2523f6135891911c517e62fc85ea8aff03a447e456182a615842ea857e91e709ac479494d8ade042248ec50b089917862f083ea8a93039c48e452d81a60174000852d0a91252e0bc806c92930f242924293860a0604037429185220f941494947846a14124a2c2fb07520f9a281c4990762140a4a1c47d062d250601b82310e81028e1b280a28aef15dc084493f88e224f61fa83f2927711c41f9458b8c1e162a2fbc6070bed24e61fc849e8313039c0c4493787f203fa2ebc5d707d5169e2f785a6922f11d41f945bb890208440cc4531861a00042dd85ed0a6114f6302853c8aef15dc48b8278926b069c078493387a60f9a498c2270e97091c1344723809a012c391474182de051a398c72500921cc2225c46708951cf63a0804d00961cf23a0c74100921d2a306c60d04b5242e23c84b68aa7242c2a9427f84fe003a306c5910c1e1832497c6070aa5156e2fc855a925b083c0e6892b8902066220ac41509b124a623c83f2922324442a945b98496036a2d5c5ab0b71249e2fc8548924b0f0428949238a2a12fa2c6c60f0b19248621783f28c1317e4304491f87f20fca48ec56f020d17662ec83ea923715cc2aac5ed0aa916862e685a08a7714ec2bb49198aee09ec48bc53b0b45244e13789128a8f181c2a345858b4217342ba45338b0a14cc48ac5310001244e13d830d0b37166c488c6070b6d16ae2fc85aa8a4f149c000490781ce241a2b5c53b0ad50c2e137830a91eb000447a80f08a9718142a540b38046030c059410b81ce042a2dec5cd0b7917761f5830b0bba243e2f685ba8adf0fac2b786070bb124362de85cd0b0d042e0a6810a9217181c2c1490981ce06fc47ec3eb11fa0632295c8e50b0506260c485830a5615bc0844907837e0632482c5dd07d5158e30285629207240447e83ea9203068c0c548ff834a0fac0c588fd8bba23ee2f685848a5b17e4296452f8a5e0a8247cc52d000114be29785aa8b5323b42d448f7821623be477856e8a6f0fac2ef85358a6e14d400048f58ac6181429348f384f623c62cd88ef8a5614a6294800091db181c2cd452f8a5e176e2ed83ea91d70fc4474c349062d239e2fc85da91cb181c2b748e381ce042a470c0e90311) (q (ReplayFast.packedGroup 6 0x4dc07c4abb8aea238a55cc4230a6d2a962658aa4956f0e641594ab5837a25da559c1a101dd2ac60d081bd155f046c2b280ee955b009c29b44fb89f612424d7c26b135d299619581bf021229942ba4aab8a121132554c26b0b29266608b8998954f168c2df8a62954b0cfc4f74aa1865a2a8454e4835884621a2205ca13081627ba40dc8350246206a551c42310ed1a36346850e9543166c1864a69949229a24fdc9fb00f522162118884953f075425d497f865a09ea055c0ab00f90eae1d5897e953b0cb413c4a9b807200f41db80ca953300ac3b94a97856e0f9c16882ae952b05ec0c0803c95270acc15783c507520e6a548c2d9056d183e01c860f007d2a3e0fc84d8814707dc0514a8d82ae0452545c22314892a261af8326950f075408a4a85884e1e22541c32909752a064aa850e94ef0fbc53b490d921a0c22529c5a304f10ade15b8a5294ff10ac3c749f18566287c4f84a7d87b60f7419343e387c60f941934a7b8a2a13ba53cc3cb01b927161898317074e0c9a2b3c0ef138a159a305c60b092129de28a84b892230c24488808c94eb074c0ca4a518a2a2942539c1d5032929c61598a1f14df0f4c1754a6d8402290a535c32b0ba929a62b480ee94cf0e9c1d782b0881b0fb4146840d07ce0f2422e4997823623944cb42d385a60adc1574a658b4216f4531c27b12b70afc4ad82b294c3046c08449718726277c4b882b294bf0da41894a5d898227ba192c92f01190a7e2d6829e86470c941f0832294b7291c2f04a59885a1e5252bc425084e1ec252ac375085a1772528c3ef07da29441584a5385720f9a4eac9d5091d294615c8a18949f0d941414a4d884a1e524e3c0e9138d112e211844a8bab09bc2ea453181d214c2302c0290c09240e072890288a305d422849cd88462732525c0e90b2927ce1fc89f29493039429a4a4784d610da518c42f1251277600489dc92a309ac4a84a13885e284a343c3f70d0d27ae01589ea93fb0fdc4fe49df8866277a491c479124527be23c89ee944309345184037846200da50ec3691441278612b8a1c8dcb095c37246e184d61b8220ac36d082907fe0ff89e08bd30c142f440a583fe0292357c24d0d5d278e1da89e2948b120c0cc4a438906065a4a3c3b9128d29061b98329062d01b617c806c947f08cc1d8850491fb0b2c0a688fc947b098413381dc94770c6c2ee4a39866209e251bc5f90ae128d623e81d7032928ce23b84a0946313b4517c3c90a4528b623f83f28a5714ac0844a2b8b261242514c14b00c5289e23d8347062d254e1708a168b8f142c258455f8b8e157a271c3a109c60dfa4a1c3f5098e105a29cc3f5098e106225ac47d033212d44a143358a72170419a435583aa11f40ca847d03aa10bc28a83550972248c0fc836307e612544a984d8944b11f40cc435584160d54117819294470cac4b243ad875a032a41dc31b1075082610481968163156c0584037806e1bf2510c1f9092e1362038c17900e116560138000886f039c00041a781ca16540d383eb086e124250fc2b105ea0aca50ec3d70a41286e48c839507e20c5a50cc43312f927ce1238101140624da4b8c2f508fe276c23f897113e60c5250bc431056528561da84fe8897176c2fc844a8bbb09bc2ee40ed827a03b2509c51508b92846100818a8be30cb40de85f0940b16142874a0188f60fca45ec3f5098e107237fc477032914ce299818c86ab120410584f0829302dc1d680ce828b0514132814886a30d541ee83508dcb0f5c07146e184da22f21a2c4830dca06642dc824b01c20d1437046e58906094450080e10dc30f2c18b4141827e050413446d784a60f3c25a85248a0708bc28146a5886624a234dc43105c20aba33ec53d00391996196830880ef030403b465d81d221821d5c5010a0e0f6c1d5852509f118a612b83d701c118961d585048c4718a4502867c8c3f0a1c26186d68c37019430a8623002e186a30bc61f0cca197430b461f8d36187c02a86248d37012432e869a8ceb0fe449d44458cea111435284490dc1111622284430d351abe1e484ed0a4119d637286ff088e1aba317c6e50cea012c3174a0f84a61482506c45d08ca05d423745ab878a16aa32ec04d009619724b3c4fd09211bf61db80ce8dbb0ecc06746db820207d407e462d86be0d4a30ec61d0c5a10ec314469189861aea346c5990a8a259a115c0fd045603fa343c12d01f910f621e86db0d0e10ec36e443d8d1a10f421c86908d1b1a3421f86fc94170d8c26c470587a6148a35dc6bb0de212ac3824a098136007a2f3c4c30bce1022150c3750541281e1c989708b570d844a242a1854216ac1864a058022193a501c1f113fd2806128809507a2038a4ffc177044a09a24fec12d083927ee2a885be92270cb448949f989060c4a203c4070a1e179e2d085e693ef0f4406e49f5811e09ec2ac85a293e70d7c4f8c3cd07cd27be28a84b693db12040cb49eb885a0dec150452f84da14ba4f4c4810329279e1b184d693cb10bc4b1441583fa10524f1c2330a0917a60c0807086e3048c20485e9021102961b880a488a3278c1f9845108d9278e206846e93c30dc426c49df87260ac24eec3e307c20f6c002800d06a60d3423d89db13b20eb41d9831493b70ea41d7831493b300fc01d817900dd085e21882b9055d085610a825d042d275e248830b13ab) (ReplayFast.packedGroup 6 0x5420f3c00d052107162808625063e14120d5c52512920f3c4e7412786620a1c13c85990a7a2822074c0a50cba120c0e38b1d01d2002432e81a901ca07d40fc87bf024e050e0728829001a208c04d82870ca218e43228401052a0c04327412781ca19740d487bf105206ac41681f503f2071c04d80e50ca218e420184c30c8a20bc1b084ba81d319740e38b1d035207d40fc81e704c6099c12f80a50906039407383fd00121efc04d8005001a194432086391046050c31d816d024e15e42c581c501d20f941b0806f0c8a005430a41c581ca192c25d8331105d03a607480e706de128c1a181c501c608fc31a436f81ca1dd41a9882f07be0f341e883cf094e01bc31740a58cba02940e381f716390d961b2836b062508d626186f0814b002404f40738cba03944138073035a06c40d480e7108e02943e7809f013608d4094812d04d20dbc0e6847d0cb21ace12681988cb311f425c8b2309130d8c54742358cba039c423848903aa003411a44898cba039441380730352029404f81ad01ce211c08a800d046a11f40cc8249132209a4343817502e6055c44c862308ce226a11ac8810cba03944138073014a1f3c04d81a9013e227c1a883310c9501ce072882701ce211c32e8235025601cc53a84770cba039c42380e5104e122411ac0e5104e039c423865d046a071c245c0ff07de0652039c7cf00e6027c04d863e846b0394413807301ce211c32e893701fe22741f783f7032a22640ea889f09a6130c3594073846a066c072882701ce211c32e8073091304b409580a50f9e027c04d836f077311f4539436f9132227444f84d309861942052c0e70012211a039c23500e6039c42383230cf600243e780e5104e039c423809b0c92029405086ed06de27f436a8403113108d6072882713e61972039c0e7108e08d40048072846b0394413865d13e62272039c07300ea19641dc80a5090a122c11a865287730c640cd88cf090a12242458703046b0ee411a8506919f197407288ce8cb30c6432e80e5033618cc05286590912233e5648a33113917261af83b107cd0ef60c7899a86ff082c4f640cd877a17241bf4033806603320a3c177028d1d2e11686dc863f0c7c4ec40d5848603520f7c1ef0e9523261378534902b0e9c1e483e69017055c097811486f7202c1bd837706f2233a1bdc8d506f62322405c815101a0dd44054b2b89060c5c5448b2989060c5258dca6716352c9e0d481c916392c960d883f901f51b060eb84be8d771aec25284a90d812c8e23e81d5097d2c8642b831b10b52c7e05b821b84a206620f5c21b03d52c762418194947311f4240851e81970ecc06540cd876e03320f5c1eb0b2119ae32586b9010219aa4f9c477036206544f9819693b311d418a4455898e11c40028113021e12e429c845504aa05d40b142f991c2160c4768a3880bf00ec17c805f13b12c6e1af89f094f710bc53d4277850e09da24fc1ef03e6127a58cc877029a210a477c0e7004223ba58bc14d10d12c2e1fb83f295e70b744834ae180c202fa568c26d15c12ade0148ad0953309ac29a4451860211424b8c43312e1178e07385e2952f0fd45854a4f88f629ca4e9c02915310b4e21882d2834f17cc0d3498d931a0e44127494586de293a146c28d128926361278389152d0626080818901f923de07488f693070af4156496b8602261a489c0e915e523fe2198962883f03a447f41dd83ba07c420f458d86e6285a298c099012d0a7629d898285370cac2c64299865a0a6414d829d12250a6607488f3053214c22aec4330ab9241e2198ab68b1b241c18485b70b7e23942c481871319081e2c68206921b06f44b541878336061c4e94907865624344834b1586be12ea589c0ff020204ac0a04b1185fa11b2587c41d08db05fc2364b0d8f6e10ac3d8493b886224ea585c471098e1272584c43108d92c1e445842d10fd2c162ba89b093930ddc4e440a9804a1d4203cc0a900f12c0e0be806e96030f3c28e49118136244257fc42d0fb106260cd811703112bf60df810a91df23bc0854afb8866174a57cc09b01192bde44b8429112114ce07485328fdf10a43ec47e98fde10b421487e88fdf1fac21587ee95eb0f3c2914a2d885e28b2578c02701a62bc448a4af386f2081405ac02701a602d448a47058e0a12da4a1c4c7128610740bf82f695e315540474aef88660aca576c0290ef92b9e21288ac947f131c25b492189022482250c4c70202128451f849e92cf06944b349d393a604222b7c0e90ade2b9a575c24d0a490ed61da82bc95d300a43c54ae7837a271c4da8108955b039c5564ae5884e225a47bc1bd11ed23fe0de88fe8a6706f42994ae3834a271a570c42b0bc12b7e04d807a95bb00ac4494acf884e2b3a56dc12515652a46060807c8abb0e6415842e788520b9a05ac55d0169093e1598a9105610576127815c95b306f408543d987b20b32382c4bb04a61c1256bc2870136048c00f4ad586360c2a569c1f309b12b4616285a90ba12b3e21188908a5b09ac162852c959b29e42dc86e509f123c613588f115392b2e1fb83f9114917ee2fd8a389593209c1fc889c958f008c3fb4981857e2602562c51509f12aae55584be8b372a742cd86648b03152c2c0406d82fa01b2561c17b08dd151e18d866480b3151c02c4ac18b0e062a55fc3c9073515962b28ab2957b))) (q (q (ReplayFast.packedGroup 6 0x2732200c06f0ba90b9e03782e687d701bc29443e980de149a1dec06f11f10dbe0378914864701bc2f0429580de24120e9c06f0bad06ce03785da835f01bc1f5417780de1762000c06f000105d603788f282d30b2c13d40b580de02d209bc47914f504be00b8710824f01bc29a40e98e36015438a40e782ee04da072c4b909d602961268212813f11dc0d9406f81ce210c32e806f13e6049a037c06f01ca027c416831b00121efc052800d0136208c19686e90c960dac05040a5801201bc18380e90652039404f80090f7e01bc416831b061206bc2da854b15be066c11f865c813f05a4037865d035e09e40e980a50646002432e81af04f2027c32482950cba06bc13c809f0c921bb435b806f060e04bc32e81ad035e09e413481290cf61bb435b847d0972001454386e5132205d433486870dd6020420087d0852b1bb40d7865d052a11f435984b8852b06bc35b806f060e04be14a84a9025d0a5604d87d6814b19740d7827903a601bc183848b025a0a541f7847d03220dbc004800d0202027c1a880a513fd0dbe0378323863621e214ac65d035e065213cc12b0352122a0e9c1af0cba074c24581d3035e197409684d3047f11f40ca41d3835e19740d681d3025a04a4269865904d211f435941d3835e074c26984d507ee1a1c1f2836d022a264420d8159134d074e32e81ad035e11f45438005001a06641248269132205d40ab868701fa136432c83ed07c20f941ee8a210a0e0bac15982bb087905a603783070645029603781d3014a095c11f87d50f9605a43e8423f80de0cbc33541d380de1f5c44488a7050e166a0d7c65d03a61f2432e81d500de06bc197832d001a22220d7c65d03aa074c0e381af00dd08d618d8910843716dc4978af8835f0c1c04f809b01d2192a0c1c5fd02fb155c57c4169865608d2097c6e901d300341a840a58d7605a204ec265044a2af203ac4830496086a039c20d163d01be07388430cba01cc07280a501d201bc04e812d025e00243df807504d20734522820d049600143f8877501a6026c31a407581ca0274096800d104604bc00487bf01d2029432e8179105e0cc40be818314862c74498809b0c9618cc31f835f00ea19220c1c65d01ca08bc0d7882d0136192c329836306be1944243864882fb039404e812d001a208c00487bf0cba05e44178331014a120c04d864b06a60f141e7864d0caa05f41118111033105f632e80e514860dfc114883109ba194a0bcc1d51516293a0a1c9cf16362ca204ec09d024f0394410409d8cba049c07483f713e603f411580ff04d226440bd8a87022a106c04e8418824f07340be8a44813b0db40f2406f80e6049c32e806f025202740b78a8702f2098407481410286029400289f303ce08fa0c0c3c9139d02760378129013a03f20b4c6f10d72129c37a409d8cba01bc0948b2504ca03a40a180a506de02740ba8181001204540ea800503ce05a41f282790306273a13cc06f025202740ba80050cba0024592836f02d20f940f3811503aa060413280e9028602941af8b290307060c01e823f84f208fc3c9861b0ec509e63b0861b0f2108fe11f84c310e908fe328862b002219fa0c1c65d164a120c11f82bb072a2a6a0b4c483138a0c9c14a83c5165102761b7865d00de09940948b2504ce09e41f6816904c203a40a180a509060fa40048115030607541de8005001a10f417f82bb12e202741ee838b13e2271204ec3ed0a42117c17584451156228c3e988a9098602721f4c36f0cba01bc1328129164a099c0ab815502e60fa41f283dd087a0fb415e82bb15360034175891887d30dbc32e806f04ca04a4592826701d2050c05283270c3a0fa4311840308761a3c33c848708022b2a201c65300221a021f4c68b0dd610ec377436f8cba01bc1328129164a099c24183db07c2276c4e2829502ea10f214ac009022a07544de42678a02141c1c1826684f301bc09480f884cf0ec4594423f93b60af41ef83e5001a07d61a989c480df01bc32e8b1d148603a41238269044a054608880f880df03a432e8483035a09a40e6892d148a0834125824903ea0f841f283dd02a20d7c594839d04ce001403786170f0905460fa83dd07ca0f84074865d035a09a40e68a450492092c106824d125a06c40a181510906273c1ce823f04cf0aa408a80f507e508fe002806f0c2e1e343c986910f2107d632e81b10906271432e80e9035a09a40e68a4504960024124800d0362050c0a8835307be0f34002829500de185c3c687930f22187c3c3415181d2197424181d5149e12e452281ad049a09a20a1c48302a2293c50e81b1141627e2093c07301d21974241812702a207545278143148a088c134813902fb092408a415189ae279c52f414384ca098432e80e507d207545278a45143a00140068b2913f21dd4411837306520d8c55b8a8f104a125435283950425049e072882900e603a432e848307d2049c0ea8a4f097212ec522850906520d2c19d8347044609344118269000a1dd4372828704f216642ce853d0bf2050c08a814b02ae20ac165844c828703940028775022e05c40bb817d003a185c032875313ba00f417a8932824f0394039882f10520294004800d0f7e208c0938331022e0394006882310520a1c00487bf0136050c32283610c95027607386510d961aa437d868f013a08ec233821d0bca) (ReplayFast.packedGroup 6 0x29242b44729884e00ac3474727821605340dd8aaa8a5714ac4ac4721827a149238dc029024d17ae20e8b11082d16565878416802317ac2ca871b00221cba38fcb190f091c661c083e68e2f131c2a184bb04a628ba38ac1a30e151c4619e82828e1f0d9c40a470d86020a3a385c12501dd125624a84888b5310ac2d445dd84d61772171c26b05c507c623d84ba81f307c407c465983aa1962360c26f12250b361df82cc8c9f11f4360463f84d618fa2dac38f0c9d150e2388a3e84af11fc12b44e9845213a2042c3670109069e2b481a68a6f09ac29b440d8516103222ac45502290f3e25d83cf09710c0e1818b02856b0a1c0918543126901e62da854b0b6e24bc487826f01360dbc18d807901150a7e1378425056a009414f4703834a068441f459185c2241a202c5450809081e10385908dff1d2438c80130e551bf61e78aea89e313dc1e484f08df709244c846f587520f141f345b38b661c3c38580550e19177616584290bba09ea378c3470505182e305818a8dc3075c326834b144212d22d4c2c30b52258225ac483097d126628a80a4873b0f141a983e1073906ae1cb89a10bbe08442dd8499131e13cc129842f096a06aa365c43307260aaa35bc2d905a20f9c1b483d48cbb0bf44c3464588f60c5a0fbc1f7131117ee14389b3075508ce08480ef037608ca2cbc395137e0ab41f882d905a20c5418b824b06be0ecc1f3427784d609da291c26b08ed09062558240859b09cc17882cc8a3f003400581e0825f147c097871e8a3f00540088734891b068c0e98593091913ae33f88788483090449244e989d2189221ec14d08791366137864488b70e2c1ef83db130511661c583df07b6273c1e68982875709ac0d7437b897612e41268af485f31b2c48f40b3804602ca060c07d0182284405e42e38c7e0b2c4b642d788f612ec4fc8a1d03290b1e17182d684ab10b4162865c8467066c37f423187d624bc04541db83820be20e5c1db1245064609581cb022905c62618331038217ea0afcb270281056e1348155828204cc07e40fb837e23f207cc1e3025209a205dc0fb0176095413c815704d2089435b810f01f103ee1198255147209e407d852315ea147c1ee81d5153e1a1c04f84d881f702ec510825502be13ac0aa80fb001a29c207dc0fb021b003443740fb817609540af84eb14722c2c0aa814b04d603ec3d387a10f4a0b0c21e40fb84d621dc07d88748177095413c80bb147208cc0cb81ad036209a40b8819903aa147c1d580fc81f721c4163843c8177095413c815704d21cc412a827902ae09a40d6819704aa09e40ab8269035a116422d83ef08fa278429083db07be0f2405d810d032102ee13c815704d2002400681ad1626290c0ad80fb04620af405d82ab0dc21fdc3ad837b0f0a1f24058c021016108ce12a827902de09a411981410b2e264451c819303aa04344a4851f04560fb427b415f841609a40af8279838e09e21d5c3ed07550166010806500b20faa377c429035d1bb623d834713891a2e590811b0d1507be11181ee86db0db426a46eb84de0faa374c4c707ea11c4382827d128518461238101140603fa2edc36916290c2e1bb830b005609bc2ed458191c2160456f43d588f60c54189838106760f9a1e8c3d107aa286a113c0bf0172089c37e41d9839607640a0446b8a2a10bc5098a0d08d6262a300c287150218022e0c5c10c21150e2a1801e849702e412580bc8dab118435c845c86e306fc1b846bb87de0e5435d8316891f123c365c59303a51aee1f783ed072a2c6c18a425787260c52043c257010d0f1e12e826502c50ba61e382e88d730954290427584d609d21ebc02b00461d7a070c3cb01c1092e12580e2810f0f5c06f4085875e0bec1f34081810a020439680870e51020604080830e8d021639c8721010a1cda35bc223049209a2359c26b0bba1832046c1c306620232354c81b02360494429469189ae1e4a16bc2d707cd1a3e13684768d1720ec41c468190c221f410287f68cff0c6c43940b1818602c233dc3cb07a2273a33cc8e31236023a335c429138119a623c842f158919761ba843a8cab1094572465380520b14150465187ca0f7c003800306991616083858504f5193e169838707cd19360eb8a2480e300d4038464b885610ea000c26b000119260938587132500060008aa68c8b17744bf464188620fca31fc423035d18ee21281ae8c730cb40ba429f86ea0a7a31ac32f0ab518ce069850b0ced02c606980b107790a8621682a08c5f0cb42ad462b8ad60c8a311c4790975187e0d185668c3b23940bb461b857e28a230bc5631371185629e83e88c0b009c21b45eb8e8a1c5c00987268bcb049c2ba455b84de156a2f0c1271575177647681768ab7176c18640b38166156c1de458b824e239a13ac58b04e9175e13585d68bb317642f545db800216fa2ecc1270b0d175e0008a52853f000414f45d5825a04522e5c2e508c10dc626183708b3b253c2cdc5cb0529165600b80150e19162e00085a280df01bc464427780de09da2bcc06f14d514de0378a5a8a6b01bc52a452f80de2b42296c06f15e114a60378ab88a4f01bc2ca452580de23d2283c06f0a59140603789ae89af01bc55444d380de23c2253c06f1531121e0378a3a88ef01bc29b444b80de1812222c06f0bb910f6037844a887701bc297440380de)) (q (ReplayFast.packedGroup 6 0x20841a38b0110f6142c2f0887909fa285438441fb80a607ec13788730eb608c619c82b682ff142c2b9412b87e20c5203cc443025501b6137887300da014c1a487c880db014c13782db10f60e4443e807f042e01b40bf823100f20d4c1ed83df078a2c244f8407980fe01b4118835102fe085c1c8826b07c20f941b08363161211bc207824f07e611d424188c51166070403c424f80fe09ac42a81c307e609ac23a848309fe23140f084fd0d7d08c60bf8217072209bc1c38b0108da0bdc4b483df07ca0c14006834f000e05842cb84bc80db01b405841fb87b60f7c1ee83c5079a093c155412b888e1ac2036c05307220ff4580807f042e0ce4036812b072a0aa418782a707aa001c17789f7134a0e7c18181fb001a1c7c35886970d3a18f434f86990a1a142c1ae83a307b104ae1f8834100fe0e44118812a85a70b742cb4231801a001c12581610e3e251c35886a309ba1ab2095c07f042e04ac168800713ee26941cf82ff055904ae1a08339042e0f9c003807f13ee0e4418f831505a61724095850b09fa1c22036c3fd00a60d0419c8391160201fc10b8007069a0b441f383d5049e01b422e89a50461117622e89be8463085c1ea83e7063e0e44580807f13ee0b4c095850b046219dc31886b110ea1c7c024812d0fa20514349412b80fe27dc40787a709fa034c09585c90ce50d3610b8007067201fc48c89f7134a0e7c159834d055d0e7e234839f0a161c0422386e6873f203c1cf87a6897b27dc38f84698d3a1884358865f0a16012c3d3445d876e092a1fec379042d0f66136826b07b10e7e06986670c32013432f439b92fa1bf44b9412f870e04ba1c8c0b112e2085a1c4c09b0c850de6135833d803e21ba118c50b04620b4c3f242db868e21ca169c81111b2236c31987a8851b085434a423187fa130c2688706842f09b4438412f868e1bf2095cb2904ae08543408660819b0e7c06640b184de21ca03cc26b083a27f408b861f106d014e135886e809f109c34740438c7e0b2c4d9401f8016007c1c3830700f20b6c21887c90086013c1698217141a2afc50b404f8fee001c3c2838700f221f41bc826f01621d6a021c2db003e1fdc0038785004e1f241c3807910fa0de41838a17073618d443d401f870e0b6c2188007142e0abc1b98389003e0af417d828306521e143ad80210ab5007e3e482db086226344a282d3070e285c1c882af001a001c1d48043141a08c4372833d05060a14421826f013621d40918a09003e150402785751395013e02780530e49010e1d4838705b610c44c689a3128a285c157839106e60034183826f000e0a34302828302560ca41b18293061a010c08b812f083a0fdc1fa868a808716dc487853f125e026c1b780190086022a1d4c0070f09088e0cc822303290c864d1832087370b6c21882af0752003403c800715260e6c14183c908ca1174234841302ba12f2302c2db08620e444c6828d0e21148621288a0846301e416d843102560bf4118412b80f20b6c218846108ba04ac35c43d587161c621c3c87305b610c4157807905b610c41c3828305f6285c1c5828d010a0f54118c23114190e1e03c82db08620d1c1a08339142e1bd417e86d484631ae4290846104c2262a03cc2db15de0e1c1c7800b12e210c4157881507ce2514483800714f20034302807906520a0c142828d046218dc19787c88c6f1f8440687a301a6009c42b88d10136048c31b801e8463234c3f3826f0136204c3d5802711ae2174091801e80f30b6c21882af15de0e1c1c7800b12e220541f38605128a0dcc483800714f201e43d982310ee21fc43de4231920e1eac137823110251ece40b87b30fea1fb2302c46b0a2a0cf4265890a80f301e400589710fc201e416d8aef06e6241c137830d0b7e002c00687bb12be18143e2407985b62bbc1c3838f001625c421882af102a0f9c4a28373120e001c53c800d00f227945068509103620343d187f581a6209c118407985b62bbc1c3838f001625c421882af102a0f9c4a28373120e001c53c800d00f2070c3fa880d0f46034c2968827813618da3fac1c30437086c186407990b61fd442b8079061915ce0e185730b61206e18685b70bee12c40e188428ae715cc258481587ca0bf417d8a13069e0a0a155c3e7057a0f1415547f1804e156a3e8c74d027a1dd23e7c86713962102095c2db0792285a094c129025609a20dac1b504d1174619585d08f43109c57b476394ce0d9c1f3475382f6117a3a4c0270a451d1e1b489f88e37122425c45fd936e03ba257c5fd095d1c2e385895512691b5e136871a89e712040cc84f709e610bc36b437f84ce08bc1bf47459652290c3a580bc8cf30cac553461581a60cb404744cd81de26dc08443ef87de28d40eb861488a30ebc15e434d85fe1bd201ac035129506461b0834c826304c41f684cd08320fc40c8845113f9163615f858c8bc30fe448b455584d6178433c808f13ea1554029836e8bc309ac3a285a304f6015402885e08e8b14ec523804f11c5166e1f783ed12f912b6261859b0959185628a89231462125425c42df85be0f9a118c0d3004e026c118401f8c2a007a39cc02714911c8601187208a5706fc295472b823a1caa39bc31b124629dc19484c113aa259239ac42713911cae3958ab28e5f09bc294437786ee121a315c62b15651cb618d84008e57) (ReplayFast.packedGroup 6 0x26aa181c01511dd0c0600a853285ff00542b742fd802a14b217bc01515590bce00a852885e3005457142ef802a149a173c0150a490b7e00a8a4a834f00540d342db802a100a16ac01505cd0b4e00a89ac85a3005421b42cf802a0faa166c01507d10ad600a83bc855700541b742a9802a0c8a14ac0150529074e00a81d2836700540d941af802a06ba0bbc01502ed0a9e00a85cc854b00542bf4293802a2422146ca3503ae1c6c327428989060a02141c12304510a0600a83230ad6046c2fe824484fb00942534127802a049a137c015120509b60cd8a6c84d70474114424f823606fc1144245823608a2120c19b155d060e0c185c6846f0cb40de85ee84670cac14385e7126908c6165814d0b0908be00a81bf0b16049c0cd8575133224da114c0151299088600a811b02ee074c47285630465087e00a811b0c5508664e789f9148a12d41e48a210a2a26a20edc1a303820cc427a81db0ace160c00b8324842f00544e341fb8baa1bec34341f381360ad20f6c015091d078604d808c83bf00542f2810a831b29f44d4416f963a1844521404b8a2a27bc1b4804a82d70ac450f83b4829310944454145802a1522095c149017d03864b683aa81bb08143b940c588f60c5458d864481630a1c50289ca8143104424a407188ee0056136801510e1014e1b280a0809712dc56984be806711ec25b870f0c8900561378873002a014c00389df009609bc029838700660ec403883c70a0901c60258503002a014c03180dd14862c741148247042500ce00a805300c601c406e803300e2014c1378387002a018c02586ad018a0b4416c82810d421a641d289cf068a0e0415483d50cbe05943b1835706d20dac1e1851d0d2e1aac31e80b10d6103760198681051903160258015018a0c3c15640c5806601c4356805304de0e1c00a80330d32037435380c5087e1a1206ec015006610e434c40c592d60a0a038c05304de0e1c4d2404b80a609bc1c38007134a09bc0298387002a018c4ef80c50716001c070812b0552002c06e80330d321a7432f86ad087e10e434286a7130e0c141808621009601c2095c03309d218941e3822f0d2a290c34040e1802a0abc00a80c500a6018c4ef82d107aa0ce44fc8681002a277c062826f00a60e1c16883d500c6001c19c89f9006608544d28694818b005409582b08163129404182f3066902b6102818a810f0b5416f4063872a26fc15688eb05a500ce10b803300a60de4006871e809b0d9c1b089f880932a4405e403588f60c5200ac26d10e20054019c00700a50056137826b018a021c0628063002a02b40588a1b068a273c1c589f9010a120c137826b009a1b7c33386d30786090c02483590c4e0bfc01a83d50d120d941b4816b0c8e1b8c04181ed066617141768219043e00cc32b404d818a018c00a80ad0162286c1a289cf071627e4042804d00aa0bfc336866307aa0da433880e1052619ba070c2f106b209b4135844707fe0b340b78288818b018c00a80ad0162286c1a289cf071627e40428483018a281c137826b0d3a1a8432f869707860d6417880710096188417f83d506ca0da431e86ab01060ccc2e185a705120ffc14986a680e309bc135879f0f5a0e1c37887a70a3a1eac28586b080c7031405680150162281c50d806300e21a0410a80e0809b0154026861881c309bc13586610d2a1b1402a80878f3e00340a2407180c6031405680150162281c50d8071042a1a0403f862904d61b4434a86c5010e112435a825101c2002c18b88c307e21192043c26f04d61b4434a86c50d8e112425583bf0482170419b407180c6005405680b1143618a4503826d04de29e406e80db0b720f6c11b825d04a21a0435a86d10d921b1c255837d0a0a1b3a031c0c5015a00540588a071436010403880630006021a038c0ad002a02c45038a1b04d60bfc0018007000a202446388b30fba01c442a8205037a06342c188e5021225dc08b811b118220dc1fb80fc810f09b41358087042a1a0434a86d10d8a1b1c1228449077e0b3c2c786130a26090425184a50d6a1b3412881f303bd03161378053070e03120b7c5a50b5d0316006800702c102b602982a30162002c00a89cf015a136c16c826f070e05bc1f081650a3a03143f187db0fce0034285851f0f8a06fc361416588f61adc38240c5939e0034188836906d603140b288b482df0a8c05882d905ea00541f383af0621059618c831d001a236442c81a5037a1602062c4db0a3a0784062885d116e06f41c440c58a16031437b84a90d8505161c3871e818b1c1c37984ab0d7902b600a80b100f3281c43e401584de014c1c38877002a0e4403c850b10f901e6029826f10e60d1c43d401584d60054437839104de0e1c16d8b00802b07ec1c8826f04d61a4c4f18709002a1c0417e8ac302f619745848387118e22fc27e88c500db11d449e401584d621bc0fd869300da1a0c03c85ab0db2001c01a80150c6101e603c81fb0d2601b434189d1006a18c4159827d002a1b6203cc26f070e01b41c881fb0d260fb415282a70dce1be41dd80ad00f221da056c6f913c61c24136894102de196c0a2802f015a1b441248164815b08841d080ad09c6157c0624145828a08ac3a041fb80a607ec127826f10e61d6c1a08230849f0fb409d806d027a03f441041fb84de014c1c3839103f604f443e887710e6)))) (q (q (ReplayFast.packedGroup 6 0x1bc4145870f006612fc2098a3d02ba118a0eec34708f6289c18983a706f209fc16384cb0bb612dc129845303b90de6513847b068e0c4c1d38378887b0d2422e81bd0879117614b8655077610fc3c14451804a00a43a6436b8dae0daa224c0290f09111e0e082fc88870674544443f842e1e440d187748783002c3ec436b852e19540d7434f877610b4436404b88f6012c1894349801a2bb402740e587e203920b2c01f02c90c7e238834885f70f6c18f405d80420172025c47900950a3623e828c826f0bec22840b1860e04da054c02b01510246058809080c303ac030434987ee128218fc38516520ecc125423d870a0c7a0cfc127069106761ed80c9070a092a090c1bf042e0a941a7836b0452067c0ce823d07820484288420b8902082a21ec1c310d510e62158876886f00ac291408d81360232207c8bd12d614e21dfc42b077d0d6e012874e80c3102c030811b0aca06f40d3406186b60184430440d8336177a1adc7f7008a1ca443842c986560cb43f342c180421d7a066c2c105920d6c066440b8f0a0114204c3bd10e10f4e18783b180161f221bfc59303a506ae4ca8397035608441bf84f2870f0b0c3254379881a1bc2174c347144e1bb418983e505d2268a17ac997059d0af654280708563002c3e6420b92f6065a09bc433070e258c097406f850e0ac202ec065050e048c33e82cc808b25c4439882100ba01bc48382bf057a01142c880030f9204dc43b4045812201143c287c910c20cb40de8554808b024448382bf0f0a218408d82f5041621d402283788417082c4f2887b0a5621e217ac10305bb1c7c5518144857b01bc48382bd05ba21ba15ec06f057a0244437878510c2007c1d88aa306ad0af6005886e8563048c16d424183760ac2113c7f9003e200209bc42309b102c61cc890704222b82030c5df048216ea02ec06f0aba0174483839900c2089a022c2870162143c022867d0b3101763ad806f0aba241c1cc805d026e05ae0108784826f0afc0ba832b05ea09c421982bd02d60f6c175813710f502461cc8907086602441e94303837a0c0a1d8c7c915b221da02ec05d076201ba1e9c48104220fbc1e984f887df16ec1088607017d0ec62ae890705ea0e641d8824b076e0af21d8c2f507b60af2037c06f0fed017603783b1120e15741cc82bf02061e143ad886f0042007c15a871f124e017406882268763002c4044091873216ec1088091017d0d8e357845e856310cc518892314ee0d8c2da82b1057227c2105ca31086624fc10543ab9046007c415439380161efa19fc3ab0b7a16841958a6281db0fbc518406f80de2082046c557011901be03780ec85c32974204406f886610dc03782e10726046c19f887b04ae2a8c1b2439388660cfc43d81a1023624a449f856510f206ec10f873715450cfe08d8a6485c310dc2198785004e0b8408d82cf020e0ec20ebc92910f501be21b833f00de069c19681f310e9069e00187c880df10dc219806f03ae0c1c43d893f09d621e42a385bd034d075e19686790386156457c406f80de10dc1c9843310f61f24430893f03ad0e4e21986790ad614ec43084810236133219fc33f0f0a009c1c98860867f10cc21b82e1067e102c49f878510f20bbc2df854688170cb43488aa6867f10dc219840b127e1f2403781d710c1082e5288aa50b69075e23c8433146a19340eb820b037207e41e784b9097613b419f82b70561102e219887b05c319e426b8784812f034404b42578d360b84235406f8eb601bc076c97110e501be03780ed086e008c12b837990ea0de44304257804610cc523867904ad01be4b8806f10e50e4e207887484af21ec2198929148e14dc5538aa306520b84205406f804601ba076c25708221d6c43a8127023a15a40764107820e21ea1b3c2cb06cd095e3c2839310c21d6c21c89e504ae21e221ccaa305ed0e4e3c28439082210dc24088730726273c594832902ea0afc16586cb10ee276c4f28a8888731044037c11b00dd0e6e013839a886f21bc003801f0f0a009c1d8c87707621e1220fc67f0611104601180270e99103e08e806f80de0dbc2ba819b021206ec4f44403804e077a1ffc3930866050a1bec02705e50d761be811b1609095e0d1835c825f095c503847f072610cc5138341025d0ec608d839b85f226c2097c39b076213dc09784ee878b10ac1e243eb88560faa1fec14d12390fae19583be878b0b0c1e243dd93f20f7459443e9858a09da0f2c4d503ca07e40ca43e78382085a1eec32906e616a21ecc1c105490f264b783aa87430e8454343c7898e06e21e2c17512ea10ea1dfc3a512c10ef621383bb805201c2173c47b05cd0ed6189849313dd041e47288ed0a2a10bc08481070376052c491898108c90ebe38a856b05510e96476817687470a1c1d14241837609021d1c2c30d190e8608b836e873f049c5604391884201c21c4c47d06f6066212ac02904a90be6093857485cf0d1c38b8a26827b04f41734015802a0be21bec0150e710de600a872a86df0054534436b802a12b21b3c01508790d9600a862a86c300544ab435d802a1c821abc0150c390d3e00a859c869b005424640b3802a02ca1a4c0150ddd016600a8058866f00543244335802a19aa199c0150b150c9600a863a864700542ec40b5802a02d2188c01511ed0a6600a8298861f005420f4305802a) (q (ReplayFast.packedGroup 6 0xaa2017c033005e007c3c7802f0f0600bc06d803700c61dac019814d0f2a03743be40db81b600bc01b877281b7036c017878281b700bc06d8033003e1e3a06dc02f00c6036c102842902321dc4149876882330814053820301ba1e0206dc02f025e1e52031c02f02060462017c0db005e002c03140db801a00bc097800b0066007c3e187d3049e1f62031c0370f7100be03f80370fee01fc01b802f068e11ec0318033003e04bc00680d302c2085438f86810e75018e31480db04a212fa017c07f006e00bc402812f001a00bc43580270066007c09385751096094c56c88de805f00cc00f812f001a01fc01b80630fe6201c017880080c7003403f8037025e00cc00f8027024e15d40318841162e16c2031c1c104fe06544264037806600b41ca80630d76051c50d831705b211d412580370db6040411681b6828f00cc35d8063072a00b419c8341056e092c1db89f107e20c543a58146832f00843a8414d868e281a097c14d0066007c183812e829b00cc21985d30059014e2418052806700cc438408582460e6a030c39107e500b60428775005a0184042814d032e007c3c7848303c9065e04281dd0f2905360428119801a1df2042c0851041020e21480828163120c1a2807507a20e5447480e28107070c03f810309060534285810b0ae615c41948609139e27e41b984e70402065c0fb81610e66020c39f4085805a120c0308119010a02c411d800b0562078c00f87d90fa60796214828083c7007c0f1880506fa22aa0f1c1c3003e09c40ca802f0512089a0cac807080622b2042c23b0016007c241839500c61aec0068b29139e0ce41a0824b010a0adc2f5874b0e8a07942678195041a078a11dc0b1068e289c4fc838102ca1bc44d1823a8563003442141819602060428e428b872a050a08cc00d03ba018400f871f10fa210c43b8875137610a41ab4061806620940068033005a018424188450caa0a02030c00d00c22112016c033005a046400f8864823304640168033003e0ac208cc02d003e00cc4128ab1005a00cc00f800d108900b6016811910d10a2601382f4823300b43c1802d103e00b400681dd10da0464427424f88520bda11dc28b07a900b6006802d03ba09c412783ab0eea20c440c823b072509fe0138205066d093e127887684a7009c102830081bb10a406e8304849f00340ee824f0f2a10a4005877d02ee23943b581bd14c104662148118849f093c214800d0016094c08c87c484a7093c0168253072a289c006887b005e210a129c00d0016094c3e2835d0f75094e38f87f71086009c188424f801a00b40ee83c1049e0e5451388b1109a06fc08d84230451093e4268807037a100a123c36d0831080e21483d883d706840138205073d00b60068033005a07ac41e88330eaa1de440e8021029a0c4400587c083d700340ee803303d600cc3c48203006600340ee8247112200cc214800b02321f1a123c00b0fd5080e019802d001a0774101877f0f621ebc0de84290489080e01988910066080c21482a900e214ec0108ad90ead080e42f88dd06061d92016c033104a00340ee8033005a07ae42888bb11721e64214814d00660d84428402f83860cd2016c02d005d04660a68360805f00cc158402d805e00340ee8033048e1dfc3d887af037a10a410b82a500e208a41028203005a04640f5424783ba00340198897108a224411dc1bd066907fe21481df85de0aa20eec03312e200342058844831b273c0c689f8833b06fc025c229136a085a019c3bd0eda0ef403f8033009606740158773072e26541a083ee833b0a5c1de82bc8243120c04f81b107f2290c12381e304c6071424f404b88920ef414b8a5700e100ce1de878303ba00cc090804b033904861de8783024207740cec349077a29fc03f803300e211444e9819d1342265417f83f9151104861de81dd0f2e00cc51683f70bda110426d8349077a0a5c54287930f2204843c641dd877a29641de8033069207743cb81bd0452048c3c641dd87ee0bfc3c1404b88fe10bc585804a81cf03fc073810082bb0c9443e415393461bb20a3c0ff028e0402019c03306920ef40308774809728b423f8347076a012a040c42d10f900ce1b5877506920dac019829714ae0a22019c861077a054c040834903fe00cc173800b03ba07fc1de803302a60b9c1a481df02b9020614b808083bb07743b341ff83fe1e0c1a781ff877a07fc3ba41df823a077c2b58ab283ff0d24005842703fe093c3b841ff869206f41224153877a1dd41de800b052e295c220834902ee23943b581bd0212238c1528217023208ec0a9857b03d507760de81dc83bf14bc154842d0f6d057600583490ede1ed40de842d03b902062168b0c806700cc005876b15fe0eea019c349052e10f41a3847b006602043d0815d03be06ec25d84c107761e6c3ce877703a60474233840483bf0d241dd879b04d61dda0aec29701021e840198349037a05740eec349055208a429d811b12ee1dea0aec1bd0052077c3818332810300cc21e847b068e01fc1a4810307f60fcc0ae81bb037a12ec25f81ff0dca115c37884150d5202020aec0330692057414b865510ce08a408e881e82bb0a5c1de8a57087d00ce21e8033052e11ec1744033869201fc081847b03ba0fcc1a38a2706260e9c019827f058e113c26584168067289c23d83470626) (ReplayFast.packedGroup 6 0x92454383c70271067e43d810d06620b8c43b40a183aa29141aa8179149e120c09d8641042612640ac8b2309720284543414f939e2ca41af82fb149e07541c48497064d046624b81b8821b000403dc02d10dd000643987850002043403d8119008e053c1aa800910e20b143e4832d054221f208cc001021a00240a78119058a18e43e4411991960a243ef407b821a000400482c900f6112c466407b829e1bac47685d110e100064398785008e00040868119086201ea092c80b04d101ee0ea823f0336002425187c9065a1c2c04d807b0cfe27ec4b24119808e04340048125045a21dc08c87c8824b002404881db10ee0a243e44001821a011c092800110f610c4077833e800310c4048800903b60b240004125821a067c116812483bf080c3e4419f808e0244551819e83b7009c3fb41cb95fe1f320e1c4250fb1068e21188aa83430f2c071419f83be1fda023c047104105b6213813c829f00a443840c1884e21c203dc87910ea24fc43d406d88221dca023c04710c10126212886c808f1e14024806d021a011c060807a827b0b140e140c1858a00a436b82cd0b0e152c09e808108760dcc4ec83190342030209ec0290dae15a41e2887715b6279443a407b8092011c036810d027a11d403d82cb029d01ee23a807b029f21c40a3c13b10ed01ee23a84290bba0a540e981af065215342b185a10626143c18c81a100f62aca09ec07710f904ee35d864080ef25c44384047821a011c1b58873005201c401482cf11da174414c844b065210e443d81cb0f91011e03b887100920434077813b01e221cc218813d127e011a09ec431067e21ea09dc0f110e603bc0928047035e168409d82cb10ed04ee26383f508e209ec2878329050a1c5c382819e808f06bc2d08541008e21d2092c1af0b42049414988aa824b051c43b40f180e203be212887c814f10944584077821a01240368077014e223403881af0b421504023888f01de279444840ef859613641294047824a0a1c00e80470a1d029e024810d00da23fc48382bf0bf621d203bc87111fe241c15f88750c0204941438435080d012609e804900da04343c887890346029c54281d304de085c2a58563047206ec07880ef027605b410e81e903b6053c1d780710f1e1e34228880b0012183c03b876a829f068c10b81d30ac603bc0f4826f01e208740b6823902ee23b40d985f902060b0c3ca82ed04b60ebc301857d077e143c0a78359089a08cc26284df0699076e26d8206827b1024024c06d021a01243c28879072a04f40ed887b08f6060432284430629076e0ed814b80121f2209ec1a302960afc1658a1710ed01263c28873027a21e443e804900d904f6036810d027a21e20a5c14b0eb504f62ae8907057e0e642198a1f04e204f415c824710e621ec19584eb1201091e219892914a229bc2cd413d834604f43ad414b8042016c199836f029606ec0f5c117022904f6010813c80db21843c2810d00da1fdc123824b05be16b40f5802710e20b1414e887713ca09dc43a429d804e0f12125c10d00da092c3fb425380121f320f5c1eb04a621f20f5c1eb112d092e16f85ad10e20b1439a8872848f043403687f70a02161c0138879034625641b781bb022e21c408a80090296141c3e440ad80121f4a036c7f7015a009c086806d12e221e4340832280db14042b4824710ee10c40368adb10e9091e01382cb04ee21d447f81eb10f902b63fb810d10e60024056887905be168c3e4832d0d8224d4123887c815b14042c3802703460c8c0568201004e1f2443e824b065a18bc43d817506e619a443b4293828e21ea144c2cb0c71022e028808a84ff0a1c09282da84a70b144f5424f858a0592024c1a10636058427e85f30c16275c2a7820106e6012203dc01700f5092e1978446848f23fc43a423b92c221da119c2c3123908b62118ae6844f019c54d421b896217dc0bb42158846226a102c32d0435080e196829509b2243c4ad41f7848e106a0f2c7ef035d02fe05f89310171032e0658b2883c706f414141dd82460e8a0e1c0290896290421d40c5872a031202dc02100b5053657e8a370299067e2f582ac832b2ca431689ce83070e5418a831706be0d4c1e6845a82eb0b2c0ba40638662018a0c0c34b0c89059623d843b148205d202dc06500b60b3a0b0c31b12cd054e263837a829b0b2c1fe4147859626720a2c123046504be01182aa824306bc2de832d09b21634186411985961362070c2ad057e038206ec2870bad036e241834b0dc20c5a06cc287008502c62c4829c805b001c01640af872a21c2041c0250eb5018e0e1818280c3048c0a2403381b202fa017c44108562bda016c00b005e00b4019827100c6089a017c02d00c61dcc0068063005a1ee4097802f015e00b4019801f0162201c0c080610fe5018e0178033072a051c4e7406181062012016c00b015e00cc00f80630f1e02bc0318033003e1f4c016802f004e120c0308033003e02bc031800d004e049c2ba8849115625e445140af825e00cc017802d068e289c4fc89f3070205940a9406380c61dac016812f005e00340318795024210a43be879300e21e4416981770a16070c04d84fd0c1224bc04480af09c9018e013802d005e120c031806187ee0182031c063004e04bc0cf87d880c70034421840303860e6c09188a6805f002c017403785a2))) (q (q (ReplayFast.packedGroup 6 0x24c06480b8804b00ec4f98483005a009402d8395071a195403f886f020600b4007803907ee00c40d6816e807305dc29f87c915ae21d2018c03b0906026403a8073041a29140dd8030804b27cc081803b005a003c2418b27004a05040318067072a0e1415d83e500d2271401c8329018e0264027403b805a01744b8803b000621bc07787f70e921e1201dc02d0206017401d897110de21ec3e4808d02b9017e016886f10e2030409e405d805a21bc43880c1086e1fda027c86f10ea07cc3e4403b92e227cc0168b270076013c02f8a430c9a06b402e800e80bf084c0d6809c809f120c12e81d1009e025c58e819905ae0cec24482b701ca017c157403b92e2120c01683f702de053c0d680db012e026400781d103320e2405284cb096a0d0c15b805f00760ab403483d4804b120c0e8802481330fdc0b781a902b5025e1d680ca8113016c016839d0319016e5948a7d00b500c602683f70452045c07e803102d20ca44fc83690839019e01f803d018e019c134407f805a07d2031c00313e6120c5948b2b14fa276c1d9805b02be00fa02ec141044e09a2027c1d106860b5a012c20d03310086563875a8033006409b801f000e2a8c08c80708033006443083f707f204dc43a886f10f201fc037805d10f621dc12b815d0042049a00cc861004a006400f800702320be40bf40258032013c43c8087034a0f4a00cc861009e009400c843300c60464093858710f21c8c0df81d680c721bc43c81a512e213ac0ba88728033018c08c81270b0e21c443c886f0eb61e140d2872308960c3c00c87c880c721e404381a5061e069a012c861009e03c40108024806b293401782f10f1606fc1ca81810f2500be212837f02c1008643c886f10fa1d6c08c8021004606943fb80030f9206f42f880890b0221cc0318319072a00d443d402581e2013c04c83d70082000c0128097037a1c8c0448589005e0aa2044c1bd0e46026c2c1892f11ca2be404488e302120f0c121811f0ac2035204bc35b0f9900963ea88870ec200944494087810621c2027c087030e1d640be8087020a17b40c381270aea013c219800712c6025a027c187009e21920c3c087020a1d6c0c381190106008c4388af30fed061e2f681270aea001c0bf4105820a021a0bec021000e1e0a082c02d10e61d6c43e829f02fa04120bfc8770f0a2b641d8417d800e04620b6c1bd0409021e0438afb026f21c4041804e810f2184077816d08ea1d6c07881190106008c43887f7047a0e54001831512a604940c1831d098e021c15681370bd505e621885e082db03bc437887300e20464001816d0f9105d600182370f9105b60de832d02fa022a0b5c34b00d90286050807080db11d4036831682d30aa40bb853b11da238c30d827a827b04f43c2414f88622802012c025029d059e4418ab50f95053e13e830f029e0c02057c02d10de11ec0c0813d015d0196032807082cb040c38f805790f61f2443e805710ed03ee43088770f0a03ec43d414f8aea061a09dc86505fe1f3209cc871058621da066c2410199049643a81e30f9104660b5875a821b050407e410590e2007c1798876819b04242bb856d06521514170405d90ea1e1402e875a816b21d43c2836710ed02b60588678812f025c3c140a988f20f6c1c785171431028e17f87ca81430f5c05487fa813311441608788812f040c58b87ce811715d42c3890c80db11c438b4065804e01b202dc02d0329009e013819680b300140004057865e05fa00ec2110415006e19685a10aae16f44bf8a9d0c2a0c24066830c80330ca40dd82cd0a7a0ad44938065003209cc00e801b020a026404b8056803306ec01082cd0a7a019402d8059020a0344298801880ff0a1c1b84029858a00a40b2404788620a2a000c8210f0a011c000808b03aa29140bc8a4f00fe028c10680a1065227e40f881f9024a2872050c10d008e000403f808b0142112c43840a3808e000403f808b03aa2914527819b06aa05e410987f702b2009c1d0408b808e000403f8009021a120c05181ab0276022c0e5813d0f99022e086808b066221ea045c0ad008e01fc0518001090604ec08683c9112a05dc0d788ed125e2544253809b011502b6023807f01460004241813b03561952051c0a3001202b43dc8027038601c2051c0ad021a028c3fb86550e91028e056807f021a011c00084830c82028c194833113f2273c40288b106320dcc17780b50a0217d41008a430336126c457849109c206ba051c047000202b43fb8027014502b60238001001204344b887f7015a1f34241816c815b009c4b880ad06520cc44e7889506e60b14213843a815b112c03b407f801201fc3e9807f021a000402380ad035604643f481390652273c1b987cd00520e1a08cc395139e00243e9832902d216840f240ad8002043403f81190fee02b400487e90e9104e61d28168815b02b40138009078a1f3208cc07f00121f4c03f8047000200241ff87b903fe1f62051c48305fa06ec58e8a450446066c109836f049207aa03fc19f027201fc000810d10e200a443b8047149e07540d5838903f205e408c83dc80ff0004016813902ce011c0cf8a4f0336075403f810d068a1fdc10c802701a60ca4051817511220b143928275002e0dba09cc0470002067c03f813912e20e540a74139949e07544b8838903f229140bc821304c2) (ReplayFast.packedGroup 6 0x19440c88594804b24fc21984c7127609740198a9b00d2165414783e10a0a0092019c395006500de01b801900460fe4010804b084221ec551801f10de02b40bc88728097008400c804f006f21d400c83f9004600dc08180070cea108449d871f00c100de43a801900460fe449d886f00de21da012c47109920c7424e40238046009400c80370bda2b3c018c1bf006100de01181bf0caa00c600c83f90095008e018889500460054018801907f219d4210800b027500960128031804600c400384488063109c01b402988e207bc0a94025802a2192011c871003a008c00c8025005200bc0188acf00420064027c3f9033a21ea018c01908e6131c28c803109720ca40dd8035022e04242ba85a1047621ba01ac3f9081e03f2018c5190a8500be09a83f9028204340808133036900a6011802513ca0062012c86f004600940148acf027221cc26c87c9000602d2014c875018221cc14381230d66041c0bb4025804a21d40ee8876804b006401183f91459008e0128023160e06bc36b8786804b00840118b07000600641fc80a28047008c012887d085a00a412a878480532ba4038402590fa008c010887306ea05b40d34023804200740118019010200940018449045e1e14127887a804b006409a83f90f9206f40c4808b0282155c0f08af910f60ca4036851b0a85008e01080230006112443a83e90f09008e00c83f910ea1f2456b85410115006643c80230042006401684eb003e06940168029154621cc0f682f10e5a130425481bb0652188c43d4019804600840128019005e13ac43c8433034a2a8c439886f0af2121c15381d310f60dcc100859308f213ea017c02312e2009200cc023002a008400c802512e213ac439886f005e0fdc43a886f12e200c41438123019900be518829b10f500960108029004600540108025045a21f443c82f1054e06f40df86810f9221ec0578003006900960108025005321f443c802f10e500960108023002a10c443c80ef05e20a9c0df8681018a21ea011c871018206bc01186d70f09008e01184eb004203040bb81af004a23941fb8003000e059c02e8872804b008c01082ff10f20a5447d81a5031608043e48873090e035c02f40238042008c01480c1004900a61de8790804b0bc40df802d10f621bc01487848047008401183f70006109c0924023804619545168ace8047008417f81a680430054430401d80320056012801515f6009400a8433004600842758091009e0074551844506e6274403881db0f09008e0128015009e008c00e8433154621ec19f886e8047009400a8091003a12042198b0b10ee008c00388750fee02143c24023802a0094219801d004221cc048806510ee02a4031802280cb21bc55181de80c712042198b0b012228d4326806700061cc40d4826902822a6c03582eb056613b4146402390e6008c55180650006077a011c7f90eba008c397401d804a0054010801f00720074018c87310f221d443d814510dd00760128039002a007c08180ed04ae003a00ac9f310e200540128039003a013c0188acf035e1b5c1d44031959e06bc2de8031112a224c511887e806321ec43b83eb10dd00760278025002a21c401c8acf00be0fdc240803b0b7600740e4826902aa00c2015c3f7026603f40bd81f6803b083c0e8892a802b27cc4388021003a0094275887310ea030443d887900be103400a401d90e200745678021005621cc02fc87906ee1fda015c0250b7606ec1418874803b00ac010802507da145400e887109d621cc18587f6805701cc012805f0bbe00840318acf00ea05dc2e7802b112a2244449888f024601da015cacf02ee173c15485e3005603fc40187ff1002270c402407788ce267a03ac88d0e521ff2039c05f004a177c240810301ce03fc13181c903fa064c07283f280cf083c0e7892a80c72484012405f804a018c027805f0336019c3fd82a900e2154456e8487063602aa033c05f00e200ac3fb405f804a018c02f804f035200942dd81bb045206bc08b81230b7a03f44528ad5027e05041b98251017d017e02f802500c6028202fc0250b7606ec02f888f024608a4031c921159d017e0128921159e00c60418070804b27cc02f80630042009411682a90a7613ac027887910fa21dc43787850062042c0cd81bb001608fc0b2405f80c6013c01084eb004a08b42008329036617e4154853b10ee017c3c282cb08fa1c9a031c021004a08b40d784eb009e000c003886f00bb16f433287c8804b009400f886f009e0084275805d00bf03bc2bc887a80bb0094218847d1616008427580ef10f221f443a8031136e0a0a027c02110e5009643e89f3004221cc275853510e100860128021009e08441cb8744809f00b44378483004200ec012802d009e01741ca89cf165211640e286dd0172018c0c1805f10f1018e1ca8b29139e0a2c2188483005a000c04a809f16560f8c4ed82eb0559017e04f81b1096624e2027c48300421214027805d804a057404384a6809f0a2c1ca8421139e2cac19489db01c100ee0d68208806313f42128a2b03a500863fb802d10de0094018875b004221d409780dd0a9a0ca401d40318062009401c802110ee0f1403b403b818627e44e7831906e601f413680b280730fdc4904031804a00840784025807606ac01d89f3090600940018031072a017a018c9cf1656)) (q (ReplayFast.packedGroup 6 0xc14380111042001c421803111da2a740a540058022208400382b0800721d40088003001e210a001c01300b20fdc43b80050f0a000c43d800d14620024437887d0f920cb4329805f10e1000e001886100b204b41fb80090f920cbc04d89850045000e0008059025a000c01c8009009221ec0ae87c910f213ac2a7832f0015004e00487c9001a21bc002878505960112008c0eb00b2210c08d804b005e21840278878801708d456f81bb0336122a001c05903aa007c1dc400180160004001806f10c1002e000805d0007208400380019086002400a8003005a120c01a8009000207340e3800b008e013402c803b000a044413482fb0022063c0198141021a0fb40348b2b05760e3401e8a950039004600180350012002c02c80010906044c0e3800505f6073401d8269009a290c0b7806707da05ec1b18b2a801701640398041004a002c0048001039a071c521803500b61abc0088269044a019a008c00b148600040e6800304ca055c1098067085e1d4a005c001039a000c00481c7006a120c0d681b104d2001401581570f0a002c4b88431028601a41c58a0f141a117c1518a95004e0062005c003000207340e381ad04d2055c01a800901f200143c281b1005600b404b805304ce063c03884830112248421780f709e213dc03481e705ca0e0c15d8461007e17a42d980650022005c00986ff00aa1c4a000c003001200d42418005163a088c000809f0352002c496804302b2045407a86410111002e002800102522a3413440038006006c0148a45163a002c4218007104201bc014401b8036218401b80510042210a028c06f104100de03a8021804200a600d8860804300d40e38059000600b41fb812d13e600a2005c059035207ea001c07b0006208443a800b006e1e1200ac01510c1002e00380051085000e43a802100a2210c43c800308ea002c430405184fe212408e802e809300140124043841a01b201ac1d5149e007c02c40038006047416e401d82e601ac2e5401b800600d4410801d00361c7c0244035800e007600d88428007000c00a401b801200560c2805700b2006c00e803507ee04b43438a01026208ac09f81d9021a175422a8159002900de06c8876806b015c00287850812007423d805700f600143c28875050e0064021814703b500763e4805700f6016400d887b03820cc400e806303362c4c07f8111021e00d403080370ab21424100808f01a2096200ec05700f600143e4887b00b20fdc1fc83310382006401888ed125e254404780510f2200743d2401b8036046400280568037006c03d40578f92210c0de8057001d01364f980591086208423a804c80eb001c4214073800a1e12038c67b01bd002e01a856b001501be241804c80db07340cc406987be0f9403f406782a20162017c617005d019639e80e90e3900ce0048005025600cc07183db019d005600280ff02c6097c0db400b802a002a031c01507cd018600a821a80bf0054090405d802a087a02bc0150489013e00a8220809b0054140404b802a0d92024c01506c1011600a84d8806f00541524035802a0aa2019c0bd034202da00fc1ad036211f40198659003e0662019c27903aa11f411f81fb033100c600a8176805f00540e9402983ee00a44fe804d0e1900a64ae874709a900964f98000804707042a9401f817609340948a8680370054291401980e200560778025002a108400280011616006423f80ee803321cc55180c1003e21bc5518015018200140008421161603bc23c803909b6006414b878510c221ec011828513fa13040a5832b0382006c2574023865618342cf890f083d006600a8aa301de279443c4015804600bc442800d005e0304011802900320052017c0c100460cf2014c0c1045a007c0a4402381de008c0048025818200644214023818225c4060801900460164421402390ea21cc0118aa30f920a1c26980c1050e2a841b989530842174c08c886110f205c443d8a510d49008e060897110e61f2421080c10122120400c8843000a2b341388291065a1e1455188750fee034c1aa828706a21d0a010c0eb00b1007614381708033001c022401588462122007c0071041002e08e85fd04d5001e00c8023003a00dc0078007005a005447f801f020621cc38f800b00ad001e003800e802b007c016802f04c20fe401a86a50dd20c7c07980070c1e251c54b83b30641003e01b801900460fe400a800f084201240108025005202b4442842513ca222a014c21513ca1482012c421127e029c4f281a28043008c00c800f02f225c4116400f8042003c02580210032008c01283f9006e11c449d893f098e00d42198117063e03cc0c4886f0f0a21dc0dd8a830461003e01281030032008c01b800f005205e400a886f10f603ec3c28877029a0ca403c400f82f2003a014c019004605e400a88630f0621a458b82cb005221ac16a897110d900a600c8023006e05e4081800e804b00840188025004200cc00180288097006401183f910e621bc43d81bf015a0cac0588433086217fc43e85c710ed00ce00c802307f200dc238893b127e131c01a8433063e03cc0c481bb079e00cc25d40258032007401b802300060094010801907f20674014c01907f20bfc3eb402582f200bc13083f9006a25c418f802901e60092024c83513ca0122007c93f086605ac00740338006) (ReplayFast.packedGroup 0 0x4439800510de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16549 : (runProg 6 (evenMask 217) (s16549,get4 s16549 0) p16549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h34 h50 h51 h57 h67 h74 h85 h98 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6453 u21 21) u34 34) u85 85) u98 98)
  have u80 := (R (R (R (R Z6454 u21 21) u34 34) u85 85) u98 98)
  have u64 := (R (R (R (R Z6455 u21 21) u34 34) u85 85) u98 98)
  have u128 := (R (R (R (R Z6456 u21 21) u34 34) u85 85) u98 98)
  have u10 := (R (R (R (R (R Z7228 u21 21) u34 34) u74 74) u85 85) u98 98)
  have u54 := (R (R (R (R (R Z7647 u21 21) u34 34) u85 85) u98 98) u118 118)
  have good : Claims4 f s16549 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R Z7430 u21 21) u85 85),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,Z1466,Z2646,Z3861⟩,⟨⟨Z518,(R (R Z7653 u21 21) u85 85),Z518,Z518⟩,(R u67 Z1809 67),(R u113 Z2937 113),Z4305⟩,⟨(R (R Z934 u66 66) u81 81),(R u112 Z2073 112),(R (R Z3206 u118 118) u128 128),Z4719⟩,⟨(R u96 Z1247 96),Z2326,Z3553,Z7105⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z7502 u21 21) u34 34) u85 85) u98 98),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u32 Z1535 32),Z2681,Z3995⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u80 80),(R (R Z7672 u21 21) u85 85),(R (R (R Z613 u68 68) u74 74) u80 80),(R (R (R Z613 u68 68) u74 74) u80 80)⟩,Z1897,Z2996,Z4399⟩,⟨Z996,(R (R Z2184 u74 74) u98 98),(R Z3260 u128 128),Z4921⟩,⟨(R u10 Z1315 10),(R u48 Z2351 48),Z3649,(R (R Z7129 u34 34) u98 98)⟩⟩,⟨⟨⟨Z300,(R (R Z7567 u21 21) u85 85),Z300,Z300⟩,(R u32 Z1579 32),Z2787,Z4073⟩,⟨⟨Z671,(R (R Z7735 u34 34) u98 98),Z671,Z671⟩,Z1984,Z3052,Z4509⟩,⟨Z1138,Z2226,Z3357,Z5269⟩,⟨Z1376,(R u48 Z2407 48),Z3719,Z7312⟩⟩,⟨⟨⟨(R u67 Z344 67),(R (R (R (R Z7633 u21 21) u34 34) u85 85) u98 98),(R u67 Z344 67),(R u67 Z344 67)⟩,(R u96 Z1645 96),(R Z2836 u115 115),Z4211⟩,⟨(R Z774 u80 80),Z2019,Z3114,Z4633⟩,⟨(R Z1197 u85 85),(R u112 Z2273 112),Z3465,(R (R Z6979 u21 21) u85 85)⟩,⟨Z1410,(R u112 Z2477 112),Z3774,(R (R Z7355 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z7444 u34 34) u98 98),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1498,(R (R Z2652 u50 50) u51 51),Z3869⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z7658 u21 21) u85 85),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R Z1839 u34 34),Z2962,Z4339⟩,⟨(R (R Z960 u3 3) u51 51),(R (R Z2107 u9 9) u57 57),Z3211,Z4731⟩,⟨(R (R Z1278 u9 9) u57 57),Z2330,Z3561,(R (R Z7110 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z7506 u21 21) u85 85),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1549 96),(R u49 Z2692 49),Z4033⟩,⟨⟨Z620,(R (R Z7682 u21 21) u85 85),Z620,Z620⟩,Z1911,Z3009,Z4409⟩,⟨Z1016,Z2189,Z3319,Z4940⟩,⟨Z1335,(R u112 Z2376 112),Z3663,(R (R Z7134 u34 34) u98 98)⟩⟩,⟨⟨⟨Z308,(R (R Z7574 u21 21) u85 85),Z308,Z308⟩,(R u96 Z1600 96),Z2807,Z4093⟩,⟨⟨Z706,(R (R Z7741 u34 34) u98 98),Z706,Z706⟩,Z1995,Z3081,Z4535⟩,⟨(R (R Z1146 u85 85) u118 118),Z2230,Z3385,Z5374⟩,⟨Z1390,(R u112 Z2430 112),Z3735,(R (R (R (R Z7333 u21 21) u34 34) u85 85) u98 98)⟩⟩,⟨⟨⟨Z383,(R (R Z7639 u21 21) u85 85),Z383,Z383⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2873,Z4225⟩,⟨(R u49 (R u1 Z850 1) 49),Z2027,Z3141,Z4649⟩,⟨Z1201,(R u112 Z2280 112),Z3495,Z7055⟩,⟨(R u32 Z1418 32),(R u49 Z2501 49),Z3800,Z7373⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),(R (R Z7450 u34 34) u98 98),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1511,Z2669,Z3883⟩,⟨⟨(R u67 Z555 67),(R (R Z7663 u21 21) u85 85),(R u67 Z555 67),(R u67 Z555 67)⟩,(R (R Z1867 u68 68) u98 98),(R (R Z2971 u50 50) u57 57),Z4361⟩,⟨(R u67 Z970 67),(R (R Z2131 u73 73) u97 97),(R Z3235 u64 64),Z4744⟩,⟨(R (R Z1301 u73 73) u81 81),Z2336,Z3614,(R (R Z7115 u21 21) u85 85)⟩⟩,⟨⟨⟨Z287,(R (R Z7511 u21 21) u85 85),Z287,Z287⟩,(R u96 Z1559 96),(R u113 Z2719 113),Z4047⟩,⟨⟨(R Z640 u9 9),(R (R Z7687 u21 21) u85 85),(R Z640 u9 9),(R Z640 u9 9)⟩,(R (R Z1922 u69 69) u97 97),(R (R Z3025 u51 51) u57 57),Z4419⟩,⟨Z1024,Z2209,Z3323,Z4971⟩,⟨Z1342,(R u112 Z2386 112),Z3684,Z7151⟩⟩,⟨⟨⟨Z315,Z7580,Z315,Z315⟩,(R u96 Z1604 96),Z2817,Z4109⟩,⟨⟨Z724,(R (R Z7748 u34 34) u98 98),Z724,Z724⟩,Z2004,(R Z3099 u128 128),Z4551⟩,⟨(R Z1170 u21 21),Z2239,Z3420,(R (R Z6934 u21 21) u85 85)⟩,⟨Z1399,(R u112 Z2434 112),Z3760,(R (R Z7337 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u80 80),(R (R (R (R Z7644 u21 21) u34 34) u85 85) u98 98),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,Z1765,(R u113 Z2921 113),Z4243⟩,⟨(R (R Z908 u2 2) u50 50),(R u48 Z2035 48),Z3153,Z4681⟩,⟨(R u96 Z1232 96),(R u112 Z2287 112),Z3501,Z7066⟩,⟨(R u96 Z1444 96),(R u113 Z2515 113),Z3842,(R (R Z7399 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),(R (R Z7489 u21 21) u85 85),(R u4 (R (R Z162 u2 2) u3 3) 4),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,Z1519,(R Z2676 u115 115),Z3983⟩,⟨⟨Z565,(R (R Z7667 u21 21) u85 85),Z565,Z565⟩,Z1885,Z2991,Z4387⟩,⟨Z990,Z2136,Z3250,Z4791⟩,⟨(R (R Z1306 u73 73) u81 81),Z2341,Z3642,Z7120⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z7524 u34 34) u98 98),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u32 Z1573 32),(R u54 Z2748 54),Z4057⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z7708,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1959,(R Z3047 u115 115),Z4489⟩,⟨(R Z1041 u68 68),Z2217,Z3327,Z5202⟩,⟨(R Z1359 u74 74),(R u112 Z2390 112),Z3701,(R (R Z7295 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z322 u3 3),(R (R Z7593 u34 34) u98 98),(R Z322 u3 3),(R Z322 u3 3)⟩,Z1624,Z2828,Z4177⟩,⟨⟨Z764,(R (R Z7763 u34 34) u98 98),Z764,Z764⟩,Z2014,(R Z3104 u128 128),Z4587⟩,⟨Z1192,(R u48 Z2247 48),Z3430,(R (R Z6971 u21 21) u85 85)⟩,⟨Z1404,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3767,(R (R Z7342 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),(R (R (R (R Z7649 u21 21) u34 34) u85 85) u98 98),(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,(R (R Z1789 u3 3) u51 51),(R u113 Z2930 113),Z4253⟩,⟨(R (R Z930 u66 66) u81 81),(R u112 Z2065 112),Z3157,Z4707⟩,⟨(R u96 Z1241 96),Z2314,Z3508,Z7087⟩,⟨(R u96 Z1452 96),(R u113 Z2557 113),Z3854,(R (R Z7425 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z7431 u21 21) u85 85),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1479,Z2648,Z3864⟩,⟨⟨Z519,(R (R Z7654 u21 21) u85 85),Z519,Z519⟩,(R (R Z1812 u97 97) u115 115),(R u113 Z2939 113),Z4311⟩,⟨Z936,(R u112 Z2074 112),(R Z3207 u128 128),Z4721⟩,⟨Z1250,Z2327,Z3555,(R (R Z7107 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z7503 u21 21) u85 85),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u96 Z1546 96),(R u54 (R u49 Z2682 49) 54),Z4009⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R Z7674 u21 21) u85 85),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z1899,Z2999,Z4403⟩,⟨(R u4 Z999 4),(R (R Z2186 u74 74) u98 98),(R Z3261 u128 128),Z4923⟩,⟨Z1316,(R u48 Z2359 48),Z3651,(R (R Z7130 u34 34) u98 98)⟩⟩,⟨⟨⟨Z302,(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),Z302,Z302⟩,(R u32 Z1580 32),Z2795,Z4075⟩,⟨⟨(R u10 Z676 10),(R (R Z7737 u34 34) u98 98),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1989,Z3054,Z4511⟩,⟨(R (R Z1143 u85 85) u118 118),Z2227,Z3359,Z5271⟩,⟨Z1380,(R u48 Z2408 48),Z3721,(R (R Z7320 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z7634 u21 21) u85 85),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1648 96),(R Z2838 u115 115),Z4215⟩,⟨(R Z775 u80 80),Z2020,Z3115,Z4639⟩,⟨(R Z1198 u85 85),(R u112 Z2274 112),Z3488,(R (R Z6980 u21 21) u85 85)⟩,⟨Z1411,(R u112 Z2478 112),Z3793,(R (R Z7358 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z7445 u34 34) u98 98),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1499,Z2665,Z3875⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z7659 u21 21) u85 85),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1850,Z2965,Z4341⟩,⟨(R (R Z962 u3 3) u51 51),(R (R Z2108 u9 9) u57 57),Z3222,Z4734⟩,⟨(R (R Z1279 u9 9) u57 57),Z2332,Z3572,(R (R Z7111 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z7508 u21 21) u85 85),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1556 96),(R u49 Z2693 49),Z4037⟩,⟨⟨Z627,(R (R Z7683 u21 21) u85 85),Z627,Z627⟩,(R Z1918 u97 97),Z3018,Z4411⟩,⟨Z1017,Z2203,Z3320,Z4944⟩,⟨Z1337,(R u112 Z2377 112),Z3665,(R (R Z7135 u34 34) u98 98)⟩⟩,⟨⟨⟨Z309,(R (R Z7576 u21 21) u85 85),Z309,Z309⟩,(R u96 Z1601 96),(R Z2810 u51 51),Z4097⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z7744 u34 34) u98 98),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,Z1996,Z3086,Z4541⟩,⟨Z1148,Z2231,Z3412,Z5543⟩,⟨Z1395,(R u112 Z2431 112),Z3739,(R (R Z7334 u21 21) u85 85)⟩⟩,⟨⟨⟨Z395,(R (R Z7641 u21 21) u85 85),Z395,Z395⟩,(R u49 (R u1 Z1675 1) 49),Z2876,Z4229⟩,⟨Z883,Z2028,Z3146,Z4657⟩,⟨(R u32 Z1203 32),(R u112 Z2281 112),Z3496,(R (R Z7056 u21 21) u85 85)⟩,⟨(R u32 Z1424 32),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3821,Z7376⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),(R (R Z7451 u34 34) u98 98),(R u4 Z159 4),(R u4 Z159 4)⟩,(R Z1516 u85 85),Z2671,Z3885⟩,⟨⟨(R u67 Z556 67),(R (R Z7664 u21 21) u85 85),(R u67 Z556 67),(R u67 Z556 67)⟩,(R (R Z1868 u68 68) u98 98),Z2986,Z4367⟩,⟨(R u67 Z979 67),(R (R Z2133 u73 73) u97 97),(R Z3236 u64 64),Z4768⟩,⟨(R Z1302 u81 81),Z2338,Z3617,(R (R Z7116 u21 21) u85 85)⟩⟩,⟨⟨⟨Z288,Z7514,Z288,Z288⟩,(R u96 Z1560 96),(R u113 Z2724 113),Z4049⟩,⟨⟨(R Z643 u9 9),(R (R Z7688 u34 34) u98 98),(R Z643 u9 9),(R Z643 u9 9)⟩,(R (R Z1923 u69 69) u97 97),Z3035,Z4457⟩,⟨Z1028,Z2211,Z3324,Z4978⟩,⟨Z1348,(R u112 Z2387 112),Z3686,Z7156⟩⟩,⟨⟨⟨Z316,Z7582,Z316,Z316⟩,(R u96 Z1605 96),Z2821,Z4113⟩,⟨⟨Z735,(R (R Z7752 u34 34) u98 98),Z735,Z735⟩,Z2006,(R Z3100 u128 128),Z4559⟩,⟨(R Z1172 u21 21),Z2240,Z3424,(R (R Z6947 u21 21) u85 85)⟩,⟨Z1400,(R u112 Z2435 112),Z3761,(R (R Z7339 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u10 Z475 10),(R (R (R (R Z7645 u21 21) u34 34) u85 85) u98 98),(R u10 Z475 10),(R u10 Z475 10)⟩,Z1770,(R u113 Z2924 113),Z4247⟩,⟨Z920,(R u48 Z2041 48),Z3154,Z4683⟩,⟨(R u96 Z1235 96),Z2295,Z3503,(R (R Z7070 u21 21) u85 85)⟩,⟨(R u96 Z1446 96),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3848,(R (R Z7411 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z7490,(R u4 (R (R Z163 u2 2) u3 3) 4),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,(R u32 Z1520 32),(R Z2677 u115 115),Z3985⟩,⟨⟨(R u10 (R u4 Z567 4) 10),(R (R Z7669 u21 21) u85 85),(R u10 (R u4 Z567 4) 10),(R u10 (R u4 Z567 4) 10)⟩,Z1887,Z2992,Z4389⟩,⟨(R u4 Z992 4),(R u10 Z2146 10),Z3255,Z4816⟩,⟨Z1307,Z2344,Z3644,Z7122⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z7528 u34 34) u98 98),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u32 Z1574 32),(R u54 Z2749 54),Z4061⟩,⟨⟨(R Z668 u69 69),Z7711,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1971 u98 98) u118 118),(R Z3049 u115 115),Z4501⟩,⟨Z1095,Z2218,Z3328,Z5224⟩,⟨Z1360,(R u48 Z2403 48),Z3703,(R (R Z7297 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R (R Z7594 u34 34) u98 98),(R Z323 u3 3),(R Z323 u3 3)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2833,Z4187⟩,⟨⟨(R Z771 u80 80),(R (R Z7767 u34 34) u98 98),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2015,Z3105,Z4605⟩,⟨Z1193,(R u48 Z2253 48),Z3445,(R (R (R (R Z6972 u21 21) u34 34) u85 85) u98 98)⟩,⟨Z1406,(R u112 Z2472 112),Z3769,(R (R Z7343 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R (R (R (R Z7650 u21 21) u34 34) u85 85) u98 98),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,(R (R Z1791 u3 3) u51 51),(R u113 Z2933 113),Z4285⟩,⟨(R Z931 u81 81),(R u112 Z2067 112),Z3158,Z4709⟩,⟨(R u96 Z1242 96),Z2315,Z3536,Z7089⟩,⟨(R u96 Z1456 96),(R (R Z2574 u98 98) u118 118),Z3855,(R (R Z7426 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z7432 u21 21) u85 85),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1485,(R (R Z2650 u50 50) u51 51),Z3866⟩,⟨⟨Z522,(R (R Z7656 u21 21) u85 85),Z522,Z522⟩,Z1818,Z2946,Z4315⟩,⟨Z941,(R u112 Z2076 112),(R (R Z3208 u118 118) u128 128),Z4725⟩,⟨Z1254,Z2328,Z3559,(R (R (R (R Z7108 u21 21) u34 34) u85 85) u98 98)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7504 u21 21) u85 85),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 Z1547 96),(R u54 (R u49 Z2686 49) 54),Z4017⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z7675 u21 21) u85 85),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,Z1900,Z3005,Z4405⟩,⟨(R u4 Z1005 4),(R (R Z2187 u74 74) u98 98),(R Z3262 u128 128),Z4929⟩,⟨(R u10 Z1317 10),(R u48 Z2362 48),Z3654,(R (R Z7131 u34 34) u98 98)⟩⟩,⟨⟨⟨Z303,(R (R Z7570 u21 21) u85 85),Z303,Z303⟩,(R u32 Z1581 32),Z2796,Z4081⟩,⟨⟨(R Z695 u16 16),(R (R Z7738 u34 34) u98 98),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1990,(R Z3077 u64 64),Z4523⟩,⟨(R (R Z1144 u85 85) u118 118),Z2228,Z3361,Z5330⟩,⟨Z1382,(R u112 Z2428 112),Z3724,(R (R Z7322 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u4 Z354 4),(R (R Z7635 u21 21) u85 85),(R u4 Z354 4),(R u4 Z354 4)⟩,(R u96 Z1649 96),(R Z2839 u115 115),Z4221⟩,⟨(R u49 (R u1 Z840 1) 49),Z2025,(R Z3127 u57 57),Z4645⟩,⟨Z1199,(R u112 Z2275 112),Z3489,Z7015⟩,⟨Z1412,(R u112 Z2481 112),Z3794,(R (R Z7359 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z7446 u34 34) u98 98),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1504,Z2666,Z3880⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7660 u21 21) u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1852,(R (R Z2968 u50 50) u57 57),Z4353⟩,⟨Z967,(R (R Z2109 u9 9) u57 57),Z3223,Z4737⟩,⟨(R (R Z1280 u9 9) u57 57),Z2334,Z3589,(R (R Z7112 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z218 u21 21),(R (R Z7509 u21 21) u85 85),(R Z218 u21 21),(R Z218 u21 21)⟩,(R u96 Z1557 96),(R u49 Z2698 49),Z4041⟩,⟨⟨Z628,(R (R Z7684 u21 21) u85 85),Z628,Z628⟩,(R (R Z1919 u69 69) u97 97),(R (R Z3021 u51 51) u57 57),Z4415⟩,⟨Z1019,Z2204,Z3321,Z4946⟩,⟨Z1338,(R u112 Z2378 112),Z3670,(R (R Z7136 u34 34) u98 98)⟩⟩,⟨⟨⟨Z310,(R (R Z7577 u21 21) u85 85),Z310,Z310⟩,(R u96 Z1602 96),(R Z2813 u51 51),Z4101⟩,⟨⟨(R Z721 u80 80),(R (R Z7746 u34 34) u98 98),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1998,Z3087,Z4543⟩,⟨Z1167,Z2237,Z3417,(R (R Z6889 u21 21) u85 85)⟩,⟨Z1397,(R u112 Z2432 112),Z3756,(R (R Z7335 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z403 u80 80),(R (R Z7642 u21 21) u85 85),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z2890 u118 118) u128 128),Z4231⟩,⟨(R (R Z906 u2 2) u50 50),Z2029,Z3147,Z4661⟩,⟨(R u32 Z1212 32),(R u112 Z2285 112),Z3498,(R (R Z7058 u34 34) u98 98)⟩,⟨(R u32 Z1432 32),(R u113 Z2507 113),Z3823,Z7381⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),(R (R Z7452 u34 34) u98 98),(R u4 Z160 4),(R u4 Z160 4)⟩,(R Z1517 u85 85),Z2674,Z3973⟩,⟨⟨Z557,(R (R Z7665 u21 21) u85 85),Z557,Z557⟩,(R Z1869 u68 68),Z2987,Z4379⟩,⟨(R (R Z984 u81 81) u115 115),(R (R Z2134 u73 73) u97 97),Z3248,Z4774⟩,⟨(R (R Z1304 u73 73) u81 81),Z2339,Z3619,(R (R Z7117 u21 21) u85 85)⟩⟩,⟨⟨⟨Z289,Z7516,Z289,Z289⟩,(R u96 Z1561 96),(R u54 Z2738 54),Z4053⟩,⟨⟨(R Z644 u9 9),(R (R Z7693 u34 34) u98 98),(R Z644 u9 9),(R Z644 u9 9)⟩,(R u54 Z1934 54),Z3044,Z4471⟩,⟨Z1030,Z2212,Z3325,Z5014⟩,⟨Z1351,(R u112 Z2388 112),Z3697,Z7162⟩⟩,⟨⟨⟨Z320,(R (R Z7588 u34 34) u98 98),Z320,Z320⟩,(R u96 Z1607 96),Z2822,Z4117⟩,⟨⟨(R Z748 u16 16),(R (R Z7753 u34 34) u98 98),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2007,(R Z3101 u128 128),Z4561⟩,⟨Z1180,Z2241,Z3427,Z6951⟩,⟨Z1401,(R u112 Z2436 112),Z3763,(R (R Z7340 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u10 Z478 10),(R (R (R (R Z7646 u21 21) u34 34) u85 85) u98 98),(R u10 Z478 10),(R u10 Z478 10)⟩,(R Z1787 u3 3),(R u113 Z2927 113),Z4249⟩,⟨Z924,(R u112 Z2058 112),Z3155,Z4689⟩,⟨(R u96 Z1236 96),Z2312,Z3505,(R (R Z7083 u21 21) u85 85)⟩,⟨(R u96 Z1450 96),(R u113 Z2550 113),Z3849,(R (R Z7413 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z7493,(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,(R u32 Z1521 32),(R Z2678 u115 115),Z3989⟩,⟨⟨(R u4 Z573 4),(R (R Z7670 u21 21) u85 85),(R u4 Z573 4),(R u4 Z573 4)⟩,Z1891,Z2993,Z4391⟩,⟨Z993,Z2165,(R Z3258 u128 128),Z4860⟩,⟨Z1311,Z2345,Z3645,Z7124⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z7542,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1576 32),(R u54 Z2750 54),Z4067⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7733 u34 34) u98 98),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R (R Z1976 u98 98) u118 118),(R Z3050 u115 115),Z4503⟩,⟨(R u54 Z1114 54),Z2223,Z3351,Z5225⟩,⟨Z1374,(R u48 Z2404 48),Z3704,Z7305⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z7595 u34 34) u98 98),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1643 96),(R Z2834 u115 115),Z4197⟩,⟨⟨(R Z772 u80 80),Z7814,(R Z772 u80 80),(R Z772 u80 80)⟩,Z2016,Z3108,Z4613⟩,⟨(R Z1195 u85 85),(R u48 Z2260 48),Z3446,(R (R Z6973 u21 21) u85 85)⟩,⟨Z1407,(R u112 Z2473 112),Z3771,(R (R Z7353 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R (R (R (R Z7651 u21 21) u34 34) u85 85) u98 98),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,Z1796,(R u113 Z2934 113),Z4297⟩,⟨(R (R Z932 u66 66) u81 81),(R u112 Z2070 112),(R u54 Z3163 54),Z4713⟩,⟨(R u96 Z1244 96),Z2316,Z3540,(R (R Z7095 u21 21) u85 85)⟩,⟨(R u96 Z1457 96),Z2628,Z3856,(R (R Z7427 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z7433 u21 21) u85 85),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R Z1490 u21 21),(R (R Z2651 u50 50) u51 51),Z3868⟩,⟨⟨Z531,(R (R Z7657 u21 21) u85 85),Z531,Z531⟩,(R u4 Z1828 4),Z2958,Z4333⟩,⟨(R (R Z959 u3 3) u51 51),Z2083,(R (R Z3210 u118 118) u128 128),Z4727⟩,⟨Z1255,Z2329,Z3560,(R (R Z7109 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z7505 u21 21) u85 85),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1548 96),(R u54 (R u49 Z2687 49) 54),Z4019⟩,⟨⟨Z618,(R (R Z7676 u21 21) u85 85),Z618,Z618⟩,Z1905,Z3006,Z4407⟩,⟨Z1011,(R (R Z2188 u74 74) u98 98),Z3317,Z4938⟩,⟨(R u10 Z1327 10),(R u112 Z2375 112),Z3656,(R (R Z7133 u34 34) u98 98)⟩⟩,⟨⟨⟨Z304,(R (R Z7571 u21 21) u85 85),Z304,Z304⟩,(R u96 Z1599 96),Z2797,Z4091⟩,⟨⟨Z705,(R (R Z7740 u34 34) u98 98),Z705,Z705⟩,Z1993,Z3080,Z4531⟩,⟨(R (R Z1145 u85 85) u118 118),Z2229,Z3384,Z5357⟩,⟨Z1388,(R u112 Z2429 112),Z3733,Z7324⟩⟩,⟨⟨⟨Z382,(R (R Z7637 u21 21) u85 85),Z382,Z382⟩,(R u96 Z1652 96),(R u54 Z2841 54),Z4223⟩,⟨(R u49 (R u1 Z846 1) 49),Z2026,(R Z3131 u57 57),Z4647⟩,⟨(R Z1200 u85 85),(R u112 Z2279 112),Z3493,Z7054⟩,⟨Z1413,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3799,(R (R Z7360 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),(R (R Z7449 u34 34) u98 98),(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,Z1505,Z2667,Z3881⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7661 u21 21) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R Z1866 u68 68) u98 98),(R (R Z2970 u50 50) u57 57),Z4357⟩,⟨(R u67 Z968 67),Z2110,(R Z3234 u64 64),Z4743⟩,⟨Z1281,Z2335,Z3613,(R (R Z7114 u21 21) u85 85)⟩⟩,⟨⟨⟨Z247,(R (R Z7510 u21 21) u85 85),Z247,Z247⟩,(R u96 Z1558 96),(R u113 Z2718 113),Z4045⟩,⟨⟨Z632,(R (R Z7685 u21 21) u85 85),Z632,Z632⟩,(R (R Z1920 u69 69) u97 97),(R (R Z3023 u51 51) u57 57),Z4417⟩,⟨Z1022,Z2205,Z3322,Z4969⟩,⟨Z1340,(R u112 Z2385 112),Z3683,Z7148⟩⟩,⟨⟨⟨Z314,(R (R Z7578 u34 34) u98 98),Z314,Z314⟩,(R u96 Z1603 96),Z2816,Z4105⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z7747 u34 34) u98 98),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z2003,Z3093,Z4547⟩,⟨(R Z1169 u21 21),Z2238,Z3418,(R (R Z6920 u21 21) u85 85)⟩,⟨Z1398,(R u112 Z2433 112),Z3759,(R (R Z7336 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u80 80),(R (R (R (R Z7643 u21 21) u34 34) u85 85) u98 98),(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2892 u118 118) u128 128),Z4239⟩,⟨(R (R Z907 u2 2) u50 50),Z2030,Z3152,Z4665⟩,⟨(R u96 Z1229 96),(R u112 Z2286 112),Z3500,Z7062⟩,⟨(R u96 Z1440 96),(R u113 Z2508 113),Z3830,Z7394⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z7472,(R u4 Z161 4),(R u4 Z161 4)⟩,(R Z1518 u85 85),(R Z2675 u115 115),Z3981⟩,⟨⟨(R Z561 u73 73),(R (R Z7666 u21 21) u85 85),(R Z561 u73 73),(R Z561 u73 73)⟩,Z1871,Z2988,Z4383⟩,⟨Z989,(R (R Z2135 u73 73) u97 97),Z3249,Z4785⟩,⟨(R (R Z1305 u73 73) u81 81),Z2340,Z3620,(R (R Z7118 u34 34) u98 98)⟩⟩,⟨⟨⟨Z293,(R (R Z7522 u34 34) u98 98),Z293,Z293⟩,Z1572,(R u54 Z2743 54),Z4055⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z7695 u34 34) u98 98),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1954,(R Z3046 u115 115),Z4485⟩,⟨(R Z1040 u68 68),Z2215,Z3326,Z5196⟩,⟨(R Z1356 u74 74),(R u112 Z2389 112),Z3699,Z7169⟩⟩,⟨⟨⟨(R Z321 u3 3),(R (R Z7590 u34 34) u98 98),(R Z321 u3 3),(R Z321 u3 3)⟩,(R u96 Z1608 96),Z2827,Z4159⟩,⟨⟨Z761,(R (R Z7757 u34 34) u98 98),Z761,Z761⟩,Z2009,(R Z3103 u128 128),Z4577⟩,⟨Z1181,Z2242,Z3428,Z6963⟩,⟨Z1402,(R u112 Z2437 112),Z3765,(R (R Z7341 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),(R (R (R (R Z7648 u21 21) u34 34) u85 85) u98 98),(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,(R (R Z1788 u3 3) u51 51),(R u113 Z2928 113),Z4251⟩,⟨Z927,(R u112 Z2064 112),Z3156,Z4691⟩,⟨(R u96 Z1238 96),Z2313,Z3506,Z7084⟩,⟨(R u96 Z1451 96),(R u113 Z2552 113),Z3852,(R (R (R (R Z7424 u21 21) u34 34) u85 85) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),(R (R Z7501 u21 21) u85 85),(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,(R u32 Z1533 32),(R Z2679 u115 115),Z3993⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),(R (R Z7671 u21 21) u85 85),(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,Z1896,Z2994,Z4395⟩,⟨(R u4 Z995 4),Z2168,(R Z3259 u128 128),Z4861⟩,⟨Z1314,(R u48 Z2349 48),Z3647,(R (R Z7128 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z7561,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1578 32),(R u54 Z2754 54),Z4069⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7734 u34 34) u98 98),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1977,(R Z3051 u115 115),Z4507⟩,⟨Z1133,Z2225,Z3352,Z5234⟩,⟨Z1375,(R u48 Z2406 48),Z3706,(R (R Z7308 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u67 Z333 67),Z7611,(R u67 Z333 67),(R u67 Z333 67)⟩,(R u96 Z1644 96),(R Z2835 u115 115),Z4199⟩,⟨⟨(R Z773 u80 80),Z7851,(R Z773 u80 80),(R Z773 u80 80)⟩,Z2018,Z3109,Z4627⟩,⟨(R Z1196 u85 85),(R u112 Z2269 112),Z3451,(R (R Z6974 u21 21) u85 85)⟩,⟨Z1409,(R u112 Z2474 112),Z3773,(R (R Z7354 u34 34) u98 98)⟩⟩,⟨⟨⟨Z512,(R (R Z7652 u21 21) u85 85),Z512,Z512⟩,(R u67 Z1798 67),(R u113 Z2936 113),Z4301⟩,⟨(R (R Z933 u66 66) u81 81),(R u112 Z2071 112),(R (R Z3205 u118 118) u128 128),Z4717⟩,⟨(R u96 Z1245 96),Z2319,Z3542,Z7099⟩,⟨(R u96 Z1458 96),Z2645,Z3857,(R (R Z7428 u21 21) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16549 ok16549)
