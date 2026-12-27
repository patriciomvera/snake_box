import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s42318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926621024313) (lf 8560027918612425900046) (lf 57349)) (node (lf 11342766215) (lf 3383707) (lf 11342766215) (lf 11342766215)) (node (lf 4362592315) (lf 9372080982320913285148) (lf 4362592315) (lf 4362592315)) (node (lf 8265136760400524181660) (lf 12013699092) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 40134926082057) (lf 141304358887647) (lf 8781442893991406600212) (lf 40134926082057)) (node (lf 11879686285) (lf 1144021519413788718) (lf 11879686285) (lf 11879686285)) (node (lf 8486466157489704943750) (lf 1035920280788975656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909316706469) (lf 1153049059969204328) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7822230220957683957892) (lf 3424537) (lf 130855037943876) (lf 7822230220957683957892)) (node (lf 864788446912544936) (lf 139651063988336) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15906611405) (lf 1035923579323858990) (lf 15906611405) (lf 15906611405)) (node (lf 136904835899561) (lf 8117450172732132589576) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 121508719730829) (lf 3490133) (lf 8560181066288524214332) (lf 121508719730829)) (node (lf 16711688377) (lf 8412499009715336232988) (lf 16711688377) (lf 16711688377)) (node (lf 122609976533143) (lf 9371981942711529554020) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144045712696787118) (lf 8560081960708442816524) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 1335431) (lf 8389615675) (lf 8117450176030667472910) (lf 1335431)) (node (lf 89464347826474012186542088) (lf 1144021517937393688) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1581121) (lf 900806794409476126) (lf 1581121) (lf 1581121)) (node (lf 123710025195735) (lf 13289021510) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1155085) (lf 70927023743041) (lf 103364428267546) (lf 1155085)) (node (lf 130303739076749) (lf 1135014320964337722) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512009) (lf 9150422824656682041388) (lf 13490512009) (lf 13490512009)) (node (lf 9003074085041038983332) (lf 5460875831733246869512) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1261038683667218452) (lf 3522857) (lf 140752387571806) (lf 1261038683667218452)) (node (lf 93091568025198314593337364) (lf 7379562404179991855128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13893165199) (lf 9150620990736868098106) (lf 13893165199) (lf 13893165199)) (node (lf 16846282987) (lf 8707908112678497615880) (lf 16846282987) (lf 16846282987))) (node (node (lf 122608365592731) (lf 3318163) (lf 8781695121958818873412) (lf 122608365592731)) (node (lf 9224227824150620029082) (lf 8486340029205837201436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711950537) (lf 806225706286743560) (lf 16711950537) (lf 16711950537)) (node (lf 958563) (lf 8560181039900245147660) (lf 958563) (lf 958563)))) (node (node (node (lf 4630814725) (lf 70926889361469) (lf 8560289127390813863950) (lf 4630814725)) (node (lf 128105521225897) (lf 878307491057238046) (lf 128105521225897) (lf 128105521225897)) (node (lf 565315) (lf 9371720700947792756776) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 17181892736) (lf 1843297) (lf 1843297))) (node (node (lf 113261375774854) (lf 141304359002305) (lf 96768029491236) (lf 113261375774854)) (node (lf 131403519221903) (lf 1117002671837872200) (lf 131403519221903) (lf 131403519221903)) (node (lf 647235) (lf 7896161321232462676012) (lf 647235) (lf 647235)) (node (lf 9076870068535266164902) (lf 7231790284410349322248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 85232590957988797898440714) (lf 3391803) (lf 8781532974780047196196) (lf 85232590957988797898440714)) (node (lf 319511) (lf 9297870667660967264284) (lf 319511) (lf 319511)) (node (lf 14698602707) (lf 9372081002112122585152) (lf 14698602707) (lf 14698602707)) (node (lf 110016824881924623630434348) (lf 8559955859918876213260) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 29140078338083) (lf 3309933) (lf 9445777922907221852254) (lf 29140078338083)) (node (lf 33538661785629) (lf 9150485866255372320796) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846135515) (lf 806222408020246540) (lf 16846135515) (lf 16846135515)) (node (lf 1728691) (lf 6051198666989325418510) (lf 1728691) (lf 1728691)))) (node (node (node (lf 4764917767) (lf 141304224522429) (lf 107762072190996) (lf 4764917767)) (node (lf 128655344124076) (lf 878300894926897196) (lf 128655344124076) (lf 128655344124076)) (node (lf 7822338331541218279556) (lf 900812291967615016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 1044942877702815812) (lf 15772475619) (lf 15772475619))) (node (node (lf 46732801155093) (lf 3383707) (lf 129754184122416) (lf 46732801155093)) (node (lf 7583703087) (lf 123158389456992) (lf 7583703087) (lf 7583703087)) (node (lf 1925339) (lf 9150620983040286703660) (lf 1925339) (lf 1925339)) (node (lf 66527500738633) (lf 130851011411976) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 33537051025421) (lf 3342661) (lf 9445615768031868780592) (lf 33537051025421)) (node (lf 9076653869361316282518) (lf 6641602571436743295004) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832803989) (lf 8412724220483030745172) (lf 14832803989) (lf 14832803989)) (node (lf 69826572574823) (lf 120955675049996) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 125905424130181) (lf 3252619) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115557138605) (lf 9298167905236374257692) (lf 106115557138605) (lf 106115557138605)) (node (lf 68725718556701) (lf 1062947927746248716) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114357) (lf 90169483231246) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 155655) (lf 13872496543863466164280) (lf 7231916388498450808846) (lf 155655)) (node (lf 11745419399) (lf 3506559) (lf 11745419399) (lf 11745419399)) (node (lf 8523341883) (lf 7379472335485979164702) (lf 8523341883) (lf 8523341883)) (node (lf 9298167940976408625308) (lf 1071955127537877012) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 92919001325701) (lf 9445881521099733975230) (lf 7305793440084505690132) (lf 92919001325701)) (node (lf 15906218149) (lf 1008913530995081268) (lf 15906218149) (lf 15906218149)) (node (lf 57729259986953) (lf 1116985074618597416) (lf 57729259986953) (lf 57729259986953)) (node (lf 134705812644037) (lf 76974940848136) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5838725143) (lf 3244315) (lf 127556637229126) (lf 5838725143)) (node (lf 105564995944616) (lf 6198808653873847435288) (lf 105564995944616) (lf 105564995944616)) (node (lf 6375989319) (lf 8486511179185817124916) (lf 6375989319) (lf 6375989319)) (node (lf 1117020816129425576) (lf 9445615746041636225032) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 990895282651873420) (lf 3424599) (lf 8560181070686570725444) (lf 990895282651873420)) (node (lf 1531963) (lf 9297942725255005323292) (lf 1531963) (lf 1531963)) (node (lf 15101255881) (lf 9298276031209849946212) (lf 15101255881) (lf 15101255881)) (node (lf 70926084202605) (lf 7305757406889440149516) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 1597603) (lf 16980599003) (lf 8781532962685419290638) (lf 1597603)) (node (lf 92919941079177) (lf 878304192388087836) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691421873) (lf 9298194927933650157598) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025162911) (lf 16577691740) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 94568470126724) (lf 70926889590849) (lf 122056126218266) (lf 94568470126724)) (node (lf 61026184060943) (lf 963877535526600768) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490495625) (lf 864785693971841068) (lf 13490495625) (lf 13490495625)) (node (lf 108203214782563847118798886) (lf 6493893499862860808200) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10268893333) (lf 3457327) (lf 130857722298476) (lf 10268893333)) (node (lf 101716973625493) (lf 1143997876692451352) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101190345) (lf 9298059838636526469184) (lf 15101190345) (lf 15101190345)) (node (lf 1941613) (lf 5460875833932270125068) (lf 1941613) (lf 1941613))) (node (node (lf 999886538786652302) (lf 3375461) (lf 8707854103567829532742) (lf 999886538786652302)) (node (lf 35738222026781) (lf 9371783744745506291740) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117015867253227720) (lf 16577003528) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2007267) (lf 8707854071681992327180) (lf 2007267) (lf 2007267)))) (node (node (node (lf 13221568645) (lf 114852675792889672658288700) (lf 8707908115977032499214) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 1116999920575774750) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1614019) (lf 8412526037910170271784) (lf 1614019) (lf 1614019)) (node (lf 15101321437) (lf 1062947929356861476) (lf 15101321437) (lf 15101321437))) (node (node (lf 3288457229) (lf 141304224751809) (lf 120957285662756) (lf 3288457229)) (node (lf 16040583343) (lf 1008922877850550356) (lf 16040583343) (lf 16040583343)) (node (lf 876611) (lf 9371900847131911159852) (lf 876611) (lf 876611)) (node (lf 66527500755045) (lf 9445399573259522048008) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 120409073885339) (lf 3277117) (lf 8781650068370359042084) (lf 120409073885339)) (node (lf 1515687) (lf 6862945485923151052828) (lf 1515687) (lf 1515687)) (node (lf 1744981) (lf 1026930673720262728) (lf 1744981) (lf 1744981)) (node (lf 139104127639725) (lf 6936669403027247153164) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 55528894341157) (lf 3244399) (lf 55528894341157) (lf 55528894341157)) (node (lf 95509714830349899919687708) (lf 954848890426392604) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 14967070875) (lf 16577036300) (lf 14967070875) (lf 14967070875)) (node (lf 8121131109) (lf 7305577264003856629774) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 11208302727) (lf 139104127525053) (lf 127553281785876) (lf 11208302727)) (node (lf 33538393350181) (lf 107213927350316) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 8412670153098246389800) (lf 1630279) (lf 1630279)) (node (lf 57731139264581) (lf 1112519962998456388) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 83418980840616371656237060) (lf 3195149) (lf 108864268189756) (lf 83418980840616371656237060)) (node (lf 4362477613) (lf 1035953271707844708) (lf 4362477613) (lf 4362477613)) (node (lf 7315497029) (lf 1144008871808729132) (lf 7315497029) (lf 7315497029)) (node (lf 66528037642281) (lf 8191093033839028895752) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 51129237020685) (lf 3293511) (lf 8560280138883256778800) (lf 51129237020685)) (node (lf 3825639449) (lf 7822194192156302082076) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206549) (lf 1026943867859796064) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826438291503) (lf 130851279847436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6641602578041397330052) (lf 3449251) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472877) (lf 9150611967044938924060) (lf 139101174472877) (lf 139101174472877)) (node (lf 105181121531399715726917660) (lf 1153057303689166860) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16443547861) (lf 108861181181966) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 548883) (lf 17249018089) (lf 8707655914397899292686) (lf 548883)) (node (lf 1384489) (lf 878287699444989976) (lf 1384489) (lf 1384489)) (node (lf 12953575583) (lf 8412490003615593103390) (lf 12953575583) (lf 12953575583)) (node (lf 53332690001951) (lf 12013830180) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 900803497552822404) (lf 70927023841401) (lf 8781532965983954173972) (lf 900803497552822404)) (node (lf 103915728511141) (lf 1135014320561684532) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512069) (lf 9297942734051098345516) (lf 13490512069) (lf 13490512069)) (node (lf 134706081079461) (lf 7231754255613330292744) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 14429659287) (lf 3195173) (lf 122060555403356) (lf 14429659287)) (node (lf 1482931) (lf 702645112269930520) (lf 1482931) (lf 1482931)) (node (lf 6375989263) (lf 9371981916323250487348) (lf 6375989263) (lf 6375989263)) (node (lf 1117020815994978472) (lf 8191345235418162102280) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 17044242358287) (lf 3195229) (lf 8191345268403510935620) (lf 17044242358287)) (node (lf 11585104751532957909018) (lf 7379508363183486566428) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14430052505) (lf 1144040757645934694) (lf 14430052505) (lf 14430052505)) (node (lf 70926084202545) (lf 8117450174931155845132) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 1409359877) (lf 17114816699) (lf 8560181040999756775438) (lf 1409359877)) (node (lf 128104447402121) (lf 1008913529384468508) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197728433) (lf 6641602578033813061672) (lf 141300197728433) (lf 141300197728433)) (node (lf 140202699612319) (lf 16577790056) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 918828892453707908) (lf 70926621089889) (lf 140747824168986) (lf 918828892453707908)) (node (lf 11879702695) (lf 107215269527616) (lf 11879702695) (lf 11879702695)) (node (lf 1908937) (lf 7822320301741961707564) (lf 1908937) (lf 1908937)) (node (lf 131407277777095) (lf 8117206978352254140424) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12416393365) (lf 3506485) (lf 7231916400593078714404) (lf 12416393365)) (node (lf 134702859460757) (lf 6862900449926877265948) (lf 134702859460757) (lf 134702859460757)) (node (lf 13826097352) (lf 9298167925027583557696) (lf 13826097352) (lf 13826097352)) (node (lf 68726792478765) (lf 8707502790911056789516) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1335331) (lf 3359079) (lf 9445795924111591833670) (lf 1335331)) (node (lf 68723570860085) (lf 8412580074508629049372) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867253129368) (lf 990890333439754248) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2023651) (lf 9445732841830971326476) (lf 2023651) (lf 2023651)))) (node (node (node (lf 11074183301) (lf 141304224768189) (lf 84672327663636) (lf 11074183301)) (node (lf 8560118009301034107016) (lf 954870334661230632) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1613893) (lf 9150422822457658785832) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 1112510066051481648) (lf 1843421) (lf 1843421))) (node (node (lf 10134659219) (lf 1157564759124410560) (lf 130852890460196) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 1117009268907638868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679555) (lf 9371909854331165917228) (lf 1679555) (lf 1679555)) (node (lf 62129454243913) (lf 96766150443016) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 981871590655615122) (lf 3408193) (lf 7231970450385677025328) (lf 981871590655615122)) (node (lf 1466535) (lf 8264898035527627112476) (lf 1466535) (lf 1466535)) (node (lf 12544308434414017740820) (lf 1035937872975020104) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1135037413930598572) (lf 8191048000041778364428) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88255274414894044026257412) (lf 3342703) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557187757) (lf 8265105201110486532124) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810525) (lf 891811141905858572) (lf 1810525) (lf 1810525)) (node (lf 8389566549) (lf 8781316789903305113614) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 13355835527) (lf 9445872513899808129212) (lf 6493992585651732906004) (lf 13355835527)) (node (lf 59927477755949) (lf 878300895061114926) (lf 59927477755949) (lf 59927477755949)) (node (lf 98531217785703672605851654) (lf 1008898683024703528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162274341) (lf 1062958375723958342) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 99516339658901) (lf 3326221) (lf 129754989428796) (lf 99516339658901)) (node (lf 62126769446953) (lf 1144039658134208579) (lf 62126769446953) (lf 62126769446953)) (node (lf 7315496973) (lf 9298023799943902789678) (lf 7315496973) (lf 7315496973)) (node (lf 108807751488355205353373736) (lf 7305703361494888349704) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 103914386186389) (lf 3162443) (lf 8707863098672456384560) (lf 103914386186389)) (node (lf 3825541145) (lf 774704905331245084) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856248672278) (lf 1135030259722092640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 110621361578709332299202606) (lf 7231862344203410636812) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 8412526040113556504708) (lf 3219847) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971869) (lf 9150620974244193681436) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053766869) (lf 1112485874513608718) (lf 139103053766869) (lf 139103053766869)) (node (lf 1040503) (lf 129751902421006) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 1204357) (lf 9445854497302812360888) (lf 8117414147233648443406) (lf 1204357)) (node (lf 57727112224777) (lf 1008913529116033048) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325179) (lf 9371720695450234617886) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424664186958) (lf 12617932860) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 900812294652502148) (lf 70927023808625) (lf 8781650059574266019860) (lf 900812294652502148)) (node (lf 130304812916909) (lf 1008913531397734458) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646791) (lf 7084387488397454164012) (lf 1646791) (lf 1646791)) (node (lf 9003074085041039229092) (lf 8559919828922833928200) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14429708439) (lf 3375401) (lf 140752253354076) (lf 14429708439)) (node (lf 1482805) (lf 8412471985918548705304) (lf 1482805) (lf 1482805)) (node (lf 1958095) (lf 8486529196882861523002) (lf 1958095) (lf 1958095)) (node (lf 15906726115) (lf 9445723832432693313544) (lf 15906726115) (lf 15906726115))) (node (node (lf 87421577519247) (lf 3342685) (lf 9445723865418042146884) (lf 87421577519247)) (node (lf 16845873339) (lf 7084387479601361141788) (lf 16845873339) (lf 16845873339)) (node (lf 15101239449) (lf 9372081032898448162936) (lf 15101239449) (lf 15101239449)) (node (lf 70926084153393) (lf 8781532961585907662860) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 2483134469) (lf 70926889607261) (lf 8191345238716696985614) (lf 2483134469)) (node (lf 101716168319113) (lf 1116999920441557020) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231151800) (lf 8486276985408123666472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9371954918371161194654) (lf 15973376110) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 81605370723245044522893318) (lf 116061638510497148659695712) (lf 8117414153830718210074) (lf 81605370723245044522893318)) (node (lf 97318524477583) (lf 954873085252239432) (lf 97318524477583) (lf 97318524477583)) (node (lf 647245) (lf 900814490990870572) (lf 647245) (lf 647245)) (node (lf 131407143297191) (lf 9445372551661757775880) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 32437673631771) (lf 3424567) (lf 7231970443788607258660) (lf 32437673631771)) (node (lf 9002857885867424759956) (lf 8412426952121298173980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 1135012667536048192) (lf 5839167571) (lf 5839167571)) (node (lf 68726792429613) (lf 6936642381429482881036) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 15235063971) (lf 3178861) (lf 8781713149551467921500) (lf 15235063971)) (node (lf 35738221977645) (lf 7896107269240841109532) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241869851) (lf 1112516660436992008) (lf 6241869851) (lf 6241869851)) (node (lf 2056403) (lf 8781713105571002810380) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1105927) (lf 141304224719085) (lf 9445426601454356086804) (lf 1105927)) (node (lf 12550791331) (lf 107213658914856) (lf 12550791331) (lf 12550791331)) (node (lf 97926681079912863791333380) (lf 9150449844055423057960) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 891820490371940420) (lf 1859683) (lf 1859683))) (node (node (lf 14161240211) (lf 3227907) (lf 108863462883376) (lf 14161240211)) (node (lf 3288719401) (lf 117660831318102) (lf 3288719401) (lf 3288719401)) (node (lf 1794255) (lf 8486529189186280128556) (lf 1794255) (lf 1794255)) (node (lf 57731273269289) (lf 120955406614536) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1286173) (lf 3195205) (lf 8191237171017337569328) (lf 1286173)) (node (lf 2023615) (lf 9150341751067296202780) (lf 2023615) (lf 2023615)) (node (lf 14295916693) (lf 1144024264971518024) (lf 14295916693) (lf 14295916693)) (node (lf 1135037413527748780) (lf 96766418878476) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 125906229436579) (lf 3359091) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021045) (lf 9371909845535072895004) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605853) (lf 999897532962947084) (lf 68725718605853) (lf 68725718605853)) (node (lf 7852433461) (lf 6936669404126758780942) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1122313) (lf 70927023726687) (lf 7305703368091958116372) (lf 1122313)) (node (lf 59926403915789) (lf 1026927929101942830) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466157489772093634) (lf 1026913081534218280) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108474425541) (lf 1112516666208354398) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 6641530511650192507012) (lf 3227925) (lf 120959433146436) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 1135033563021803622) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679501) (lf 1008901981559586862) (lf 1679501) (lf 1679501)) (node (lf 136904835915977) (lf 8707655911099364409352) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 121508719730843) (lf 3293515) (lf 8117450201319434911804) (lf 121508719730843)) (node (lf 12416622745) (lf 6862972507520915324956) (lf 12416622745) (lf 12416622745)) (node (lf 14430134423) (lf 9372081019704308629600) (lf 14430134423) (lf 14430134423)) (node (lf 140203773255855) (lf 9445471633052583362572) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6912548903) (lf 3441021) (lf 6912548903) (lf 6912548903)) (node (lf 9298023808194401632412) (lf 1134992876326748188) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123709890863261) (lf 1044933529370951694) (lf 123709890863261) (lf 123709890863261)) (node (lf 2089207) (lf 6936714440123032567822) (lf 2089207) (lf 2089207)))))) (node (node (node (node (node (lf 155653) (lf 13872528070710259515496) (lf 8707601871202370748430) (lf 155653)) (node (lf 15503532199) (lf 3408255) (lf 15503532199) (lf 15503532199)) (node (lf 4362592287) (lf 6346436652957855711262) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976811344028) (lf 16577101844) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 79791760605869319544422404) (lf 141304358887615) (lf 7231970434992514236436) (lf 79791760605869319544422404)) (node (lf 15906250925) (lf 878304193998700596) (lf 15906250925) (lf 15906250925)) (node (lf 1646665) (lf 9150620980841263448104) (lf 1646665) (lf 1646665)) (node (lf 134706081112293) (lf 1153057310265835630) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 7822230220957885309060) (lf 3473689) (lf 140750642741316) (lf 7822230220957885309060)) (node (lf 97318457409704) (lf 1135043458626453624) (lf 97318457409704) (lf 97318457409704)) (node (lf 14832738445) (lf 7084387492795500675124) (lf 14832738445) (lf 14832738445)) (node (lf 128108474212521) (lf 8191237149027105013768) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 846763051944411276) (lf 3539285) (lf 8560280145480326545468) (lf 846763051944411276)) (node (lf 12416524441) (lf 8486285986010308657180) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 1117018059967430756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144045712428351662) (lf 8707655913298387664908) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 1597575) (lf 8523833403) (lf 8191237152325639897102) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 878294296783290396) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 70922862567473) (lf 9298059819944828796958) (lf 70922862567473) (lf 70922862567473)) (node (lf 140202833862875) (lf 16577511494) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 3020136461) (lf 70927023611969) (lf 107762474844186) (lf 3020136461)) (node (lf 130304812884109) (lf 1144021520219095098) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595147913) (lf 9297996777246626889772) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 5682236760618164142088) (lf 1892455) (lf 1892455))) (node (node (lf 10330428896601853558792) (lf 3359023) (lf 129757942218856) (lf 10330428896601853558792)) (node (lf 93091568007182266614972436) (lf 9298185917435860516888) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16040845519) (lf 9298194943326812946490) (lf 16040845519) (lf 16040845519)) (node (lf 1958123) (lf 8781695088973470040072) (lf 1958123) (lf 1958123))) (node (node (lf 122606218043535) (lf 3342687) (lf 9445777908613570691140) (lf 122606218043535)) (node (lf 1548349) (lf 837755300114546716) (lf 1548349) (lf 1548349)) (node (lf 15101141145) (lf 9127223304) (lf 15101141145) (lf 15101141145)) (node (lf 111830139851395718072385586) (lf 9445624755439914237964) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 9463472261) (lf 68727329366109) (lf 8707863079980758712334) (lf 9463472261)) (node (lf 128104984289417) (lf 954870333990141982) (lf 128104984289417) (lf 128104984289417)) (node (lf 581699) (lf 7084333443002902364200) (lf 581699) (lf 581699)) (node (lf 70925010329693) (lf 882803944261713956) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 113261375897743) (lf 141304358969537) (lf 103365099356196) (lf 113261375897743)) (node (lf 11745419407) (lf 1135017070347386952) (lf 11745419407) (lf 11745419407)) (node (lf 745551) (lf 8265096202707324796972) (lf 745551) (lf 745551)) (node (lf 9076870067985174806694) (lf 7305577260705321746440) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 87421711769747) (lf 3440955) (lf 8117459195324550135844) (lf 87421711769747)) (node (lf 93696104730989123072213014) (lf 9371657643955939688476) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430134419) (lf 9298113886230101524552) (lf 14430134419) (lf 14430134419)) (node (lf 110016824868412175078228012) (lf 8781316788803793485836) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 29140078370853) (lf 3342701) (lf 8781713156148537688168) (lf 29140078370853)) (node (lf 68723570810925) (lf 9298059818845317169180) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853147) (lf 1112470481216372748) (lf 14832853147) (lf 14832853147)) (node (lf 9224480056518695862450) (lf 6493920524759159963662) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 4765048839) (lf 139104664527069) (lf 108861583835156) (lf 4765048839)) (node (lf 128655344107682) (lf 878307491996762156) (lf 128655344107682) (lf 128655344107682)) (node (lf 8412634141899923931268) (lf 9150485872852442087464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 1112516664463523908) (lf 15504007331) (lf 15504007331))) (node (node (lf 46732801187861) (lf 3178761) (lf 130853695766576) (lf 46732801187861)) (node (lf 35737416605737) (lf 1117015865977405536) (lf 35737416605737) (lf 35737416605737)) (node (lf 1053962173398220994) (lf 9298194935630231552044) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 66527500738601) (lf 140746616209416) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 51129237069837) (lf 3162439) (lf 8117459201921619902512) (lf 51129237069837)) (node (lf 1515577) (lf 6862963500321660567580) (lf 1515577) (lf 1515577)) (node (lf 16443416773) (lf 1026937270790029396) (lf 16443416773) (lf 16443416773)) (node (lf 62129856897071) (lf 122055186694156) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99517413499013) (lf 3375481) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557138589) (lf 9371954881531346681884) (lf 106115557138589) (lf 106115557138589)) (node (lf 105181121531399715726983244) (lf 1071955127001006092) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980549861) (lf 96766553096206) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 286727) (lf 13872528070710259417144) (lf 7305703364793423233038) (lf 286727)) (node (lf 15503581351) (lf 3178881) (lf 15503581351) (lf 15503581351)) (node (lf 8523341871) (lf 7822194193255813709854) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 12013748250) (lf 1826911) (lf 1826911))) (node (node (lf 110511187370117) (lf 9445881518900173848766) (lf 8117450179329202356244) (lf 110511187370117)) (node (lf 12684992653) (lf 1026927929504596020) (lf 12684992653) (lf 12684992653)) (node (lf 57729259970569) (lf 1134999473396514856) (lf 57729259970569) (lf 57729259970569)) (node (lf 134705812644005) (lf 6051162634893771505672) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10268893331) (lf 3277083) (lf 129755660517446) (lf 10268893331)) (node (lf 434227) (lf 7084252369413516525592) (lf 434227) (lf 434227)) (node (lf 7449731143) (lf 1008905280094470196) (lf 7449731143) (lf 7449731143)) (node (lf 1049465172316979368) (lf 8117459179931387346952) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 8117414155484147122316) (lf 3473751) (lf 8707755023276515573828) (lf 8117414155484147122316)) (node (lf 11584834534455804051482) (lf 9371729701549977747484) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711950551) (lf 9372063007504822370404) (lf 16711950551) (lf 16711950551)) (node (lf 62129856946225) (lf 8117414146134136815628) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 873787397950718084) (lf 16980598971) (lf 9445615749340171108366) (lf 873787397950718084)) (node (lf 128104447402149) (lf 878307490923020316) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744829) (lf 1134993975838375966) (lf 141300197744829) (lf 141300197744829)) (node (lf 140202833862863) (lf 14899634270) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 112160656171140) (lf 70926889525345) (lf 127553684439066) (lf 112160656171140)) (node (lf 11142112670088899641358) (lf 1008913531800387648) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15638012101) (lf 9150449846254446313516) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118569510) (lf 6936615357632695353352) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10268893321) (lf 3375413) (lf 140753327095916) (lf 10268893321)) (node (lf 134702591025317) (lf 6198817663272125448220) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101173961) (lf 9371846814931498893376) (lf 15101173961) (lf 15101173961)) (node (lf 62129722712165) (lf 78074720927756) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 999903581552459926) (lf 3391845) (lf 8781650087062056714310) (lf 999903581552459926)) (node (lf 68723839311931) (lf 7379562406379015110684) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008923978503880856) (lf 806234502379896840) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2007251) (lf 8781641047976964751372) (lf 2007251) (lf 2007251)))) (node (node (node (lf 10000375941) (lf 114852565098911132447113276) (lf 8781713106670514438158) (lf 10000375941)) (node (lf 8560081976655523119240) (lf 1135014319085289502) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630403) (lf 8412553059507934543912) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 1071955128611618852) (lf 1843423) (lf 1843423))) (node (node (lf 3288457225) (lf 141304224555201) (lf 122056797306916) (lf 3288457225)) (node (lf 16040452239) (lf 1026937276360065108) (lf 16040452239) (lf 16040452239)) (node (lf 876635) (lf 8265105209906579554348) (lf 876635) (lf 876635)) (node (lf 57731273498697) (lf 84671522357256) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 102815008776339) (lf 3309885) (lf 8707908128071660404772) (lf 102815008776339)) (node (lf 1515671) (lf 7084306414808068325404) (lf 1515671) (lf 1515671)) (node (lf 51132995510293) (lf 9150611991234194735176) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127590605) (lf 7231817308207136849932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88253503491431971867082756) (lf 3260783) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 95509714830349899919622172) (lf 9150539909450900865052) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 14698569883) (lf 1112492471449255948) (lf 14698569883) (lf 14698569883)) (node (lf 8121131093) (lf 8191020979543525720078) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 13355786375) (lf 9445872513900345131228) (lf 129752305074196) (lf 13355786375)) (node (lf 26941055082509) (lf 1116999921515298860) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687899719) (lf 9298113868637915480104) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930430971973) (lf 1153057307447263300) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 99516071190675) (lf 3244301) (lf 120958896275516) (lf 99516071190675)) (node (lf 62126769446957) (lf 125357412712548) (lf 62126769446957) (lf 62126769446957)) (node (lf 5167947789) (lf 9298276000423524368428) (lf 5167947789) (lf 5167947789)) (node (lf 62129453998121) (lf 8781388844198808289288) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 51131384569877) (lf 3342663) (lf 8707854091473201627184) (lf 51131384569877)) (node (lf 8120639541) (lf 8264916049926136627228) (lf 8120639541) (lf 8120639541)) (node (lf 9003002017000365523092) (lf 9298185957018279116896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 110621361578709332567834702) (lf 140746884644876) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8412526040113757855906) (lf 3473785) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139101174472861) (lf 9298185919634883772444) (lf 139101174472861) (lf 139101174472861)) (node (lf 105181121517887267174711324) (lf 1112470481350590478) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16443547829) (lf 120955809267726) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 548899) (lf 141303956185273) (lf 8781442890692871716878) (lf 548899)) (node (lf 26940786647049) (lf 878294296514854936) (lf 26940786647049) (lf 26940786647049)) (node (lf 17114341567) (lf 774706004842872862) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701855) (lf 16577232932) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 900812293645844612) (lf 70927023841393) (lf 8560280123490093989908) (lf 900812293645844612)) (node (lf 97318390243469) (lf 1144021519816441908) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 6862999537914772619308) (lf 13490512069) (lf 13490512069)) (node (lf 130307497435301) (lf 7305541231908302716936) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10671546515) (lf 3227941) (lf 127558113624156) (lf 10671546515)) (node (lf 1532083) (lf 9297861658262689251352) (lf 1532083) (lf 1532083)) (node (lf 7449731087) (lf 1135006070466281524) (lf 7449731087) (lf 7449731087)) (node (lf 1925227) (lf 8560280116893024223240) (lf 1925227) (lf 1925227))) (node (node (lf 52228882915351) (lf 3244381) (lf 8560280149878373056580) (lf 52228882915351)) (node (lf 12819341499) (lf 8412526031313100505116) (lf 12819341499) (lf 12819341499)) (node (lf 16711868569) (lf 1135043453861691504) (lf 16711868569) (lf 16711868569)) (node (lf 70926084186217) (lf 8191237151226128269324) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 2483101701) (lf 16846119099) (lf 8707754993589701623822) (lf 2483101701)) (node (lf 101716705222821) (lf 1026927927893983260) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197695665) (lf 6862963506918730334248) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202699579551) (lf 15839158380) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1171471) (lf 70926621089857) (lf 6936714446720102334490) (lf 1171471)) (node (lf 12819243183) (lf 1116999922857476160) (lf 12819243183) (lf 12819243183)) (node (lf 1646729) (lf 7896107278036934131756) (lf 1646729) (lf 1646729)) (node (lf 131407277777063) (lf 8190993954647226564616) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12416393353) (lf 3522869) (lf 8117360116132747804708) (lf 12416393353)) (node (lf 134702322458773) (lf 7379409283991684235292) (lf 134702322458773) (lf 134702322458773)) (node (lf 15034073292) (lf 9371954901322555981888) (lf 15034073292) (lf 15034073292)) (node (lf 68727060930661) (lf 5682263784414951669772) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2617548835) (lf 3424615) (lf 8707908158857985982556) (lf 2617548835)) (node (lf 33539064438813) (lf 8486367050803601473564) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117015867118911640) (lf 999897532694511624) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2023635) (lf 8707908114877520871436) (lf 2023635) (lf 2023635)))) (node (node (node (lf 13221666949) (lf 139105067180253) (lf 6936669407425293664276) (lf 13221666949)) (node (lf 12550791341) (lf 1008913530189774888) (lf 12550791341) (lf 12550791341)) (node (lf 55531042054213) (lf 9297996775047603634216) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821469) (lf 1112511165563125808) (lf 17248821469) (lf 17248821469))) (node (node (lf 10403094675) (lf 1157564759124213952) (lf 140748495257636) (lf 10403094675)) (node (lf 1450033) (lf 1135023667417153620) (lf 1450033) (lf 1450033)) (node (lf 1794253) (lf 1008900882047959084) (lf 1794253) (lf 1794253)) (node (lf 62129454243881) (lf 103363220307976) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 981886983952629915) (lf 3522881) (lf 8707709976285125509168) (lf 981886983952629915)) (node (lf 1466519) (lf 8412471988117571960860) (lf 1466519) (lf 1466519)) (node (lf 102762974726246480931749908) (lf 9150620998433449492552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1067481769849749676) (lf 8559982881516640485388) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 88255274414894044227608580) (lf 3441009) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557187741) (lf 963856089681149980) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057755) (lf 1112497969007476748) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389566517) (lf 9445399576558056931342) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13355901063) (lf 9335178535360133824700) (lf 7231862348601457147924) (lf 13355901063)) (node (lf 59926672416781) (lf 878307492130979886) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821735768159698950) (lf 9298167911833444024360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598382910851810972958756) (lf 1062970470351863900) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 99516071190661) (lf 3162383) (lf 130854501072956) (lf 99516071190661)) (node (lf 7583703081) (lf 1144039662764933220) (lf 7583703081) (lf 7583703081)) (node (lf 1679557) (lf 8412616113201252728878) (lf 1679557) (lf 1679557)) (node (lf 136904835916005) (lf 8117360100739585015816) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 121506572230805) (lf 3195211) (lf 8781650074967428808752) (lf 121506572230805)) (node (lf 8120639529) (lf 9150359765465805717532) (lf 8120639529) (lf 8120639529)) (node (lf 12618104419007622332438) (lf 1144037459111051360) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 131407411994799) (lf 8117306059743079727116) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8412526040113757855876) (lf 3375485) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905906333) (lf 9298194926834138529820) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103322218709) (lf 1112492471583473678) (lf 139103322218709) (lf 139103322218709)) (node (lf 974951) (lf 130851414065166) (lf 974951) (lf 974951))))) (node (node (node (node (lf 1335429) (lf 2056315) (lf 8560136005003482988558) (lf 1335429)) (node (lf 57727649128457) (lf 107212585173016) (lf 57727649128457) (lf 57727649128457)) (node (lf 12819226783) (lf 9297942726354516951070) (lf 12819226783) (lf 12819226783)) (node (lf 105784551419033653416149022) (lf 16577429564) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 106507) (lf 70927023808609) (lf 9445777882225291624468) (lf 106507)) (node (lf 130304007577741) (lf 1035935129162006586) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012103) (lf 7822257251347178405932) (lf 15638012103) (lf 15638012103)) (node (lf 8707908163813707907236) (lf 8707493781512778776584) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14429642887) (lf 3408169) (lf 127558247841886) (lf 14429642887)) (node (lf 31339638464533) (lf 7084324427007554584600) (lf 31339638464533) (lf 31339638464533)) (node (lf 1695887) (lf 9150611983537613340730) (lf 1695887) (lf 1695887)) (node (lf 16846266603) (lf 8560289124092278980616) (lf 16846266603) (lf 16846266603))) (node (node (lf 122606218076311) (lf 3162463) (lf 8560289157077627813956) (lf 122606218076311)) (node (lf 138001394393243) (lf 7379535384781250838556) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711852233) (lf 806221308240166920) (lf 16711852233) (lf 16711852233)) (node (lf 111225898279995991999184944) (lf 9445615748240659480588) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 4630618117) (lf 68727732019293) (lf 8560280120191559106574) (lf 4630618117)) (node (lf 128105521160357) (lf 1135014318951071772) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620231151792) (lf 774711502401011752) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9371954918371161129118) (lf 15972884590) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 96217938911367) (lf 116061638510497148122693696) (lf 8781496940485470027802) (lf 96217938911367)) (node (lf 131403519221927) (lf 1008916274136809539) (lf 131403519221927) (lf 131403519221927)) (node (lf 630851) (lf 9150485875051465343020) (lf 630851) (lf 630851)) (node (lf 9076870068535266394310) (lf 81372987424776) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 50031738740763) (lf 3473719) (lf 8707709969688055742500) (lf 50031738740763)) (node (lf 9002839869819446395028) (lf 8486213928416270598172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107619411) (lf 1144019866925006912) (lf 6107619411) (lf 6107619411)) (node (lf 110016824881924623630630988) (lf 7231790286609372577804) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1368227) (lf 3195245) (lf 9445795936206219739228) (lf 1368227)) (node (lf 35738221977629) (lf 8412616103305648078876) (lf 35738221977629) (lf 35738221977629)) (node (lf 6376087579) (lf 1062947927477813256) (lf 6376087579) (lf 6376087579)) (node (lf 2056371) (lf 9445795892225754628108) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1006706695) (lf 141304224719037) (lf 90169885884436) (lf 1006706695)) (node (lf 15772115119) (lf 1116999921246863400) (lf 15772115119) (lf 15772115119)) (node (lf 97926681115941660810297348) (lf 9371810772940340330536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913040483) (lf 1112497972765573188) (lf 6913040483) (lf 6913040483))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 120958090969136) (lf 7748434236364146507923)) (node (lf 62125695688745) (lf 1117010368419266646) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925327) (lf 9150611975841031946284) (lf 1925327) (lf 1925327)) (node (lf 66528037642341) (lf 122054918258696) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 15944730714125) (lf 3227973) (lf 8560172052492199690288) (lf 15944730714125)) (node (lf 1368215) (lf 9297915703657241051164) (lf 1368215) (lf 1368215)) (node (lf 121510330785941) (lf 9298276015816687157320) (lf 121510330785941) (lf 121510330785941)) (node (lf 1957999) (lf 103363488743436) (lf 1957999) (lf 1957999))) (node (node (lf 99517413531813) (lf 3391859) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399599773) (lf 8412724189696705167388) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725987057749) (lf 1112511163147206668) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980582645) (lf 7305604285601620901902) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 2751668233) (lf 115457138711704186634747966) (lf 8117360107336654782484) (lf 2751668233)) (node (lf 59927477723149) (lf 107214061568046) (lf 59927477723149) (lf 59927477723149)) (node (lf 7896134315035445444742) (lf 9150611973642008690728) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474425509) (lf 1062977067421630568) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 7822122132367603810436) (lf 3277077) (lf 122058944790596) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 1144040762276560998) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832738501) (lf 1026916380069101614) (lf 14832738501) (lf 14832738501)) (node (lf 136904835915945) (lf 7231970428395444469768) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 103914386137229) (lf 3342667) (lf 8560172059089269456956) (lf 103914386137229)) (node (lf 16711622837) (lf 7379481341585722294300) (lf 16711622837) (lf 16711622837)) (node (lf 14967038151) (lf 1035953266137808996) (lf 14967038151) (lf 14967038151)) (node (lf 1144045712696983758) (lf 6936768482219049484300) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 6912598055) (lf 3473789) (lf 6912598055) (lf 6912598055)) (node (lf 9298010295745849426076) (lf 1144000075715706908) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 139103322218653) (lf 1112516660839645198) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023655) (lf 7231862345302922264590) (lf 2023655) (lf 2023655)))))) (node (node (node (node (node (lf 286725) (lf 113643749955258445950943288) (lf 8781388847497343172622) (lf 286725)) (node (lf 11745419427) (lf 3441023) (lf 11745419427) (lf 11745419427)) (node (lf 4228341807) (lf 8412471989217083588638) (lf 4228341807) (lf 4228341807)) (node (lf 9298167940976811278492) (lf 882803943187972116) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 92919001325703) (lf 9445881521099734106334) (lf 8117414150532183326740) (lf 92919001325703)) (node (lf 12684992677) (lf 878307492533633076) (lf 12684992677) (lf 12684992677)) (node (lf 57729259987013) (lf 9298194933431208296488) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132933) (lf 5460866824533992112136) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 2080579607) (lf 3162395) (lf 120959567364166) (lf 2080579607)) (node (lf 105564995961004) (lf 1144050657881211000) (lf 105564995961004) (lf 105564995961004)) (node (lf 15906480269) (lf 9298023803242437673012) (lf 15906480269) (lf 15906480269)) (node (lf 136904835670185) (lf 8560172030501967134728) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 990878240020267148) (lf 3359063) (lf 8781695117560772362300) (lf 990878240020267148)) (node (lf 16711622825) (lf 783712104586002460) (lf 16711622825) (lf 16711622825)) (node (lf 15101255893) (lf 1135032458745348196) (lf 15101255893) (lf 15101255893)) (node (lf 9372022478413690945710) (lf 8781442889593360089100) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1335443) (lf 17114833147) (lf 8560172033800502018062) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 878297595318222876) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 11806208975238779568176) (lf 9298185920734395400222) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123710025195679) (lf 14765416540) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 5167751181) (lf 70926889590897) (lf 108861986488346) (lf 5167751181)) (node (lf 8707709976289488437388) (lf 900827140743299136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646789) (lf 9371783753541599313964) (lf 1646789) (lf 1646789)) (node (lf 61029942616135) (lf 78074452492296) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1261038683667218440) (lf 3408175) (lf 130857453863016) (lf 1261038683667218440)) (node (lf 103916265447589) (lf 1116976278525575192) (lf 103916265447589) (lf 103916265447589)) (node (lf 14966972559) (lf 1116994970223247418) (lf 14966972559) (lf 14966972559)) (node (lf 1925347) (lf 9445777875628221857800) (lf 1925347) (lf 1925347))) (node (node (lf 122608365592719) (lf 3440993) (lf 9445795923012080205892) (lf 122608365592719)) (node (lf 35738222026805) (lf 9150422815860589019164) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711950489) (lf 12013600776) (lf 16711950489) (lf 16711950489)) (node (lf 2023669) (lf 8191345237617185357836) (lf 2023669) (lf 2023669)))) (node (node (node (lf 10000343173) (lf 68726792364093) (lf 8781650056275731136526) (lf 10000343173)) (node (lf 128105521160329) (lf 1026927928028200990) (lf 128105521160329) (lf 128105521160329)) (node (lf 680003) (lf 8412499016312405999656) (lf 680003) (lf 680003)) (node (lf 193522637217886) (lf 1112496871106445348) (lf 193522637217886) (lf 193522637217886))) (node (node (lf 927837191354310790) (lf 141304358772929) (lf 107763145932836) (lf 927837191354310790)) (node (lf 16040452263) (lf 1144024269602144328) (lf 16040452263) (lf 16040452263)) (node (lf 876623) (lf 9150539918246993887276) (lf 876623) (lf 876623)) (node (lf 1908841) (lf 8559955857719852957704) (lf 1908841) (lf 1908841))) (node (node (lf 102815008792731) (lf 3473723) (lf 8707854084876131860516) (lf 102815008792731)) (node (lf 1515699) (lf 6346436651858344083484) (lf 1515699) (lf 1515699)) (node (lf 14698569875) (lf 9371954905720602493000) (lf 14698569875) (lf 14698569875)) (node (lf 110016824881924623227781164) (lf 9445399575458545303564) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 55528357437477) (lf 3162479) (lf 9445795942803289505896) (lf 55528357437477)) (node (lf 68723570810909) (lf 9371846795140289593372) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967070931) (lf 1112473779751305228) (lf 14967070931) (lf 14967070931)) (node (lf 2007157) (lf 6936642382528994508814) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9597689991) (lf 139104664527037) (lf 120956211920916) (lf 9597689991)) (node (lf 128655344124066) (lf 1008913530458210348) (lf 128655344124066) (lf 128655344124066)) (node (lf 8412670170696942895236) (lf 9371846801737359360040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8634112179769926238370) (lf 1062957276212330564) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 83418980732527781374738436) (lf 3326217) (lf 140749300564016) (lf 83418980732527781374738436)) (node (lf 3288703017) (lf 1135030264486920288) (lf 3288703017) (lf 3288703017)) (node (lf 1679437) (lf 1116987273641852972) (lf 1679437) (lf 1679437)) (node (lf 57731139051561) (lf 6493992579054663139336) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 51131384569883) (lf 3211591) (lf 8191246178216592326704) (lf 51131384569883)) (node (lf 4362543157) (lf 7084324429206577840156) (lf 4362543157) (lf 4362543157)) (node (lf 14295802005) (lf 9150611997831264501844) (lf 14295802005) (lf 14295802005)) (node (lf 69826572574767) (lf 127552744914956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 125906229502117) (lf 3408249) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472885) (lf 8486529180390187106332) (lf 139101174472885) (lf 139101174472885)) (node (lf 105180088500219139439820828) (lf 1112519959240359948) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980549845) (lf 103363622961166) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 286731) (lf 16712114409) (lf 8191147080333092323342) (lf 286731)) (node (lf 15503515783) (lf 3211649) (lf 15503515783) (lf 15503515783)) (node (lf 12953575611) (lf 7895981169550786134046) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034775) (lf 16577151002) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 110512261243017) (lf 9408965512754617893054) (lf 8560172037099036901396) (lf 110512261243017)) (node (lf 15906349229) (lf 107214464221236) (lf 15906349229) (lf 15906349229)) (node (lf 1477220814650114056) (lf 1144006672785473576) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 128108474179749) (lf 6493884492663606050824) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10671562903) (lf 3293467) (lf 130855172161606) (lf 10671562903)) (node (lf 483379) (lf 7379400274593406222360) (lf 483379) (lf 483379)) (node (lf 5302181903) (lf 1026919678603984948) (lf 5302181903) (lf 5302181903)) (node (lf 9150634525732254580904) (lf 8191246156226359771144) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 990895282651824268) (lf 3490135) (lf 8781541999571487998020) (lf 990895282651824268)) (node (lf 11585104751533025091634) (lf 6862999529118679597084) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15101255833) (lf 1117019159479058534) (lf 15101255833) (lf 15101255833)) (node (lf 70926084202601) (lf 8560136003903971360780) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 1089541) (lf 17114816747) (lf 8117459183229922230286) (lf 1089541)) (node (lf 97318121824393) (lf 900827138327379996) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197744817) (lf 1144001175227334686) (lf 141300197744817) (lf 141300197744817)) (node (lf 140202833862815) (lf 16577708126) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 112161729912964) (lf 70926889525313) (lf 129752707727386) (lf 112161729912964)) (node (lf 11142328850567662002214) (lf 1026927930309902400) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13490495625) (lf 9298023798844391161900) (lf 13490495625) (lf 13490495625)) (node (lf 131407277777123) (lf 7231763262812585050120) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 101715094446217) (lf 3391797) (lf 140753461313646) (lf 101715094446217)) (node (lf 103915996881045) (lf 6346391615862070296604) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159128408264) (lf 1008911877164236864) (lf 123159128408264) (lf 123159128408264)) (node (lf 68727060930667) (lf 6936615359831718608908) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 999903581552459918) (lf 3506533) (lf 8707908146763358076998) (lf 999903581552459918)) (node (lf 33539064504365) (lf 7822284264148849655836) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867253227672) (lf 882803942382665736) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2007219) (lf 9445723834631716569100) (lf 2007219) (lf 2007219)))) (node (node (node (lf 11074117765) (lf 141304224768237) (lf 9445795893325266255886) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 878300894658461736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1728707) (lf 8486340035802906968104) (lf 1728707) (lf 1728707)) (node (lf 17248821471) (lf 882803945067020336) (lf 17248821471) (lf 17248821471))) (node (node (lf 3288440841) (lf 141303956119745) (lf 127554355527716) (lf 3288440841)) (node (lf 131403384938639) (lf 1035944475614822484) (lf 131403384938639) (lf 131403384938639)) (node (lf 99740291233317385855844362) (lf 9150548925446248644652) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 57731273498665) (lf 9445426594857286320136) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 120409073901723) (lf 3326269) (lf 9445777891021384646692) (lf 120409073901723)) (node (lf 2023609) (lf 7379454319987958022172) (lf 2023609) (lf 2023609)) (node (lf 12544308438262509879364) (lf 9298185943824139583560) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104127590573) (lf 7305604284502109274124) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88255274414894044227608610) (lf 3285391) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 95509714830349899516968988) (lf 9298113862040845713436) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16846119067) (lf 882803942651101196) (lf 16846119067) (lf 16846119067)) (node (lf 8121131061) (lf 8559955861018387841038) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 10134610055) (lf 9445872513900345131196) (lf 130851816718356) (lf 10134610055)) (node (lf 59926672416805) (lf 1135014320024813612) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821735768226848834) (lf 963862686750916648) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 59930430971941) (lf 1044943977214443590) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 99516339626131) (lf 3260685) (lf 122058407919676) (lf 99516339626131)) (node (lf 7583703085) (lf 1117018065000661092) (lf 7583703085) (lf 7583703085)) (node (lf 7315628109) (lf 9372062976718496792620) (lf 7315628109) (lf 7315628109)) (node (lf 66527500509225) (lf 9445471630853560107016) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 51131384569869) (lf 3408201) (lf 8781641067768174051376) (lf 51131384569869)) (node (lf 4362543145) (lf 8412490002516081475612) (lf 4362543145) (lf 4362543145)) (node (lf 1761367) (lf 1035951067114553440) (lf 1761367) (lf 1761367)) (node (lf 110620845065368920025317422) (lf 6493992581253686394892) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8412490009117514285188) (lf 3539321) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103915996946589) (lf 9371972895929856196636) (lf 103915996946589) (lf 103915996946589)) (node (lf 105181121531399715324264476) (lf 12013649934) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16443416757) (lf 122055320911886) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249018041) (lf 7231970431693979353102) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 878297595049787416) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819325103) (lf 9150359766565317345310) (lf 12819325103) (lf 12819325103)) (node (lf 69825364451359) (lf 12013928496) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 7379454317793297612932) (lf 70927023841377) (lf 8707854076080038838292) (lf 7379454317793297612932)) (node (lf 130304007577765) (lf 878307492936286266) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 7084360466799689891884) (lf 128106595147973) (lf 128106595147973)) (node (lf 134705543946405) (lf 8117197971152999383048) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14429642899) (lf 3309861) (lf 129757136912476) (lf 14429642899)) (node (lf 1466531) (lf 6346436649659320827928) (lf 1466531) (lf 1466531)) (node (lf 1695943) (lf 8412616119798322495546) (lf 1695943) (lf 1695943)) (node (lf 7449976939) (lf 8707854069482969071624) (lf 7449976939) (lf 7449976939))) (node (node (lf 34636696870927) (lf 3277149) (lf 8707854102468317904964) (lf 34636696870927)) (node (lf 105016045559963) (lf 810733702350274588) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101239497) (lf 1144050653250650224) (lf 15101239497) (lf 15101239497)) (node (lf 62129722695729) (lf 8560172032700990390284) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 4630585349) (lf 9372081034554964132026) (lf 8781541969884674048014) (lf 4630585349)) (node (lf 97318121808009) (lf 1035935127148740636) (lf 97318121808009) (lf 97318121808009)) (node (lf 869299194305118384) (lf 7379472340983537303592) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9371954918371161194702) (lf 16577822828) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 3154370575) (lf 70926620958785) (lf 8117360110635189665818) (lf 3154370575)) (node (lf 11879702671) (lf 1135014321366990912) (lf 11879702671) (lf 11879702671)) (node (lf 15638012041) (lf 8412616112101741101100) (lf 15638012041) (lf 15638012041)) (node (lf 128108608413863) (lf 8559928836122088685576) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 828746454143238280) (lf 3359031) (lf 8191147092427720228900) (lf 828746454143238280)) (node (lf 6936804533563976614036) (lf 7895918118056491204636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15034073288) (lf 1026926275673751616) (lf 15034073288) (lf 15034073288)) (node (lf 62129722662957) (lf 81373255860236) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11208532131) (lf 3457383) (lf 8781695135152958406748) (lf 11208532131)) (node (lf 68723570860077) (lf 864776897878818844) (lf 68723570860077) (lf 68723570860077)) (node (lf 1794139) (lf 1112511162878771208) (lf 1794139) (lf 1794139)) (node (lf 2023603) (lf 8781695091172493295628) (lf 2023603) (lf 2023603)))) (node (node (node (lf 13221798021) (lf 139105067180221) (lf 7231817312605183361044) (lf 13221798021)) (node (lf 12550774947) (lf 1026927928699289640) (lf 12550774947) (lf 12550774947)) (node (lf 97926681115943860034904130) (lf 8265006128515753967656) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 17248821469) (lf 882808893070671932) (lf 17248821469) (lf 17248821469))) (node (node (lf 14161191059) (lf 1157564758855778496) (lf 103365904662576) (lf 14161191059)) (node (lf 26941189365801) (lf 1144030866671910996) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925325) (lf 9298167914032467279916) (lf 1925325) (lf 1925325)) (node (lf 66527500755017) (lf 107761266884616) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 981886983818403986) (lf 3547567) (lf 7305793455477668479024) (lf 981886983818403986)) (node (lf 1564839) (lf 8486258964412544385052) (lf 1564839) (lf 1564839)) (node (lf 14832804051) (lf 1117002666804641864) (lf 14832804051) (lf 14832804051)) (node (lf 1135037413930401964) (lf 9445426597056309575692) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99517145063587) (lf 3457393) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472891) (lf 9150548916650155622428) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718605909) (lf 990890333708189708) (lf 68725718605909) (lf 68725718605909)) (node (lf 7852564565) (lf 84671925010446) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 13356032135) (lf 9445872510601273245884) (lf 8707601874500905631764) (lf 13356032135)) (node (lf 33538124849165) (lf 954870335063883822) (lf 33538124849165) (lf 33538124849165)) (node (lf 127007486189767) (lf 9371954888128416448552) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304034852) (lf 1112518865097424988) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 117110136316053) (lf 3211535) (lf 140750105870396) (lf 117110136316053)) (node (lf 7583834161) (lf 126456924340326) (lf 7583834161) (lf 7583834161)) (node (lf 1810637) (lf 9298059828740921819182) (lf 1810637) (lf 1810637)) (node (lf 128108608659657) (lf 8191147077034557440008) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 103914386186381) (lf 3244363) (lf 8781695110963702595632) (lf 103914386186381)) (node (lf 12953526453) (lf 9297933718055750565916) (lf 12953526453) (lf 12953526453)) (node (lf 14967038163) (lf 9298276029010826690656) (lf 14967038163) (lf 14967038163)) (node (lf 140203773485231) (lf 8560027917512914272268) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1368103) (lf 3391869) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401697964) (lf 9371981903129110954012) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123709890928797) (lf 882803942785318926) (lf 123709890928797) (lf 123709890928797)) (node (lf 974935) (lf 140747018862606) (lf 974935) (lf 974935))))) (node (node (node (node (lf 1597573) (lf 8523849851) (lf 8707709957593427836942) (lf 1597573)) (node (lf 89464347826477860678582308) (lf 1116999920173121560) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 17114325167) (lf 8486313008707584557086) (lf 17114325167) (lf 17114325167)) (node (lf 105785658228184424664121374) (lf 13154803780) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 122891) (lf 70927023808577) (lf 90170288537626) (lf 122891)) (node (lf 103915460010125) (lf 107214866874426) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 7896044227642150830124) (lf 13490512009) (lf 13490512009)) (node (lf 9003056068993060733092) (lf 8781280757807751200776) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7895918115861830975622) (lf 3424553) (lf 129757271130206) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 9150359763266782461976) (lf 33538661720085) (lf 33538661720085)) (node (lf 14966972615) (lf 9298185936127558189114) (lf 14966972615) (lf 14966972615)) (node (lf 1941739) (lf 8781650052977196253192) (lf 1941739) (lf 1941739))) (node (node (lf 105014032031887) (lf 3211615) (lf 8781650085962545086532) (lf 105014032031887)) (node (lf 12819325083) (lf 7822257242551085383708) (lf 12819325083) (lf 12819325083)) (node (lf 14295834777) (lf 1112466082901360648) (lf 14295834777) (lf 14295834777)) (node (lf 13577380161132323209264) (lf 8117459182130410602508) (lf 13577380161132323209264) (lf 13577380161132323209264)))) (node (node (node (lf 2483200005) (lf 70926889492573) (lf 8707854072781503954958) (lf 2483200005)) (node (lf 128104447385737) (lf 1144021518205829148) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620231119024) (lf 9150359772062875484200) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9371954918370892693662) (lf 16577839214) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 95668115988614) (lf 141304359002361) (lf 8560172040397571784730) (lf 95668115988614)) (node (lf 105015240155279) (lf 109958679560203) (lf 105015240155279) (lf 105015240155279)) (node (lf 745549) (lf 9298059827641410191404) (lf 745549) (lf 745549)) (node (lf 9076870068535266394278) (lf 6493920521460625080328) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 85232590831888008332066826) (lf 3506487) (lf 8117450188125295378468) (lf 85232590831888008332066826)) (node (lf 9002857884217955877012) (lf 711654510547943452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 9298276011418640646208) (lf 14430150867) (lf 14430150867)) (node (lf 110016824881924623630630956) (lf 7305577262904345001996) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1859747) (lf 3244397) (lf 9445804943405474496604) (lf 1859747)) (node (lf 68723839311925) (lf 8486403079600620503068) (lf 68723839311925) (lf 68723839311925)) (node (lf 14967087323) (lf 1071955126732570632) (lf 14967087323) (lf 14967087323)) (node (lf 1859795) (lf 9445804899425009385484) (lf 1859795) (lf 1859795)))) (node (node (node (lf 4764803079) (lf 141304224653533) (lf 96766955749396) (lf 4764803079)) (node (lf 102266259734690) (lf 1135014319756378152) (lf 102266259734690) (lf 102266259734690)) (node (lf 97926681115943859833552900) (lf 8412616109902717845544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504023779) (lf 990899682174271556) (lf 15504023779) (lf 15504023779))) (node (node (lf 1220629) (lf 3326211) (lf 122057602613296) (lf 1220629)) (node (lf 4362477615) (lf 1135024766928781398) (lf 4362477615) (lf 4362477615)) (node (lf 1794243) (lf 9298185928430976794668) (lf 1794243) (lf 1794243)) (node (lf 62129454227529) (lf 127552476479496) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 33537051025429) (lf 3260741) (lf 8707746005082144538672) (lf 33537051025429)) (node (lf 2023591) (lf 9371702679952213475356) (lf 2023591) (lf 2023591)) (node (lf 14832804037) (lf 9372062992111659581512) (lf 14832804037) (lf 14832804037)) (node (lf 62129856929895) (lf 107761535320076) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 125905692598437) (lf 3424627) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021037) (lf 1008892085954936860) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555767837) (lf 1044933529236733964) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114405) (lf 8191048001141289992206) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4899151881) (lf 115457138711704186634616894) (lf 8191147083631627206676) (lf 4899151881)) (node (lf 11879686309) (lf 1116999921649516590) (lf 11879686309) (lf 11879686309)) (node (lf 8486430125394151096454) (lf 9298185926231953539112) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497681093) (lf 1071984266676387944) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 7822230220957885309074) (lf 3375385) (lf 127556503011396) (lf 7822230220957885309074)) (node (lf 106114751766697) (lf 136352529055856) (lf 106114751766697) (lf 106114751766697)) (node (lf 15906480325) (lf 9150611976940543574062) (lf 15906480325) (lf 15906480325)) (node (lf 128108608430249) (lf 8560136001704948105224) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 121506572181645) (lf 3391829) (lf 8781532987974186729532) (lf 121506572181645)) (node (lf 12953526441) (lf 7822203199355556839452) (lf 12953526441) (lf 12953526441)) (node (lf 14430036119) (lf 9150621013826612281444) (lf 14430036119) (lf 14430036119)) (node (lf 1144045712696983726) (lf 7231916387398939181068) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11342766243) (lf 3539325) (lf 11342766243) (lf 11342766243)) (node (lf 9298023808193998979228) (lf 9298275991627431346204) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139103053717661) (lf 1062947927880466446) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023639) (lf 7305649321597894688782) (lf 2023639) (lf 2023639)))))) (node (node (node (node (node (lf 548869) (lf 13872528070710259515448) (lf 9445471634152094990350) (lf 548869)) (node (lf 15503515811) (lf 3473791) (lf 15503515811) (lf 15503515811)) (node (lf 4228341791) (lf 9150341752166807830558) (lf 4228341791) (lf 4228341791)) (node (lf 9298154428528259072156) (lf 1112496870032703508) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 110511187370119) (lf 9445881521099734106302) (lf 8560136008302017871892) (lf 110511187370119)) (node (lf 11611185293) (lf 963877534721294388) (lf 11611185293) (lf 11611185293)) (node (lf 40136939708425) (lf 9371981909726180720680) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307766132901) (lf 5682227753418909384712) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5838675991) (lf 3195163) (lf 122059079008326) (lf 5838675991)) (node (lf 105564995961000) (lf 1144052856904466556) (lf 105564995961000) (lf 105564995961000)) (node (lf 1695823) (lf 900818889037381684) (lf 1695823) (lf 1695823)) (node (lf 1117020816129425608) (lf 8781532959386884407304) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 990895282651873428) (lf 3408215) (lf 8117459212916736180292) (lf 990895282651873428)) (node (lf 16711622809) (lf 9150368772665060474908) (lf 16711622809) (lf 16711622809)) (node (lf 14430150809) (lf 1144039658134306916) (lf 14430150809) (lf 14430150809)) (node (lf 62129856946281) (lf 7231970430594467725324) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1597587) (lf 16980599019) (lf 8707745986390446866446) (lf 1597587)) (node (lf 97318121824421) (lf 878300893853155356) (lf 97318121824421) (lf 97318121824421)) (node (lf 11806492703664705601584) (lf 1035914783230836766) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 140202833862871) (lf 14764925020) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 81000834017453136196747268) (lf 70926889590881) (lf 120956614574106) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 954870336271843392) (lf 1433647) (lf 1433647)) (node (lf 15638012101) (lf 8265006130714777223212) (lf 15638012101) (lf 15638012101)) (node (lf 61029808365639) (lf 6051171642093026263048) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 84122774184073) (lf 3440943) (lf 140753058660456) (lf 84122774184073)) (node (lf 103916265447573) (lf 1134990677303492632) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040714383) (lf 8412616123096857378880) (lf 16040714383) (lf 16040714383)) (node (lf 2056427) (lf 9445795890026731372552) (lf 2056427) (lf 2056427))) (node (node (lf 855771350710796430) (lf 3514795) (lf 9445804930211334963268) (lf 855771350710796430)) (node (lf 35738222026797) (lf 9297996768450533867548) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711753881) (lf 9127780360) (lf 16711753881) (lf 16711753881)) (node (lf 2056437) (lf 8560280119092047478796) (lf 2056437) (lf 2056437)))) (node (node (node (lf 11074084997) (lf 114852675792889672658419772) (lf 9445732842930482954254) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 107212987826206) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 811075) (lf 783718701655769128) (lf 811075) (lf 811075)) (node (lf 15101321437) (lf 891811143516471332) (lf 15101321437) (lf 15101321437))) (node (node (lf 1006739465) (lf 141304224751841) (lf 108862657576996) (lf 1006739465)) (node (lf 12819226767) (lf 963886881576763476) (lf 12819226767) (lf 12819226767)) (node (lf 647179) (lf 9298113870836938735660) (lf 647179) (lf 647179)) (node (lf 62129454243941) (lf 8781316786604770230280) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 120407194837147) (lf 3522875) (lf 8781641061171104284708) (lf 120407194837147)) (node (lf 1564857) (lf 6420223628153316507676) (lf 1564857) (lf 1564857)) (node (lf 8043744303020015894674) (lf 8486529204579442917448) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104127639781) (lf 84671790792716) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 55528894308389) (lf 3211631) (lf 9445804952201567518828) (lf 55528894308389)) (node (lf 68723570745373) (lf 8412670146501176623132) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846151899) (lf 12013633548) (lf 16846151899) (lf 16846151899)) (node (lf 8389599349) (lf 7231790287708884205582) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 10134560903) (lf 139104664395965) (lf 122055723565076) (lf 10134560903)) (node (lf 1417261) (lf 1026927928967725100) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 8265096200508301541416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1071964475467087940) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840616371454885892) (lf 3178765) (lf 107764756545596) (lf 83418980840616371454885892)) (node (lf 62125695672361) (lf 1144037463741677664) (lf 62125695672361) (lf 62125695672361)) (node (lf 6241755205) (lf 1135001672419770412) (lf 6241755205) (lf 6241755205)) (node (lf 66528037642313) (lf 7305649318299359805448) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 33537050976269) (lf 3227975) (lf 8191345257408394657840) (lf 33537050976269)) (node (lf 3825639465) (lf 7379472334386467536924) (lf 3825639465) (lf 3825639465)) (node (lf 16443416725) (lf 9298185950421209350228) (lf 16443416725) (lf 16443416725)) (node (lf 61030076833839) (lf 129751768203276) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 125906229436549) (lf 3424633) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557073053) (lf 1026906484464451612) (lf 106115557073053) (lf 106115557073053)) (node (lf 105181121531399715726983196) (lf 1153019920293822476) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980549813) (lf 107761669537806) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 286739) (lf 16712114361) (lf 8560081961807954444302) (lf 286739)) (node (lf 8486285992611741450374) (lf 3277185) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575599) (lf 8264916051025648255006) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701911) (lf 882803943590625306) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 756688309476966532) (lf 2105473) (lf 8707745989688981749780) (lf 756688309476966532)) (node (lf 15906218125) (lf 1116999922052169780) (lf 15906218125) (lf 15906218125)) (node (lf 1477237857281671176) (lf 9150368781461153497132) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 134706081079493) (lf 6936606350433440595976) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 10268893319) (lf 3326235) (lf 140750776959046) (lf 10268893319)) (node (lf 417827) (lf 8412417942723020161048) (lf 417827) (lf 417827)) (node (lf 7449862223) (lf 1035926877858742324) (lf 7449862223) (lf 7449862223)) (node (lf 1117020816129196200) (lf 9445624753240890982408) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1302559) (lf 3178845) (lf 9445624786226239815748) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 7084360458003596869660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711868617) (lf 1135033558256975974) (lf 16711868617) (lf 16711868617)) (node (lf 62129856913457) (lf 7305793435686459179020) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 872488965) (lf 17114816731) (lf 8191246159524894654478) (lf 872488965)) (node (lf 128104984289447) (lf 954870333855924252) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115557171377) (lf 9372080983420424912926) (lf 106115557171377) (lf 106115557171377)) (node (lf 122610245099679) (lf 15570722920) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 112161730035853) (lf 70926889394241) (lf 130852219371546) (lf 112161730035853)) (node (lf 91277957943850287122137102) (lf 1035935129564659776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595131529) (lf 9371810775139363586092) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608643271) (lf 7305550239107557474312) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10268876937) (lf 3473717) (lf 6936768495413189017636) (lf 10268876937)) (node (lf 134702859460773) (lf 6420178592157042720796) (lf 134702859460773) (lf 134702859460773)) (node (lf 123159128408264) (lf 9150593972437638709312) (lf 123159128408264) (lf 123159128408264)) (node (lf 59930565189677) (lf 8117206980551277395980) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 999903581552427150) (lf 3539301) (lf 9445777909713082318918) (lf 999903581552427150)) (node (lf 33539064504349) (lf 7896071240443822080028) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117010369560772760) (lf 891811141637423112) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2056439) (lf 8560289126291302236172) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221601413) (lf 141304224768221) (lf 9445804900524521013262) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 878307491728326696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1859779) (lf 837761897184313384) (lf 1859779) (lf 1859779)) (node (lf 17248821471) (lf 1112496871911751728) (lf 17248821471) (lf 17248821471))) (node (node (lf 1812111379) (lf 1157564759124410592) (lf 129753378816036) (lf 1812111379)) (node (lf 131404458745999) (lf 116561319690324) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695949) (lf 9298122878036193493036) (lf 1695949) (lf 1695949)) (node (lf 66528037642343) (lf 90169080578056) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 837756402579759250) (lf 3350935) (lf 9445795905419894161444) (lf 837756402579759250)) (node (lf 1564851) (lf 7822176177757792567324) (lf 1564851) (lf 1564851)) (node (lf 12544308438262509879316) (lf 9371972920119112007752) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135037413930598604) (lf 8117261023746805940236) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 88255274378863047984037892) (lf 3309935) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187765) (lf 9371900838335818137628) (lf 106115557187765) (lf 106115557187765)) (node (lf 9224371956933029675162) (lf 1112496869495832588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566565) (lf 8707529813608332689422) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 11208351879) (lf 9445872513900345000124) (lf 140747421515796) (lf 11208351879)) (node (lf 33538393350157) (lf 1144021519279570988) (lf 33538393350157) (lf 33538393350157)) (node (lf 98530627489893313900199942) (lf 8486511172588747358248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 1112516664597741638) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 117110136283283) (lf 3293453) (lf 127555966140476) (lf 117110136283283)) (node (lf 4362477609) (lf 1135032463510175844) (lf 4362477609) (lf 4362477609)) (node (lf 6241755149) (lf 9372080991117006307372) (lf 6241755149) (lf 6241755149)) (node (lf 108807456308923179341512744) (lf 7231916385199915925512) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 86322065875085) (lf 3490121) (lf 8560289146082511536176) (lf 86322065875085)) (node (lf 4362543129) (lf 8486276978811053899804) (lf 4362543129) (lf 4362543129)) (node (lf 52232641372183) (lf 1117015860944175200) (lf 52232641372183) (lf 52232641372183)) (node (lf 110621361578709332567638062) (lf 6936714439023520940044) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8412526037914533249156) (lf 3187075) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100905971885) (lf 1035913683719208988) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103322218715) (lf 16577052686) (lf 139103322218715) (lf 139103322218715)) (node (lf 991351) (lf 127552879132686) (lf 991351) (lf 991351))))) (node (node (node (node (lf 1106053) (lf 16712016057) (lf 7305757407988951777294) (lf 1106053)) (node (lf 57728185999397) (lf 878307490654584856) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819325087) (lf 9297933719155262193694) (lf 12819325087) (lf 12819325087)) (node (lf 69825364418591) (lf 16577331248) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 900812294652502150) (lf 70927023841345) (lf 9445723839029763080212) (lf 900812294652502150)) (node (lf 103915728511117) (lf 954870335869190202) (lf 103915728511117) (lf 103915728511117)) (node (lf 110514274869385) (lf 7379508371979579588652) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041039229124) (lf 8190984947447971807240) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10671546503) (lf 3326245) (lf 130856648556636) (lf 10671546503)) (node (lf 1466515) (lf 7084306412609045069848) (lf 1466515) (lf 1466515)) (node (lf 1827023) (lf 1008908578629353530) (lf 1827023) (lf 1827023)) (node (lf 16040960235) (lf 8781641045777941495816) (lf 16040960235) (lf 16040960235))) (node (node (lf 52228882915343) (lf 3293533) (lf 8781641078763290329156) (lf 52228882915343)) (node (lf 12685107355) (lf 9297969746852769595420) (lf 12685107355) (lf 12685107355)) (node (lf 16711950549) (lf 1144052852273938544) (lf 16711950549) (lf 16711950549)) (node (lf 70926084186161) (lf 8707745985290935238668) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 1409392645) (lf 2072701) (lf 9445624756539425865742) (lf 1409392645)) (node (lf 128104984289445) (lf 107212853608476) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602264933595545776) (lf 7822194198753371848744) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8265145767599913156766) (lf 15972810803) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 5301985295) (lf 70926084087873) (lf 7231970438291049119770) (lf 5301985295)) (node (lf 16040468655) (lf 1144021520621748288) (lf 16040468655) (lf 16040468655)) (node (lf 15638012041) (lf 8486403088396713525292) (lf 15638012041) (lf 15638012041)) (node (lf 131407143526599) (lf 8781289765007005958152) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269787) (lf 3408183) (lf 8707655926492527198244) (lf 1269787)) (node (lf 9002857885867424759972) (lf 8264852999531353325596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034056904) (lf 1116998268758130752) (lf 15034056904) (lf 15034056904)) (node (lf 68727060930605) (lf 6493920523659648335884) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1351843) (lf 3309929) (lf 9445777921807710224476) (lf 1351843)) (node (lf 68723570860061) (lf 9298023790048298139676) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376104027) (lf 1044933528968298504) (lf 6376104027) (lf 6376104027)) (node (lf 2056419) (lf 9445777877827245113356) (lf 2056419) (lf 2056419)))) (node (node (node (lf 7231862348606289805445) (lf 139105067049149) (lf 8117261028144852451348) (lf 7231862348606289805445)) (node (lf 15772115117) (lf 1035935127954047016) (lf 15772115117) (lf 15772115117)) (node (lf 97926090784102505085681668) (lf 864783494948585512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2105569) (lf 1044938479656304700) (lf 2105569) (lf 2105569))) (node (node (lf 10403111059) (lf 1157563659344150720) (lf 107763951239216) (lf 10403111059)) (node (lf 3288719405) (lf 1026938375871692886) (lf 3288719405) (lf 3288719405)) (node (lf 1695939) (lf 9371954890327439704108) (lf 1695939) (lf 1695939)) (node (lf 66527500754985) (lf 108860778528776) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 981886983952621714) (lf 3178821) (lf 8117450194722365145136) (lf 981886983952621714)) (node (lf 1564823) (lf 756690506821730332) (lf 1564823) (lf 1564823)) (node (lf 14295916741) (lf 1135017065582559304) (lf 14295916741) (lf 14295916741)) (node (lf 9298226494919463764140) (lf 90169349013516) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99517413499043) (lf 3482023) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665309) (lf 9298122869240100470812) (lf 103916399665309) (lf 103916399665309)) (node (lf 51133398294557) (lf 1112510063635562508) (lf 51133398294557) (lf 51133398294557)) (node (lf 7852564533) (lf 6051225688587089690638) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 7305658333200028598407) (lf 2089087) (lf 7231916391796985692180) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 963877534318641198) (lf 59927477723173) (lf 59927477723173)) (node (lf 127007083520135) (lf 8486529186987256873000) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307766132963) (lf 1153057309057876060) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 117110136348821) (lf 3326223) (lf 108864805060676) (lf 117110136348821)) (node (lf 97318524526761) (lf 1117019164512288870) (lf 97318524526761) (lf 97318524526761)) (node (lf 1941709) (lf 9298113871936450363438) (lf 1941709) (lf 1941709)) (node (lf 128108608659625) (lf 8560081958509419560968) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 121506572230797) (lf 3260747) (lf 7305793462074738245692) (lf 121506572230797)) (node (lf 12416622761) (lf 9371720694350722990108) (lf 12416622761) (lf 12416622761)) (node (lf 14430134471) (lf 9372063005305799114848) (lf 14430134471) (lf 14430134471)) (node (lf 140203773452463) (lf 8707601870102859120652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3154452519) (lf 3416479) (lf 3154452519) (lf 3154452519)) (node (lf 9298023808194401697948) (lf 1116978477548830748) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139103322218701) (lf 1112496869630050318) (lf 139103322218701) (lf 139103322218701)) (node (lf 2040055) (lf 6493992582353198022670) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 1204359) (lf 8389615707) (lf 7305793436785970806798) (lf 1204359)) (node (lf 89464347790445215167578120) (lf 1135014318682636312) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 17114325151) (lf 9298023791147809767454) (lf 17114325151) (lf 17114325151)) (node (lf 105785658228184424395685918) (lf 16577495108) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 221195) (lf 70927023743073) (lf 96767358402586) (lf 221195)) (node (lf 130304812884133) (lf 1116999922454822970) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012103) (lf 837764096207568940) (lf 15638012103) (lf 15638012103)) (node (lf 9003074083391570215076) (lf 9445363544462503018504) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1253401) (lf 3457321) (lf 130856782774366) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 9371720692151699734552) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040714439) (lf 1035930176393625658) (lf 16040714439) (lf 16040714439)) (node (lf 16040943843) (lf 9445732839631948070920) (lf 16040943843) (lf 16040943843))) (node (node (lf 122606218076303) (lf 3277151) (lf 8707908145663846449220) (lf 122606218076303)) (node (lf 16845856923) (lf 8412553052910864777244) (lf 16845856923) (lf 16845856923)) (node (lf 16711852185) (lf 806222407751811080) (lf 16711852185) (lf 16711852185)) (node (lf 13577380161132188991536) (lf 8191246158425383026700) (lf 13577380161132188991536) (lf 13577380161132188991536)))) (node (node (node (lf 4630683653) (lf 70926889492541) (lf 8781641049076476379150) (lf 4630683653)) (node (lf 101716705222793) (lf 878300893987373086) (lf 101716705222793) (lf 101716705222793)) (node (lf 1153027620096901296) (lf 9297933724652820332584) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9371950412022486253726) (lf 17181335680) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 113260302033030) (lf 141304359002337) (lf 8191345245313766752282) (lf 113260302033030)) (node (lf 131404458762415) (lf 109964249923656) (lf 131404458762415) (lf 131404458762415)) (node (lf 876621) (lf 9371846803936382615596) (lf 876621) (lf 876621)) (node (lf 9076843046387410583718) (lf 6936642379230459625480) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 85232590957989897477251082) (lf 3359035) (lf 8707745998485074772004) (lf 85232590957989897477251082)) (node (lf 466983) (lf 9150296715071022415900) (lf 466983) (lf 466983)) (node (lf 14698586323) (lf 9372062987713613070400) (lf 14698586323) (lf 14698586323)) (node (lf 110016382146554406048989228) (lf 8117234002149041668108) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1351717) (lf 3260781) (lf 8781695136252470034526) (lf 1351717)) (node (lf 35738221912093) (lf 900805694897848348) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853203) (lf 1153057303420731400) (lf 14832853203) (lf 14832853203)) (node (lf 1859763) (lf 81373390077966) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4764852231) (lf 141304224653501) (lf 103364025614356) (lf 4764852231)) (node (lf 128654538801314) (lf 1144021519011135528) (lf 128654538801314) (lf 128654538801314)) (node (lf 8412670172896167502018) (lf 8486403086197690269736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772459235) (lf 999906881429028932) (lf 15772459235) (lf 15772459235))) (node (node (lf 29139004497941) (lf 3547567) (lf 127555160834096) (lf 29139004497941)) (node (lf 62126769446959) (lf 1026943873429831776) (lf 62126769446959) (lf 62126769446959)) (node (lf 1925315) (lf 1035922479812231212) (lf 1925315) (lf 1925315)) (node (lf 62129454227497) (lf 129751499767816) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 51129237069845) (lf 3293509) (lf 8781532981377116962864) (lf 51129237069845)) (node (lf 2023575) (lf 6420241642551826022428) (lf 2023575) (lf 2023575)) (node (lf 16443482325) (lf 9372081006510169096264) (lf 16443482325) (lf 16443482325)) (node (lf 69826572574827) (lf 108861046964236) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 125906229469349) (lf 3539315) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021021) (lf 9150593952646429409308) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057693) (lf 1112516660705427468) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114389) (lf 8559982882616152113166) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 4899282953) (lf 141304358985967) (lf 8560081965106489327636) (lf 4899282953)) (node (lf 12685025453) (lf 1135014320159031342) (lf 12685025453) (lf 12685025453)) (node (lf 8486466154191170060422) (lf 9371972902526925963304) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307497681061) (lf 1112519965414375528) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7822230218758660702340) (lf 3408153) (lf 129755526299716) (lf 7822230218758660702340)) (node (lf 864788446912544936) (lf 138551552344176) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 13758931085) (lf 9298185929530488422446) (lf 13758931085) (lf 13758931085)) (node (lf 136904835899593) (lf 7305793433487435923464) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 121508719730837) (lf 3424597) (lf 9445615774628938547260) (lf 121508719730837)) (node (lf 12953526425) (lf 7895990175650529263644) (lf 12953526425) (lf 12953526425)) (node (lf 118211661586583) (lf 9298194966416557129828) (lf 118211661586583) (lf 118211661586583)) (node (lf 1076488969238724782) (lf 8117360102938608271372) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11745435815) (lf 3359103) (lf 11745435815) (lf 11745435815)) (node (lf 1564735) (lf 9372062967922403770396) (lf 1564735) (lf 1564735)) (node (lf 9298167940976811344076) (lf 1153019920428040206) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2039929) (lf 8117306060842591354894) (lf 2039929) (lf 2039929)))))))
set_option maxRecDepth 524288 in
private def p42318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0a9afc2cb26354d7616591e4a61f067c98752d389e6129c29644c78076131c26084b90c0a17fc0ac854925a6029a9adc41f11114d66241852e91f3278447c49a593ce2692482c90513de255a4c4c9e913114d5e227872509c54d5639387250f854d4e40888cea6a3138c9a7c7210e3e1f0a4bec1ef06520d8247fc8ff12f94d362598534a697009c27153498b92054a9a3c1bd04c94d163d487b710e54d0e4408780a683032c76b533f809a0a1c058533d889e1f0a99cc72326714cee39184e2a6730a1c92f5337836e07a299ac4f901554cce03280c0a663190c2f4532f8632074a996c02126214cae165932980ca4792993c32901fd4c961439250a647193c2995321937e0f2c4a4c9cd129123c64a788f0a63f0084060531d8ac218024c8c9f113214c6e39182650052138a98cd2250bd14c5e16593158e46497a43ac0d310e94c4e03280bea6231c8c132530f81a617240a8530d8ffa1fe431f530b89a6133c984c7fd0ff218d2983c3510f7e1af2982c4d5099e4c0e358877ea60300d43378219136f26dc22c52ff85820302485c9cd12154bf60db82a4a5f73fac0cf90a690b706dc132485190a2216c3e152f9850a4bde0db81eca5eb27044cb52f3862e0c5401551eba3d61d02978c5010e3a138a977c1f923914bb62788037014e47ac39f49c19342270231ec4ff016118e631e84d90c714bae26d84e10c6d4a063fc8419250122263fc8888a5d301242568464a5cf0e1412752e5903a1fc4449876510f54b8e18880f106f20ce2970cf5902c6436a4bdc97b09994a6e209843693ff4a6c4ff49bb93e226ea1c7c30d02720e3a96fc30d071d4b761a58347034d4b6e50089fea5b31fdc1c28818a5af16ec0cb813ca5ab0d5c21e495993e22562969c45725a323c44a78960a59f04bc04852cd81c20c8249fca01127d4b2e0b19054a593058c76552c784061afa962c95108494b0e1ab8134a58319dc3e152bf81c2423295ec1090a7215ca93fc7f724fd4aee1f98752a4ff0e1493f52b98fee1c0440c52b78fee49fa95ac4b30a5d4ace259824ea56315543e152958fde0dac94a52af8f7221ba843c41d0efd26163f787cb23c6202494d89849e9f05b4843493382d63d3a46fc8df12650c861858320a55b1fe44128884a55727dc4be52a9818e3f52953c07f13ad4a9618883e506ea1f9c19c529b9402278a4ebc3730fde4a6a48fc9d7123d4a8e31681a893cf27a44f352a18fc621ba94fc0b5247d0cf6188833ca53b2094436529b8446202494cc91f13ae27aa94bc3730fde0c2c3e681c3252b202418f9293925a27920d6c41f034d06a60d4835703594a4685590a3090a4292947c15f1e8d42163db886aa0a7414c0b19084a51b1f9c437495391be254a945c6510bfd24064f48900936b275c4da52898fee1f749418349103127663fb87e106f6206247fc9f711fd238647089d90f4523f693288fca50f24b447f528586920d1c44387b70d794a0e32e86be925b27dc49652819062222249ac8e1126a0d0a48ec9e9123926c650089b0a4ff1f6c40c49d593ae275293ec7bb06c1240e1b88223024a247c4eb8902a4f720943e152798fd60cea93bc7f9083a222444587bb05760d8293ac16320c949ce3fa876308d61aaa938c4b10a6149be18987f910621f0a19bc311066d0cee188833aa4db04bc04a526b880a49a6410838d861a0e32933c46b1dfd49965008984a4c7209444352618e3a497e0db825e98b706d410748fb939a23ea43ac5c302a10cd6188833490e321d43d388708d431edc34c469b8ff6081c33186bc887f1a6c3d486a0887710fc1a3843a98b3316c62a889b18b135ce6998d73116635da92ecd371b26225c6ca525b81a6054292cc04f0155495e3f48696a4ab23142098888a4a70e0c1275251809a47a2927c04b01554936219842d06c1492e2bd847aa49348bc33589b792be1bbc46dc8db136d491e1508505009a02b2922c9bd12b727844ad524386aa10da920c503009605f405551db809e476a91fc2af247b0d0c49389e9127111f6225847ca477013c27f80aca47319ac3c98d82a46f0a4c056492993ae24a2128c2030d81092e125834904a148d6105865d0d7948ce05f80c10126024408c841b0706477a918c2b70efd48be22084e90cd600d422c522d89d219ac39f522b86ea10e2914c5e9244f23b4912c9cd1329488e22084e90ce2010422c5221840e08143bf521f8e2e138a90ec041088211640e8921b92be24564d08914a4331c5c3a952178a3614c290ac5c909c5484e4228742a423006c907c28123d1483628c877ea417006c904c28f23d1481e010801b240b090c049520387060922900c37f087947fe27c853092c727bc4b151fd8042006c04951fb8f161cfa8fcc235012547de11e8092a3eb13dc8f9c5190a6147c63528cb6a3c3107c41291e091e727bc47951ef93de24128f6c90713e223d28f5c9c1134223ba8f4c4f90159479e475891393c2244a8f2c51b018114de26a84db0a5d14d629a84cf0a6d478e29c8570a3c31fe431688bf1111477e3fd820306c1477620c88310741476e27f8462a3b31fe43bb91d784161b0a8ead1d51b1a1b7c64151d58d8e1b3464451d38d8e1b2c6aa51d184061af2088c583022216ca8e7c365061607241dc831ea39b09041178360a39701cc24051c98cb61aa2401c7ef1005) (ReplayFast.packedGroup 6 0x25ec487813ca8571c6c38c94298aae158c3e1542785660d82a12c46f2846115aa0fc66f090a507aa11c96312ad5086337848b08b1507e22c86a512ae258c238541d8d0e1d4aa0dc41526f550663f2886ea82f0bec12f541589fa1a143a953ffa7fe502aa09c04d052602a2a08c23d011d4f8e01f93e2a81f01ac048540d910218d2a05c0cf02be04f2a04c8330741501e1b094058226045c0155403819e04f2a00c4ed107a1e5c3a2472f8a9600fc27687310e5e17ac4ca93d0a7ff24149e853fd803e02429fdc7bd0d3d4fe614093a8a7ef1ac423c53f592ae16e449d536b86324daa90ac52324294fce23093f18fd21a629f6c03d27d94fbe8f680b8a7db074c07386670a92119a9f5c4ed107a1e5c3a053e98af611e20a0c25f04c206c41c488d9121205029f3c48708ad4f8602693e0a7cb4edc04753e38e7e49149e853e1850e02a29efc2810151496627f9258a7bb0a0491d41c181ce070400a52ed83724bb29edc2b501854f662db897aa7af06d401553d582d200dc05353d38d021a543e153d18a961172379c7dd0de6197434c53cf84fa07b29e6c9cf0ed900468f785b9027a004449d539b8b72033c0a053838d4a11c29b1c47126871db4991c9cf12d14c060239300a60708d41845301846a023a97ec7230a3e4c0a977c51f08f54bb633d86ad0cc94b5e29380c2a57b1c8c98892fd04c14a5638a82a90edd4a16358847ca4eb08b411f8360a4e7148403880bea49701ac22593c0a4930c4c9b149b7888226da919c0652465478e3d79382a3a7122c98051c981364bb2088c7fd022142fe3e69294941f1b449394a0189164922167c527059d27de291932293eb195c29949f18a464d0a4f7c7f5257927a604f92d693c31fcc97749df82b649d24eec7f92509276e28e924a939b1fcc8e446ab8fe61aaa354c7f30d51115e220845688b7110422d445d8882117222ac44108a91166220845887230c341c8438b861a0e2a2b8c7f50ae121f63fa91e2900f1fbc403480b8fde202a402c7ef100920263f788088ae71fd42b947f18fe221f243dc7f110f511ce22184728283027c0a0413f813e04fa236c44308d911c62218470934f1b248e9413d813e04f218fc30b063d0c8e18583228173027405c446f888611ba053c09b014d25fe293939a92ab149485f494792aa251a490c955124125d64f48974926f27a449b494f93d225fa00ac94f002925364a7894c922f253c48b490f929e243a47bc94f11ed25c64f88970922327c4488498d934e26324c0c9a7130125be4d3896e938b27dc4ed49ab93ee27d24d0c9f7135525064fb894092472804491494b9342252a4cdc9cd141d23664f088d892cf27844b3493b93de24ea4bcc9ef138925de4f7899a8f47277c3d1497593ba1e8a266c977099925ce4ba84cc92e325cc266493d92f2133249dc97109990d0e49e8342927324ec1a1493792720d0a46ec9370685005646e801491b3236400a53b38882122c335803509d24eca9e5c04908c54ba622492e8a5cb102c97252c78ff64b1a931c7f924c54ae61c292b8a5131bcc94452838ff64a0a92ac7f924a948d63fd923484a31fec128522f891648ba240c44b090111e62258478a397112c8e548858ff22212446c7f91119221e3fc88868a8f11342a348198fee2062230c44908c1222e3fc888a81b70c5c06d433986220ce235fc7fb0d7d475e3fd91d68d871fec36146bb8ff61aea8e7c7d7239d47463fd91d08d7b1fec35e46c18ff61b0223fc44b08fd11ee225847a8ccb113c332445f8892117a233c44908cd1196224846488c7112423145838ffa160a9d2c52727494c1e3da9306a793146c9895261851249828edc44923b54f1e038852113970ad4060499f8ede18744e589cd133d0956012825502a94f1613e925ea787147c27153a18b824e829e0c047036e00aa9dfc4cf09b218029dec2b906c1273e4d089ce8d1319e434487c2a77721e43b752ff8a4e4bfa27dc04909f611242ae84ad08c14eb628193aca77301440f653b780ce01a41b053b58e2a1dba9d9c4592763491439f53af808602aa9d6c281015d23964a788e48133090c04bc097002e02629d5c44909f6157402a8460a7531c8c15b825ea74f13d432a853283e708ec1b041eb83e6006c0f553a580de0b34060453f8a7e173a9d1c19906c14e862df87c2a73f0dfc1ba80fea73b20442d9490793e2241a9cdc2cb26d94e6601280fea72f15642b387c2a68f1c949a353958e221c3c32e86c2a72711242798460a17f17240cf90bea7233d6c8758163214123a64f888e8a71f07741255365889a138a8eec44900aa118a8bfd179107a45fa261c31323b913065558ab711362aca25cc03f0986130425c854b0bd6115c4cac995139a257275cc0cd1d7142fe9b281509ea342fc7d281651ea142fe0b0816d217d4e364178888a71721143a05389896214d29c3c2c706c10b3e44182cf0f014d8e302860110561f949b143a18626105c1d05385a70a05b40b28f46a70b3d840b090a6a7071edc39086bf0f094e0627c8532a6ff01bc060537d819a3b7a9bdc31307414de6165872304bd4dde41f884522314dd639387c2a6e70a1c9b8c1b704c526ce4f489b2a6df14f43e1531d8c8e4c724edc9db0f454db63918780a6d7012c0b780d302014da601081eca6cf055c9b2c01f017d4d8e2ad9361a6ae)) (q (ReplayFast.packedGroup 6 0x3ec1889504ab835704ae186eb0dba31eaae1d5c119121b946c155c18dce1bb43708c78ab7f4edc04a55bdab7a56fc6a486e31aa956fe36f86e91a9556f66308c630db63172addc5190a5956e60cf93c8ab6f09cc3c58740ab6b063c31b55b380e2276aad8c1630b7204f2ad7d2270bc956b64ac943e8c13017c23846038c06134c30455ab89c2053413255a9873a0e7c4434117822e043404852038122024c0ff9202ab4f146c0329333262612ccad2c091012607fca5f55a3a44a17b2ad0c0432995565e0329596ab3f146c297559d90f21872acdc181052e02baaccc28123d2005cacbc2b523c956561c1824ca3d713c48f580a6ab27017c2375591908a17aaa05c5b92815563e38e8262ab1b0a3c91d558b896647d260fc423183d56264ca85eaab0f1274297494d929a2662ac2c90f1331560e47380a6ab03115c4ca85e4aaff0a2c057557d8a0a493aabdc4f9249d55e60969577864e03e2abac4d509a60e5c0aa802504c555ce02e846eaae3005c00f85c302ee138c0aa8257016155be328852eaadb034cab5c39702a9532e28294ca8eb31f2440147518ea213543ac556984161af2ab3c8250c4e4952092c02b25e608141b04105820a0492413c8271052138a251c4a300d64a12ab2c7232789558e41288bf10d555863e68808a5bf208c96f555f881a4deaaaec7d10bc22122aadc3e30871511e0389446aab3207443d55578fa20dbc1de92ccaaab01ac23d858d0121554e8919127107a444aaa8c7e710564dec1a3841524c20cdaaa7c4f327950fc61f892e282430384090554d828a0e82aa5d54b18c6317c3648c5caa97552c37186d71a8d552e6a986cd1a95552638b8754aa8f20944445545802e11f2aa1c4f70a594cc62db9330aa8316f429184e2a9e3110ca78553f8d4a54f637788db12d154ee415826285270a4c0585539883e2232a89c6532a2554de0ac8267014d54d649d85eb2a671c4c41b8754aa63151ca3f552f8c0218242da88372a5b24ec4dc8740a46f013491b52eb89b64bac31a841f110d54ae38b874eaa53247c49754cda99a496aa93c4e10ea554962e18600aa471384300552180da4932a8fc04b02fa02c2a8ec5550abe51faa8dc8370c095036291940caa331334a8bd2250bc554563fb8708a8fb1d643a9882728f9245e48b89c2a9e34e0c38a94f0aa2721742ff497b819e25eaa88d4830f854d462259350aa1f007c04a550d8b9206baa85c723242954262ac87c2aa0f1c5c3c054e98fd653a2a33c72328cd54160688360aa074f3449e550190564deaa7fc26d0e2a53d4a6254fda436073aa7dd42308b1068e0d180bea9f3008412f54f78b8e1c9c27154f5938224f2a79c0410ce21172a78c96712e553be2be847aa9db012c0b780aaa9d712dc04b531d8b7a05f498e54e983ca0cda989d31308364cca9a8c51f26a148ce290806b2465539e035844b0942276aa71c04329c5539628194e382ee02aaa70c36b1009537e02194c6a9bb198424054db8af6534435e8480a9b313a422b54d792ee263a9edc19f27b5535630286010fca209c3e154d3893e4a12a68c44b093e276aa67c8310832221aa66c41702a950fe01f943ea9970a6c05654c98cfa1a3c3e14907a44a133230dc9070c35531e14080aca98b19c48fd54c38c8e17faa60c5010ea547ee38a91faa96b012422484fd2796118433e942b296a50a2a5fc13302560d82a5ec50f127548ce23d923308f94ef605f93bd018152ee1bc8338a973520405354b7836e0a240f6538785864e1a9dec41b277952d62e684e2a96705cc06981548cf311842318679285152c61b088170e2107660ec802aa95f0d1c0d554ad8b7604f2a55c6530bfd4c9e0989326a74701b40378360a707142c9c14987833a4e8a2b8c5390ae2153c9558986a953014c27e856508c1529e09693b6a94b00840f74129826204a41b054a380a20cdaa47c44b291d49b6022926ca94301d41b0549f81a601142b0812f01f5527638e82830ea515d62ba8546a79f06dc9e7549ba54a07a22b4c50110c615a43035499837a1992a4bc25f04c607fca4ac41505a14a1628f9284a927190c2f154918d621c2aa47c71727855236282829b015d522e35a847ea823011ca08548986fa0922a43c2b104bd52160ea802aa90703e43f680fa88db142c352846ca9034b4422c547f8e3651f638c87c2a8f703e407d87ed066d51e63aa84e3106e16d42f554778fd60cf2a3ac0cf02b627a2a39c1bd0d3951c60f481ed0d220ce2a37c85d0ea951b6153946b8d461dfa997c54908a64cbc07e54698dc22d62a33c2cb04c951963338458a8c725c44ce541f8a16507aa30c5770a8d517e2e6839f02a94ee627e93b8a8bb03542a3545b804a07b29dcc69323b9040e9dc833881fb040c00c80fca8b317042e1937aa8af1c74141825ea89b1404348867f289951562e587c2a8a70b2c93054518a021d3c9b2c86310a64e849b287c2a89f08dc181544da742181430088532561500e0ad9402a8971c5c14a8752a82b1c741419414a8931414021828f015950fe273943e8c37267430d54478a420302a22c4852881510e280885d0e9d51063378458a87f152c22b543d853648eaa1dc8d711aa50e6412888ca86f1064418888ca5831a0c96054358cba1af2a19c4cf09b61d4aa18c90b099950be3338752a85b0ad4930497b8b76) (q (ReplayFast.packedGroup 6 0x11c8fb5735808e08f40db97338d0e07b2b98d4bf01295cbe35289b6ae5b01242579204ae57145423d572993ce250ab93c51d09c55c962589658ae4713dc299572181d600aa2f7c5ef09c5530638e94c0ae3f15ec24f93f6909323844f98848ae3b01c4a68533d889a4cf2b8dc1770b8613e428d9335015e006400e971982aa095e12b84e2ae2f1c8c13057158a2a124429857138892138c9ab872728511a36253868cae231c8c918468d8d1a4772b87c4430b6e142449d47218efe1df420f87210c5a2222b86c4a523b55c2e24494f0ae13199c22f57078e3a097ab82c5150a6154962819524a8130534a0454fda9fa1162b81c04f0aba587ab80c04b01615bfe28b8532adfb12a429854bd8b6e52f2b7dc48927055be638a87870e7d5bde25496f589e647ca8f1d1e326f55bce03293c92b4a4ca2b78c0cf13d15b5e28d80c28f07147429186ba8efb1e0c26d877ca5275b5c94994e0a7af034c0a74779889601d49eb47758eea1de42715565856e5592b77c82110915bb63e788210e66211a9c8c7d706414e169c29390add71844b1256e98fda03d4a5d49cd83f61d8c4e656e78f921b8cb72c37310095b8e2b08338adc3167c07c56df8102088ab6ec7c70dd22012b6dc1f704395b663e98320adaf1f3418f56d586ea5b4e3f38336ada303c40c15623916a1f34b1156cf846a07b2b66c41d11151fc640e87f0ad9726ac4f251e7a3ce0742b64c41d2a8d5b1e41187f0ad8b0ddc3f581df06755b0e2088438ad830dec19c56bf86f61f8419b56bd90be1d52b5dc8690ea95ae627880a6ad6f256c4b9529b8702230c94d56b5893214d2ad2c41b2b494b3e02292cead67082c16851ed91ee268a4f4c19713d247b4ae056b187ce10ea45dc423108222eab57c047064a08e40f456ad83025a72b55c5c32ad55aa643387c2ad3f170c0bc969ead4f0d849c3839304b955b60b8956cad4b01c401556a3864a08ec0f456a18afa1ae41b0569f872e054aabac1752aea02bab4ec04d2d390a76026829d01595a7614e80b0ab67112cad943cb88460f2ab4dc4f92c015a661bc8334a7d314749f456978af65852b4ac06b01255a4e1ce825cad23017c9c1568f89aa098ab46c4df00555a2e1609446ad1309d40535687825e025ab42c7e125c54da600b9368ad07008434d847cad03142c23853438a164d0c238567f808e4f3ab3ec6bb0d821edc9a3935706aa17249bd567b8086483ab3cc515093a01ac23e56778cba1aeab15c5152c5559d612e9673804a0552b38c04323d159be2b6876b0d4611e21e5c8410795538e28194e2acdb0ddc19a566b865a07a2b34c28524bd599e0389284accb05c49875663845206d40f45661853e1c74b25565f8d2219fc3e1499f817e03040c782a7133d549e2699526acbb211438a91eaacb70e5c130534b8b9a0e6c9a5565989ee14c2b2bc28926e1477627991dcacab141415180aeaca713e491b56018c965802b18c4b300861454aaa9630a667010c14591e8a627019499993132b495946275803b08ad593e25793caab6b15b4ada564d89ea55bab25c1b72c930e5c13156478a2a1944b15447180ba11c2b22c6490a5d590e0db825cac83115cb1fc9950bc558f64af89c10e7558ee32b8534ac73161429756378f5215aab1ac6870ea158ce279849108c158c627c9586ac5f03642a3562d89ee193c29655afab5e029ab15c4990a5d58a64ad8454ac4f10bc1198308aa271404a89412186d20482b12c10910f9588e1b58806a75f13e49d75621abc606baa45c0752915528603994a0a94703f406987e106f6528c07d561f89fe1182b04d60921e1587620f8156aa4b05dca92561b8a2a145c2c15619833e055ab0bc16721e158562de851d0c69119e0278466ac2712cc09785b2a73301449cc81f0ac230874b07d299101158360db81f0ac1714e42a7560988464382b03c6e313ad4f0e22593c2ac0b01c4290847aa7ef147c9fb560386fe10e29a5d34b02a927764ee8634a94b005ca5256018a2e14ba961c37f258610e2affc05101fe00940f755938a1a564aafec0cf13d1042e08580daabaf17cc3f2886aa00318b4681c41f111532ee65d8ffb200219ac8014cbb997619bc33890489977409c33690249927140c0c080b0877f0efc1e083b31a052d866498c9516c20e945b24c9599260ea41d78c9498c7575c63186cf18bd326665c8cb50db632ea649cb6319260eec64c4f83a26e3e0aafdc4c30f0144ee08489848e8b03d489d410f821e042c015473d8e7a12fc3a255f9a76e00aaafbc2c505920d82afac21518f157ce34b82890d394f0626e93c0abe3085418e81d2abdf4b4405355ed88b257ae90d81d2abd31ff43fb85acabcf016c02f8e92a3a7045401551538882474a89dc7ed06753db67b68f7aa25f09ec13c912ea26f44ec8a98275226d44ee137826b227557961348f769eeb3dd43388fb2abc7106c20b9310aab32074aac88491356280aaf0c55f27411e8e46f87a2ab83017c28680b8ab7b5704ade55df96e22db43998b74abbb09cc13682711edd53863e694e0abb71b5c5f755d9927e27caaebc6e90da6354aaeac6d10dce1bac64155d3902212dc2d855d18ff61fe43bd55cf80be016c77855cd8036098a7b6c2771ed9572e039847cab93014407c55c78cd619b472155c58dea4a0aae1c4f109d63992a82c05101fa) (ReplayFast.packedGroup 6 0x61d61ba8360b0e7205c2d853ff8b724ffac38c50f2f7d61be3c58715287e49149c5586d8ace0ccc07f47778eee1c22a81c7152a055616c339585281561ae97a873cb0d350fc4ca9866b0bb488c338827730b9619e2dc854b02be1792c32c32901f9618e2b6863eb0c31ff43fc8638b0bf09c4422873cb0bb2114c18585b906e152430158599182498ac2bd6e906721f9c3015855881e10da565c54b1595614e3fb85b0b0a313a422c984fa48a1d0ac26c0d10055612e38a94bcb0931c54285893ab08f1c542858970b08b09c4422952cb087104c44558398ab260e2c20d09f2fee4352c1fc8791ab160f6025817b051602a2ad1d5a312b960ee889943f20d160e606a8574b06f0fbc07e532188464c823a0c7150e814bde026828725ed0c960db8285064a07c23c2c5270ff21fec16587230f0960d638a878b304d4f3628586a5279960ce1f681eea79b19ac3c5871509d211649d889b712be0b549e6583192be270439e497b813e25eac17c67129f960b6338866b219960ae06b802ab0534a644025827808219c413693b0b04b0c4418a81eeb047540c30a8d90a8830104a20582182f602a2c0fc311062a1eb43df869703dd607611c822906c1606e0b88154b03304341b05817896e5cc2c07c1b7301d60564b19382b02700ac0689386b023030426b84db0a4a00ac13280bd0297044c0a5580f850a59aac06c285262d602e38a93b0aff7011c11c97faac1b0a14b0657d58a425f52440c88112fd4e2e138938aa6cf14940cf9366b01326e44bc876aaa5b1c543c5952ca64309c43cb883f26421d02c03c00f01cd53fe22094feb00b034c0b880fa8d6708c4359870eaffb06dcbfe5803864a07a20f9c22b03e560062e18606afff010433894c5122e073abfec397050a097262dc6b318b55fee19481e8aff327043a157f7851655d246ec94111b95efe04f97beaf3f1724bcf57f5882e06aabf9c67104da1cfabf8c2cb288d5fbeaf181aa8297105c0a581aaafdb05d40d557ebabc2180443393a0abc31814af08602a967170ca5957e9857a030c2088304afcf277cbf38169214d5f9e4ef905083b3079c0ec57e583d64a94184545b8032516a317c62f09015f8e0c6979f03115f86275803b02c65f74befd227014d068e03681a2afbb16e40b185e8afb7007c0ab57d989a613843aa53bd80de4ef2bebc2bd01855f563fd87fd00e21202be9d7d302da05a482f57d3a1d6059c83257d1a1e605b488b57cfa87e2414a0557cd853221a43a857cb9d763b64be4d43f25a24f52bd4c50110d25ea4be157c7a22605a483457c58ff61202be1c2992d755dee267977aaf83142cab957bf8b7624eabdec05d2ee95e8611997a0af770c4418983faaf730c5c1898154ab93044c08695c8af6f43240b1909caf6b02fc0cc93bcaf67246449182aeaf6314940cf80beaf5f06dcbd357ad8d4a5a02bd5c5cd28a95ea62708604af4f098ca0d825eac1b0144196960caf4b145424c8530af47007401481e8af430c940f5579f81a6055abcec7eb066d5e6e3d387b70d395e663fe811906c15e5e1fa814507f95e5642f9546aa2b1feca8a579386fa0932bc8c02123c951ce38e82632cae51cabc7c3d504c54eee28793baaf1b121422c578b8d4a5e263c688791b215e1e3f1869caf0b12ccb2c54eb848653aab6ec51b096a5962b2ec32d03d553f602094fcabe309ecb2e55b7807a57c233cc4ab0cf14ffe01f93fea7c713b49f14011813e0042ab8c4f12b6d32562819570877f0efc64a555589425552a0fc041283d536e28e94da8e5f132c39752958f164a52902c4b524094a4e1b59292abab2294b6e512f84e644ba631d5d518c555e60229578aab70dd4aad544580825112a10c03328415e0e14a941ca98b13a4a6253d1807e4f429afc52726bd42fe18590be941f07ec507573585125cd2bc0c4b5240d5cfe146973eae7b1414b9e571589e65c52bbfc4112c05273636389ccacc7011cb3146098a1a1822b63c4092d8d58b628b962cac970a14b25559b8a06566abbec4f9015d53ce27494f2aaa30f64aa8556186d6558296fc40925bd15d62e28574a63b140c98e53d589de4f529cdc15f2735278636689e0a76313a49d88458aa3f140ca8f56ad8a065ab2b6ac3e52da9595e38e9656ac3f013cb0f446789fe119aa4cc72529311d161bc874487e31f9c1f852ed8e3e4bb295cc7dd25715dee26d8754aef31c743ab56bb8a025aea081c10303d55dde2418534aeeb12149c1577380d612748fc577189365db2bb7c4f7048612d404b965906060c2429a84db081e580c4658754aedb1454b2c576b821a06babb4c6510a695d9e28b9722aecb145424e8530aec7103c168576186ea10f2bafc78b0ed95d7625a8534aeb71c743aa575989325962babc23d012d5d5628a849d2cb15d4e321959c813304bc04c575191121e02abbc1312aed5d3e3f5869693b7112c4ed574d856e596a843d0870ef55b3e02396ceae97197437b91d0a4db1284936566b80a259aa187c30f061600e40e8463d809e18f243ac17310e9553e254954eae9313fcb8a57478caa14b2ba2c4f50ca2567aa62c26d2989530e2de94c2ae87170c0bc8606ae8309fc1c982b304b95cfe38e839304c15cf615180aca49313d428b86492491591e27a9646ae771a943b657398c9214cab9bc6412b3d47e602391f8a3ef)))) (q (q (ReplayFast.packedGroup 6 0x4f0cb4091191c4e389471486a7078a0ad40e991e5042201bc036924d060d5d1e0ac809b220a52f40b19107261e4292ae4c51b218e142c26290c90bae434ca32c4b12c75131627a92708337099c13c819b046e63da0cdc51b2fd2384470982b523ca51941814011818e13147df80112f923facba380c7098a3efc00897c91fd613d4c6d8fe903363f8411b803b09d6641405388e711d6258c4ad96810d465722c82c2372f923fac01d815902ce056c7f28fd50522642c18486670862602c7fa58db89365c120cdc0c703365d1ec8a8ff2833719c4063803b320a602c7f48ff509361454ba34011818e37b46f784eb01361104133827904f6028c7f08fe5046e55940db962706060c247f99741054e0ac4218871506c23fd43c487791fd2142c9a186a32b92257c4ab89cf12c661243b793bb2f8216d443b8fed0ada145c31a863f0c92063c0cd8feb00223f52ae4c03b09d6116433399108ef306dc24d85150a622efc26a83d331811316063803b09d6636c3bc8fe9098a3f8411b80512b92029c475895b321d646625899178c9614d2c8ac4f5322712c48f9591189621c2aae4d5c92aca3fcaae4d91112ae13ac04d84410e2a61242da815900a200ec13e81b7301e4f3c0f4830306123f943338329081e05b4c2895c908716446028803b09d6643e22c84c78cce4f3a262c0c731b61de47f499051fe61464911895712c619c401d9711056e1c8c3518471098a1424c288fed106e27c47fa883d1fd613d42de8649098d641601d84eb2446258447880a702b2255c338809b08821c54c059849278661447fa85b52b933fac41b865531ad1de606398db1bda37bc01d84eb0936145429898c709ea3facc878fe1046e1de405388ef11d627044ad84590cce5974b1d94911fca3fd4c5d8ff28ef3643c7f080511bda37bc0ac816d02c63f947ea8291320a0cb406981512c4e106cae48778b21f00ec275922312c223c4053816d02c63f94ab68fd4b1b709e413d8fe131b63f922bfd87503dd0c06333823704fa07ac18893cf00a206dcab295150e161c4465c87e106f61ccc0818cbd2e824a941ec830104c60ac426d87250e4e0d848eb87c30afe11eab9cc4f52e7161d61889874b21b0adc988590b8b8608dc0f5945b02aa0f3c184546580da47329b6c2b726d92126028832d2cba59ac01281b924ae040240fc95b28c914eeab684e12cb50f1601d84eb12c223c4053895712c6026c220871530164f0cc2497c130a2207c29d87d3078a2122c84c27d0605641e2d1860287430e849d4590585220c0a62dc06f18b5640e3339368a5a32564a324f0fa5a23c942428f0ea5a3122c96843a185824c444bf827f10620e82c80c27d060963fe189831504c94ec638a866b0f0e4ec2586cb4d00f62c32c7ec7b7111163ee24c847cb17720fcc5d57a185225e82c7cc1f92c230dccb0858f7856a0c0a2ebc83d007613ac04d84410e2a1e24c5d91eb137226f449d895b0bae5362c7ac2b527894b4624391aea29b19c4335914ca30313ac9ea92d127a13bf677e8487230163ce78980c720754b1649692c4b1e3144449d55198a1e5462c77c83d317563b611b94918d62534c28f93f729221c3c2bb868b102e4d3c84394a0b1d709fc9d440e992ba23ec074470d8d3e1c32c74c02100360242c73c4cd31cb48942f558e3854e4eeaa18c09b0b7650c4a3a58e1a9a24fa400b807300ea1fec0f496a306220d82a8cc83d0e2a13ac04d84410c8616dca5e95191372114cc6c58df8f7221aac6ec67b0d5e5262c6dc237301d59fe11a967ea7eb0a9cae04db9a7ea50fa6dbcdb91b6e0d82c65c4eb107a05a4c654581a942160424058d98e2a1e2439d58d789ea1812c6ac7150f0e1ceac69c79331a320fc39e4f4f9e9e424ac67c27f096632d2c62c27f056e4ea417f81b13189633624e86beb1971cbc39d58c982ce05b484b58c789b2134c29858c5842260bac61c4d50a65630613e8262b17b1e2438a98bcb17f19c4c189222b17b20fc0b391eaa923127ca4858bb8f121d02c5cc67130171e24c0558b782ce029ab2ec2912cb962d63fb87f911a95a8628f88d711a6205444194a108f65a8423e58b3a942276ac53c7150f0e1bc439d87ff106e235aae5c7150f0e4eca3bcc77906c11d0e38a85130bb3026c4af895712c2270449d88f10e86176405348138a3e1ac440995cb314e4732c58d7ab02ad62be3518608abe305b4af858ad8af6147431b58abb14a1f8c38858a98baa24ea942c27f0609204e28f86b1250a1c3cae5807510260d84c53c2bf11061df2c52c7110e1e197434f58a38ce21d0ac50c8110e1d627e28f86b12e21627626b84d10a654f0e01d84eb12c223c405389570136110438a98490bb261429adc44b27861e04aa085c126b54ac62af92b0b13701c423d546ba20a121c23882cb28d562662e181790c09625e88c94bd224162564088710a73b195c9ce5893808a5bcac48d7d500e2112c02292f32de55d1e27a9746a6eb09949a39374b11f13d4a615481814e199ca40558382b661c4ac1588d872e52cac45c16121e148b638a8787245962263359888af1b13ac01d866b2f196226275803b0f0e621e242972eab23152c2db9590b10b05a441e91eaa64f014499358838a125efac40c06523ed61fe22781b9005561f610586c0b0f7160c2d458798fc61a7ac3bc72704bd) (q (ReplayFast.packedGroup 6 0x56c3028ecb0caa1924bfe8ee331c63b6a2ebc01104ae55947708da51b52603c2eb821131123b5a180c01106023b72237c41f0c690c0623783008cf712c4bb4430184ae08dc01d84eb04fa19ec05388eb12b61164333936909620c0233dc257046e004433d8ed92f9605b4c078ed28cf7095c13e9565046e004401d84eb1d4a3b8433d8ed302ce3aec02893cf0cce0c3c22c446f802211bc76e8267289e095a237c2a704f6099c12b801109d6026c2208ea51dba3b4c11b9565036e59ac7708ebb0e2a144c051830908623b8c3c487791dae017c3a1819b1db250fc4af8957139e23cc4b1893b297a4ed4ae0846f0b6a3b6c43b818f30c51d0e26d85172c963b6ca188eca8cf708dc0db966b1d7636946d4815902b63b2cc85964b0b860e5c345867b0e4e055406c87c28d4f09fc29d425784ae146c008803b09d63b3c13c922312c223c405386a72762066c76c816d250a3b4a353c0111dba00ec27580111d9e09e4911896111e2029c0ac86711b4a36a412b851b056a4f1c06191e51dae007c010802300da1d0c77095e3239a1a9cb8c47438076602c9e18ee3274e3b6212bc25700223a94008803b09d619ac22c8ecf04f24ec477082b70a32258447880a712ae258c36287230efe1a8c3048ed70d721d0c769816702da058475d8ed91d9613d443a93a726b51d0e13f98c5085e0934181425784ae004476e8ea51d9e19c4911895712c60c3c7708519313e5c44c578ed6861f00ec275896111e2029c0ac89570136110438a980b0e86144cc288ee31db224ec41b84f50caa16d43024257802209e47674011802248bc187825711ca00ec9d884eb12c223c405382b523ca008428d827d250a52c2472c26704f625f415a91e5004201bc036956521e638e471e88e492fb09ec133922f12ae258cbde82b5288e47948748e211c460084037806d11cb5a9c119842f05fd095e008830f0a3602cc917896111ca23c44ab896312be2454335803b09d625f49d880a7056a4f1c94280c323ca007c00b802100460164a5895c902ce05b40b082570e46066ca35910525f6142488842578a365f4483690af09ea52cc2e18256ab930564861821903a6020c0cd8319023e03e4be954b1a752066cbe85285856a09fc8f2802100de01b49d48e391c7a5a9c217830492fb48bc4ab896304ce09e415a93c723ca431c01097bd27524342187c97d018e0c3c7f08ded1bde48bc4ab896323de00ecab2827d036e3fcc12e93b12f7a0e2413d8fe91fca5ff47ea85d71f7e591c9cd8fea8baf06dcba0980f044e175a4bec0c7061e3f846f68def245e255c4b1895f11b62704335803b09d6026c220956504fa0ac41598ff30e2a4ec43c397bd04f63fa47f285d71f7e591c7f598cb297a3fd47f684310c9e0c2410898a68baf112c0db8051301e08cc1b094a130990c3e063922f12c223c401d84eb04f208649d880a7305e3fcc0d885190e464ea415b877f04fe1a8c7f2915302da1e4c7f593a71fe909061cb965b04ba1384b394011818e00447f78241056a0f14889830f2aca4492187d1e5002e0084037806d061e511c8848e311c5e142c2eb9127249a64021e2c51b03350c3e7188e2f04ce09ec87796a70466600a120c51b1c6238bc01d84eb219a09e4911896111e2029c0ac82b50186479400f801700de066c88997c702c605b485590ef2aee261a0cdc4f50ca214ca008c03b09d6004428d819b048208dc18783c5018647941818307003e005c010802300de01b4208857f0cce11644b088f1014e0564ae486a789ea14cc32494b0878b0ad4008430f848208dc27580110336146c01d83c5061e030c8f28303060e007c00b802100de01b414884110afe199c0f2845912c223c405381592fa603e4a32977e8aff54542bf430f878a1c54008844109d6066c120830f007664644be86a70cce1164c0585d928ca4462353c011057a0ae415383c50e2a1d6c0cd8241061e08dc28d872901425454258963b0e161c4435191d7102e20343df87b706c221ac03680bf2f6a044cc3f80510d4e5f9c0c2934317861ccc5dd4e01afa657ba1e2c3c5002125f6285850f220d18a60289825004201b44be430f846e146c01d84eb2faa126c939944731b6626c29a98c705720af427a81190c5206ac1878e01014e23ac4ad84590cce162c3884e0182b25f4cbdc82912c4e261a187c51b0936626c93981190a6a18a42c29447057a06ac03897d50896014406993270249090627580110336146c01d830f250a19c4911895f12c2245447888e5014e056415a80c323ca007c00b806f078a0164b8c82110482074c0418319023e037c07c8e031c02261cbf35719a3ca01b400f851b01860c0c18395c988220564258963b0a6214d4c6384d50c9606ac0aa928107a21e04be854b186060c1c20881ab0b865c62942c51b007613ac7088e1321a20b049d292ff018601b41e290c9250a258447880a72f6e05b40ce8987218647342178306a50b384c708803b09d6116433384b10a6213543c0841f1c4f4734a5843c58a361312187c44109d600440cd851b0076026c38a830f078a19c4911980b12ae258447884c5014e5f9c0ac97d312aa625c21882b525091a9e83197c922090f1682d84c52f924322187c011278e1c5422084eb0336146c01d95c90ce2488cc05895f12ae258448a896311e20c3c05384c52e8e) (ReplayFast.packedGroup 6 0x4924ab6555189ee099c275803b1fd63f5438e949d0eaa199c41b885f08b23fd44ae92252fba4cc4320945faece3fb2a2dc4f72ada527426c87032cb14926a2f924929394c6e159973ea5931724ab652498b964b02700c8690a021d5a6a6c71d2f85156e2ad860699e74b2476c4c55b0721f0a05bc71d01fa55441318025016d187e28985bb032e5672085cc7118ea228462a40b7803603ea008c0b72b2e004205bc03b09d65724924866b08b2258447880a712be27049d8810b2e8e02dc679861f02ce5594836461f821600ec27595c9249219ac22c896111e2029c30f8cf38022492408595c90cd600ec9d884eb08b2257c4e0896111e2029cba3966b016f00ec27595c90cd611644b088f1014e4ec4008810b016e5f4c27a8cf302ce5d0c8364cf3821600ec27595c90cd611644b088f1014e02dc30fd7d309ea4ec482f90f302b6146485093a70a660adc9b685c30c924a0498d40b7807613acae4866b08b2258447880a712ae258c9d8810b0c3e182435180b71a9a5f4205bc03b09d619ac22c95c912c223c4053801102164ec4700872908a210fc05b816102b213d4679949f215d187e01d80112b9219ac275845912be24544b088f1014e38043948451087e011408593b1016e05b430f9105221a13d4679d45b23e5187e472849d0a2a084465a82fd1a4e14c41dd84f503a6432205bc45912ae25dc4b190f30a321c8c15b936d0efe21dc351860921d201ac24e853508f633cc320856d0c4e02dc05a861f21d95d1e7f28ff302da14647f593a731a63fd2ba1c4b323e559ae11a9284a49357240088e0102164924b3590692f92444cb8cc4b32ed159ae700801102161ca422895f984fa57e2924ce3121de13ac01d982d08b2258447880a702b205b40b08167222642ac83485c310ea52cc0698045082e49240d7834b024e51eaae4c0112b2e09ec13c80111c02042c275803b2b9157e611a80470dde59fc0db81e92ff61fac34b87b1089e1edc32f97a704be034c15995f8ab933f9487790c30cd659acab2845900be43cca53d81512ad38460228093294e025a700c011048612d429a80970b4a042c00882431c22011c25a809726b6481403480672d56099cbb995c909d600ec38893950cce47cc22c84f51c015aae37783030612103c9269602ad2b09f41598302ad0f0d8418083072ce7104c3c0566baee643a2b2ec15502a2105c0d753e5896a47ca708ce110022042c275803b2b924f94911896111e2029cbe995ef896a5da29f2ce11002212d49f28534ab93026400854b1896a5a1aa40d6bf01fd0c0615d83009c2309e4085827b2185212629a85a5012d0c3e14884eb00761144424965d02b25202085ce11061e0a44008872908a2042a708c30f05223844008546b89ea513e259853092fb05c492d430f92fa0044187944ea8b712cc008544f8e52114421f982d319d4f0e28b863e92fb004425a84510e52090c04b853512fa4f0a9f2d05b2f92194486453c3802212d4121935b012e5e0418784eb007609fcba08cbd060632e4158873308b2258447880a702b25eeca5f4099896a02629dac429276d4d6e3fd87f70e1d1bbe188831503d10c3e00895970022099c18786ef08a21ca4362810b846a603c08546ef861e1b143948451087e00ec275866b08b2255c4b1895f11b609e437780108bf31c8c8f985352e9a17e40c246ef84ce3f84259935b04221bbc863805f0c124e0c35190d11a9b1464b8846efacf2145435186ef0f0e1e4c39b853521a2434c6a688bf26d94d6e2598c5d26b6431c30486d31a914d6e472801b275243443c38d48a5f7011417f808f025a049c043836103760ac49d4825f041e1c9435d42ff856610a417f528ba50a08fc25992cf00425d049db528589665a1a472c49d2d290c3e13380110e52114418788e51c22042e11a80472cfe06dcba096af03d20c4419786970f621ef4227865f27ca4edc015964b0215472e25991f89c2308d402384b52f02481418496270a6a025c0f4806900ce10a418883610b4a1fec38748e584f243340088267096a090c184842911c925f62d298aa91cb0044121809704ce0c0c13c8e131c221de615894be861f00441338279061d16062599600861f01141878235301d0c3e8668e131c22090cbc0920506125d0421793b686030afc1b04257856e0c0a008c257002213ac01d83010cd611644ab8963061e4f1c15a95651dae4794770805927050c3e01d84eb060219ac22c825700223a942c0830f2aca3b82180c25700220c0476e82370e870ad4c8445d782f25aaa2e9c549311d160613d803b09d60c04335845912be27044ad89570d8a095c0088729013611047528ed32aca3b8438a878731aa144c41b89730b6a175c75d87430b02174c76c98cb297a16e47718edb1d96193cc61964a8ba7114422084f526ae495cba1988f1d9661c476d4581802209ec76985d71d7616d4275866b007611644af89c104ae559477098d50f0e1c541338957013611042c08ed9319652f42e98ee31db6193c6b4458184ae5e8400885d71d7613ac335803b08b2257c4e095651dc2635441b87870e2a06dcba08da51b52257447d89cf12ae1b1422084f526ae1de4472897d0422089c8e8988906c23b5c8e5858102323b6cb4f98711d9525f60f5945b0632039c0678ecb02f255aa472c4f50a924a2a3bcc4f502b2))) (q (ReplayFast.packedGroup 6 0x5594b3f91290cce53ecb4845f98022526a213c6a32e210e2e97d82572516099c06a801109d600ec80e8275200606dcab2967f008e08d4825866703d211643f589572976258c980805900d64e0c819425781464a2c13380d5002257249818e3520d638ccbe89115287e255c4b18257046a5dcc885805f270644a4b1383030602019c8e54257802241ac88a943f12be236c1d182670d8a114405082d3087e433c3378257030a04dc1cb84b30bf23454894838b1a4e10c4895878d1a910e2e200838b1282254421384250f1a20041b686f0afa3004413384eb007613d4be882352ee6442c02f91cb09664da48f986672252529ea538458afa3004413386c509d61144050843f219e19bcb2384b322162eec2fc805f283e44a2be5d69122515726ae48ff0af77017ca0f57b783861bc2b0bd61720d55ea62aa8546846716f4c5642278466089c1b0528b80224c0c94580c72cd63b7ab49c2b32d255dbe878816d22294a2e008928b293743c413a90cea5174c0c00895c91c6a38cc945530380223fc212bc4b31775035606a825729364c0c83497c922254c0ebd4949b2ede095c06a8267014641a46a69113307613dc4ae92252f6e43bc13a930321995ede27582670a965edc27b84510e3a156c3aa90ab106e16e42f557b78ea250cc41b97230c8217b2bb3c64b2ecd526eb8c97b6a6071c7411a8047260606dca4d8754af6f5ea412b8d4cae5701ac24e972aaf53095c7f7576f84ae1c66008912284af0354275803b0e32095c12184f7096a636cb2c91f50a6a025ca2f8267053259d4333845912c223c405386512fa559d62d28710a8bf0c0ca1986770b4a475c38753f5852a4fd23bcc31304c5095e38c80d50ef2031ca2f82572f9600ec275866708b2258447880a702b23aecb3a963484af00ec275945f0cce11644ae922512ae1c6434380d50ef2031c27b98db0882026c13380a32ede3aec76c8ed71d9e152c28682752a6a3b4c2db82571db61c0cafc576f8e32517c34380d50ef2031c76782750e3a5f0c769545faf021c623bcc4eb00763efcbc0866708b2517cbe48feb007613ac4b088f1014e05643bc96758ca25ea2a2fc03b09d65e04333845912ba48943438fbf09ee099c05196751fc23fac38e82750a961d547f2883710be17b47fa86410c86517ab3acfe10e3a09d4be18fe4ac6b059c76953f5846e1a1cbf296348ef3059c7f2471981aa004497d84b50a6a1c6483597c90ca2445238cc4b50486025c9ad801104ce0c24181840f1c661de21e4c01120d5049e1cb967481ab13ac01d845101aa0f249fa976f2f02199c22c896111e2029c27b8127222605b40b190ef21560a642adc71d0e31049e7188e2f02b20114790855b21de058485580d3296621d420b81af0696019c093930128f55ed6a9d97a6aedf4fd46a6976ea7eb02641e4976f01aa13ac01d809b09ee5ed433d97810cce11644ab896111e6258c47880a702b2636c76b8ed90c12058c0b68ecb1da6034c14c93f51db65c3c25891f519721d7477053f58a2e1724b2c81510e06063c9fa8302af6b031cbb757a18fb621ba2b4c6672f01156e280829902fe21a4be697c30ad25f6438d855b2cbd5dbebb78feeaf0313dca4e576f8792035427b867b09625d0cb2c963b23e63fac7f68ff51fe6567443c8fe505325dec9568cbeae8f05b47f25743896257e628b864b2a855676275803b28b705b4bef931990824cc28a5c7130e9d3c8632497669c930c043bf4dfb89c2181a1e4c01125f6026489142ff8c9662b206ac4eb0076099c17f8e492296014406a8235014613dc18484212cfe199c22c895f1296595c38e81b707121d540f4883706320f2206acf211a9a452c0288f211c920bfc1d182671bf237ecb2b871d24c206dc15884f70eaa52743f1882b2cbe4cf4bd380d50b9600ac271851500ee046c2ac8546a2973c8417f827521993c8672482ff0746099cbb78e491e42392417f82752296031c767514b9fc23c8602882370d0e4f3a724c2ff04ea0e8c00884511c9241248a595f9018e3c82724c2ff04ea0e8c133801125f6011412184b5240a0c0c184935b012e01a4033840f06fe5aac72493b6a5f70044ba18ff0a4935744b434719872e1d5443294728ad321a4be697c32fb21c642b4869c91cb12c42b08651277e593217fc26705fe23948778e1b1c32090c25a83030612103c70848e585fe3b4c0638fe485ff004422882ff11ca08fc11a8099008a099c7178e31224613dc38e949d0eaa5e6c3f1869d28e64cf40de8393276e613493a48e5808a239404c82671c5e38c41848429085e4edc97d8e1085ff0bfc7f78d4d818e3b7217fc26709d600ec924974709ee35340ac817102fe0bfc0638ed92b3a3b2a6a6d74709ee492413384eb0076353405182ff018e3b6438e949d28b61d5433387010e063b2c41b885f08b22efc5e085b91dc62574458931885ff099c12bc4f709d600ec38e949d0eaa199c33b8683106e215442f845912ae257406388f312c6489418182ff04ae636c76c8da51b523b5c77182a724c61f0cae095932662063c2b68edb0a2e171431f5747a4925d0e00895c9818e3b7aaa8d11502c642b2a88c1bd021a5442924c0111fe249240ac817102fe5542acec71d293a1d543338703106e11644ae92250a6a1904bee524980223fc427b8d4d014655446f78ded01a6) (q (ReplayFast.packedGroup 6 0x11644ca85e89027127c4095521a5fe4e94a905971851e1c7405684e300365024131596fa812138acb6d7b50ead65ae27699698e2a53d48fd59678f7a1a62150c2a10ea5659625a8530b2c71dec843938caae31c54ab8596189b61d3acaed95d0021657e2d29394b2bb120cb1d595b8a3214ca2b2c95712c65dd2029c0530ac9656628d935d0e460b2c010802309c6030ca049310b2af014cb195955893656eab81c4a52e05654e32a8534b2a31294b26594f8b0a11e2ba6c27f2e991756335871509d211044dd895912e21754c6a53fd80324ff29b8c28526e1653641e97e0a45305a491493d4a2c345848cf91a50f3245728b0d94d22b61e4c8b0594d8f2e1e548d1594b82da268a991d69126461db2adac4d3099e5704ada95928edb1e1c35287150a161db21e9c3d304c560cec1981eca3af475c10587bf06c142163f190850d3d44de00c801f012544be8979136b29309ac1399144b28f09acca2c6712301650e20a8262b28364ec92e993fb27664fac9ed94124ba64ecc9e5941913222844498d3cb27f22b46cc593b91662274c9d593d9132224469c593b9152365ac9cc41b2f3134c6448889b1a6152ee44c88a119553dd601d94ba99b333647ba54bba976029ac9bc26b0192400a66dc66d1ee13366335866f1eed32d666c8cb50daa336a2b2c4a50aca4e4ac9ac44b02ee170c328981509c63254a6a866108f964ce03a98a6b263158432885c302e618023b9c7730416629ab9bc4832e6d606e2e6981aae4f17242259726b25f01ac23e974b012564b600b8075286a118ac95c17b249d64a638a84ed0f164e2ab22c5172c8918ee0cf863ab24f02b400d97a6b24b0a8c42f9548afbb13bcbee592382ea5a72c90c2070cc61afac09c1b73025538637494e084430c7ca948220b23f0da4070832297bb2f74137826b22712f768a8827522612e66349954e96c3033486a43bf97f62fdc44d8bdc87732d841df83b9171a0e9c5c743b987720eb45cc591db23a647c69788a11aed647e44f88b71a7d647645988b1113234ca79ccf8b1e72057c7a4591b8a364e9ac88c0c1083602fabe3d7c71ec9643e411838c8c5718ac31184e2a75b13e4b7f41158a86045406d4293809a0a4a62bc1772759311e28d85329887311c17a82e11885311e62382dd18ad64362068834b21701c4290847cb213127c358870e9b4300d401f8da0ad4b0c5418b844b2d49641618a831328cd6406146958f862a0c4cac758f78e9a1a7ac77c1752a19638e145923ab1b71c7418a8313051e098ac69c43110e5633e14b8186af730c54189990caa1b0d3c1a98313062e053ca8697b88ddf0a5437758cb893e01dac62c31506260a0cac746ef846a1bbac61c2c10a4e1c5c3bf58af82ee62ba9b3c5c926cd5f4603297d0976f2edc1d88b989a0b210468258af8b865ee2c0dc0d30736606ac55d4bd11cd629e33086bc824f09fc09358158aee5ea2195c32b0d1607aa000d3b1245a0004c0a89b8939f0944b3b869b03d925a64e789689393012c4e4589f8866235a255c55d0956587ac4dd4232df55ea606c97a8b0af0de4c2b589789aa63d2a5dd4bb11d5622e06c8574adf70174b7d5889856a09fc1cb825c8eb3279c3ac531f872e596c12e84db263d54f6243866f0d4a0864a9e97bcaf3f067cbcf586381a6606ab85c05d0a165c2ac28c4ed31dd6136866983ba45e508cbde582f907a6362c12c27f2cb5608687e980b8d4a1e1c24482190cda54f4b405575852e55d2c01c39703195ff61b9821c824f170c0bc8126867b1f9c19e57fb8a3647fabf2c4ad2795500e48b873e8c3716ec30d9402afa3112402492f2ad1312cc96749a380725a22487c90f134551be26d84cf28dd5f2e02484a92de55e1e53081c714cd4076336901caedf00e401b9072a3cf059c18e91e7014d272614b98208bab175422a4967938e27244ac896708b200049c157478cde46ca0d1c52503455aa62a585b72b0158d63339432ac2f1ec434e55eb856a515aae4c44f09a2137c3aa97870ea51bbe02386eeaa2719bcb9754bb92b61172a4fcd27031a0542a4dc599012d51eea20866f2bd542e60ad90b8a55f12ccc4950578f564aba829d05302c205b482b53039c6638d41b052fbaf3a5b4c3a8528ba4f20fd24e7c9cf0ed549f62b09512a4db04340d551f184c20514b2d947aa03b09e438a878723912186430989890af215cb544d2782ae05441e983db06111c363fb87fb0f4a1ec43864d1584fe097a4a8c7af24f91bc6b1a8eba8a775d1c7f5430f98c635546a886d718c1095e06a801109d600ec12b830f26064bec259853b014e239c475896312b61164a208667219e011c11a977323964a1404b910b004204cc30481ef06721a8c3f0954a8a770564b0b976f293e14ea2fcc06b24d914eec4590ac87932efc36f8b4c834312642e482ff13b60684a50430f84ae035436280110a764bec11a830f0bf20f24be491148bf35dcc3628291002213d488591cb096601a48f986c123e244a229dc25701aa1b1400884eb0076114421f92fb260617e4a20866f12ae258447988f1014e056437891152aa25f2429d906a900354340aa453b84fe0e5c29d8cb527ae0a9c24e818f2b82442a378d44112ae258c27a96470966442c8f997ca8bf30044867438b87da03fa12bc0d5002213ac01d825725f60e2c2fc97732216) (ReplayFast.packedGroup 6 0x5dfc17e9457041e06bc4f8967cb38706ec07580f324d207f410691d5b38247546c199c31af9643e1bc84348c6710341bc8633086962461bc831108965284934464d8bc2177c5644633881a0de414983370f4a61d43d382b12abe5a6407996d52d7e580c3199457035e1932c08c20d24d1515e0dd94568c9b0ac40dd840d0c9a03c492d84dd24d2680432b88ce8c9b03c426f84e10c9a49a2a2bc06f3021193603781af24b518ce20682932d32580c1bc83370f4a61d43d3955f01e25e7498785c924b618cc11798908c671934b4c812f03760ac4a2b96d52d7e5ba446786330b52120ccea998b1eca095ca04cf05018e409259bd7fd0f8e2cda94ccc5d19021b2c6304c5d8d9a1b946a84c5598aa317436986eb1a8d317662a8c5d0da231da62ac6c70dbe1b7462f4b37a532200a149c379081a10d40db827d05262544158987685270de42068435036e09f4cfd8333166e0a4cb748311340a077c62a8743035d3156206960318aa1934a044c5586f2103421a81b704fa67ec1998b3705260c44c3a933d0562643c9e2872518a95026b74840d06f210d459b829328121fe43fb835d062206dc13e99fb06666814aaf9603340e57ac38e88cf035e1d2c984972709ae49a40978076b40f5ba42068379086a2cdc1499409341206dcd039602b4134efca919309278a0ad40d75a078fee09f4cfd87f9066621cc4675a05886a09f4b01810305f6089c93093c50fee1fe4d0288cf2a4621cad02c6572c052cde1bc92e301e21fac43ad67f02690a4e1498379081a10d40db827d056267ecc3b8b372abd0a4e1bc840d086a580cc3a89510f4a557c19c92e310ea496c13e84d30b920a4c5e89a0511965f646e48e291c6a386c13d884516e968161498bd10ff21ff4d01cb351c592f466e48e2902da386a59bc35d06660c4492d84dd1066172c59b92690f8607941069498966f137427092690412497a59acb35166e2f4430b8be2966f184c3088bd8966b2cdc59a860f16850ae603782b90179680600f820d02a213642e4877f286d67fe27684f11f2167f6084837313092dae5b58b750bb62da2cfdc379067204d43f596ceb21f10340db81af029610d403795970056014409a572183b25e72934c0f32e4107f610081fc928325049344925927e643a156c40505ae0ab41c6894112494b4e32792d2b3f320f499859f78a965602cb7c44b0a4265bc93959f5851e43c2cf9c2670e5e056405759f189d61162cf7c71d0512595c0db87530eaa1a4433f97b510564cf43e185cb09c567b606a8f8cb1871c5c9d282c131865714061878123c21d3acf5c51b2e455c5e15b971683fb07f401559e9850e4dcc26a80acb3cf20b444254b1847a52c2ccfc671333d5a260359688b3cb00ec0b694b8b3c713dc3aa59e183fe0b4291ed23d0555677e2458010a43f149c90f5615894e5bd20d6c6470b7a15ec4ed98ad2c2a01cc0d6552389aa548aceed281083e06a40d7938d022605520e9c5fb07d621c20e6c71d04c100160e980050399676e41997a6b3b319c43369192b3af195cb1559d58096483ace9c4b32c7567463258532b39f129c90b59cdb37243f2350c7a70d41672e3de87b70b9d6726c7289beb38f1144c1699b922456716209925532b62232617c7a70f6e1a7a60dcc2b18361d9461759c38da631eacddc44b33756706ce099c318f21b2464059c38dc61b5c6bd59c18dd21b3c36d8c76b37f519443859bd8a3214a43888707045e1b0acdcd9b9219e19bc87f59bb8a2a138acdcc66b0cda4312cdbc8230eca21ec3ce99b593aa281acd9c6e5038e4332cd8c64f27595c060bd9700b35f0d541a38246b35b032c87259ab8516097acd4c7810ef6082c35f461b832e186acd3c4a52c016696259969ab347192c9d659a189ee656accfc2791ee966762599644b337157ca6157af8e3a5ebacccc02502ad52fe04b809300d252fab80c50505465c02ccbd28126216656166898693a726cc4e9599383ee0b6403f8222b3230ddcb69514da38a45348d1593983fe64e2b71c37b2dc5663e188837706c1663620881aea8731074a1c593b880e49a29bac1db2d7d334645e92ac99970e7c9ba4c1989b2136c41a4c0f913a22846444c0d981a332c607861719ad30366688c0d0c1e3062668c6110c26334292ed89524ba64ec69d598b86920d6c02981349ef743c4aee912f1ef565c62829970b3130a3cc9344978092125c0358094b30f084c10d90ccb27b13e4b82558589ce5612c4ac877327934c644e8d309eeb13ac7ba55c989da60ba000c4850001316e22495c8845708ac62d539d89624e72c41c4433105619e2739866b12312c4c4a586d80a261b2c34c4e730d15a9624e9890ac4f0a44b134c9580463252919d6a524654ffe27393fea52b144c94a59758a3265d2c92c4f923e5533606994ccb23f1f64c8f590f8812643ab22c4f52c895ea628299248b7f16fcbd4432b84760caac0ac5cb30295f46be897caae73145cb9c576f80765dbac60c1b73181620625a9880ae9b1c8cba655d586e657529e8c4e727a1267e287899e8283027c0a0532f80824cbaa78c50b29e1535627094d4b30b20b42715983a0025b3406153ab894a4eaacc0c6572b7565fe2428256b2cb145427c9964b2fb1274c49597b893614d2bafc7150a1e5d7acbcc443309165de24c95b2b2eb1124279933ab2e7))))) (q (q (q (ReplayFast.packedGroup 6 0x504c6fdd24f2d31372e6c58159085a5ba4c834cfd82b25ba4c008bd182b210b40f1837917a25a6409a9413096e5f1a5e8c159041e0de418880eb249e33f45e88bbd30e9362e0ac820f06f21f9cb6992a5052a03ac6c594b302aa17344394d8b82b20de4b69941303ae362414a81e5254a1f9c17e81e32dd20c4468d93852a2a1804a9184dd10524e844368665040e49326c4c5a30859360e0fb96109b0307dcbfe83730f96583a6becf1b018e410263fcb5b00fe2f0a5ded3d702aa2ef4626487589aa37ea216d6e918fe1f9c43a969901e235f42164d7f96d22e741da8bcc9afb13d4c63860697df33647ca442d8a6a31fc3f587e10f52083c216871105f60bf45f7853109aa09825f7c515337910b643a969901e203cc9ef887503c631fc3f596e92d3203cc23290fd10ea31fc3f596990fc21f9c3d2842d081e2fba216d6e9041e078c07580f1085a33f49c2987502aa200426c937e885b10b45f7d63b2c0510b616983ff082610b48938be11aa62fbc5f48be711322fb26a9cbc511222f026a5d2751c2121d663f87eb06f20ccc43a4d25967202d45c04d23881e347e13e96429a373d94855816121dd34663fb87f9119d326611a829523fa5b3a59bcc99076a2e945bc8b37169132665a28b5f16e62cde0fb8b3697c72f8c8bf90f097c7210441f919497c32fe45fe889918010efe1df8be11156224c5f14be197fa22c45f04c7fac7631fa641d0ef215605948894c7f86f231fcb019695066d31feb01840f041e0de419b82fd2c852fbe2298bcb16fa2f245e78b9d113266da368c06f23c90ab626b84d10a61078e10796e906f20c4436282ad03c61fdc3f089d90b4e169419c92e3085a4934464860301d6089ca0986d1270a05544008bbd89b24ef2368c6d1177e2d3451686d3040e2ef2368c6d1146e2d5c10386d917dd1b4637586d11446081c5aa4c6397862e6c1da8b66861f346c1878c630daa1bb46404c5198a231fc5aa86cf16ad31fe37495da98a32d645fb86d317e1313e3aa97d92a6131362088d18987318e459a90ec97432e8436a86ed16a92e865a686d71779131e5cd86d5174111de3fc841330e9078e2638c7f18a20ab461c830303ca0de48ea81d703c656f423b820d189e49a46264c4f94aa1ba45754c4d826a0ab463f8c390606079425995bc88ef1fec15686c506f20c44c3a924d082211dc626833925861ea4c664c4d81d661fc934844b0d7d11de043847700ee4b5c3604c3998a231fc156820f06f20be42078d2123aa1fac19c92e301d6504c64c820930ea30e437486d71a3e337c6418bee9873313c3678b551872320c6264c4f96ae313c6418c3a9933326469186cf14b20762691ca572e41326637486d715ea5c82628cc7f193234848ea87eb25c63142690c40f0ff6082cc3a4c51855a504c64c840f05f231fc362820f06f20c443f5833901d6348c6a5820930ea31446708c3d0da63392628cc511a4a1b4c5f88c831a4134965fb8c831a4931465ac8c510766028c7ad4d4b9a96354c3698a5b03b1354e57e81d89a972bdc0ec4d238ff60c0491a4d1b861e318c6c686d919113266156820f1932590a68cc801034d33f620893d7270932d65e08b590db22fc264ccc7f098e0ab436283790622075c0f28aed2b7a47543fd8c87040e49a404384770d7e1b0403b871f0a4e5a1a643c37918ed321607881349907028c1d98dca898f131c63fc2fd041e0bec15681d504b931ee28f878109c251849a749a7934e32d46a986db1aa1314e97481348c6703c40c644c798a6199c15684c703ae0be48ea87fb052631ec9348207010e11dcc3a807708225b5a149c6670c660a4a63dc37918a631de2598134898f0ab4263801b00a267ea263c4c70559314e33395bc9267314c4998f3302ca3cfa499c15d1265314e0b39052878f0f1c5a48b5b076a2d121e3c6391ea230341e383b318a5312e5a686e31781311663b954a980f0ce43d580da855b0de419b87a90f4a5a6407880eb01e65b54b5f979d0d8a083c188925b30ea49342088413081e053c64c82671a960ab4b8b86bc855b099c0548c07055a34645f28d7d1afe36041d9889121e90ab663d86d718962d4c6228c7d18fe20841d981fb0ed20ab263dcd1b1b1631ec5f48cfd1b1220841d9876903f20ab2603cd2321ea320c36686c916b2314460380a302723d22641cc830dc632144488c8699072fc464180a3038a3dba63bcc770d961b943708c8298ef31dc36a86d918f531de63b86ed1af9352e1bc83370f525a6407996bf2f3a1b14b74824d2cfa4bec04684653372351e6a38d4b1af61b9c6be4d4b8daa1b446c14d479a96351c3678d48996b1b743708d8c9933104c1bc83370f525afcbce86c530220bf4126808d193259f465a89a70dc23382b3ed1d12cfa1afac08c41306f20cdc3d496bf2f3a1b148ea86bf0d7a59f628f936ca4b70de4b4c80eb01e65afcbce820f24b607f410391d4aabf2fc43668b589a47348c1da83c716921b8c5d24d239a460ecc5ad86e317f9348e69186cd18a52006400814e973f2fac5cf83b516d9081e1039810a4b700a426f925b05f6099292dd1d50416137c01482648c671b8c36d8a588527296c57e86df15d9083e1bc840d05265a64bce83372d7e03cc07887a50f4e61d4aaf81bb312218cc362990f0562670c26b802309a2137426f925b04be) (q (ReplayFast.packedGroup 6 0x13e40584b3f967e02d45c34a35946a1b94a344a3597d21bb45a9465b8222054c1bc93af026918ce99f969882a703c40c34111866e10440da820f2dd2196c26a84e102a6055c1f880f118ee006421d9699295618cc5b091370b46044232dc33708220834107865b09a618dc0ab465b866e10440da820f0cb628d463b4b6183b602b251ac43b0cae04460789699008e4b8c3f087ab07e25ba451a8633015a076c25985a9226e024c0ab806b0b92044251ac5c30bfd1aa66258bba8cb70834107833708224f5c42d969888cf0cdc208820d08ee06d4107837902b2196c21d88cd08ce4f5c0a781530672163400c801f09b2134c27085c30f521fac2d1878108f61b0c38380ab2f8e198e4d38d4688cf196c0da843b11960564106820f2dd20de44d986a908ce137c26a86630162005c00d8a248cc75ba432d81b50876232c0ac846710ea13541bc820f041a1aa43318dfa88cf0de4b74820f036a083432d843b11961aa42338b6129d22f443298a3497a314143a7446786f25ba410781b5041a196c21d88cb0d52119c5b0c1591b16262602680a888cf0de4b74820f036a11dc106865b0876232c35488cd066e104432986632d3226243c0846693130564267924e8cc70de4a7481b50cb610ec46681db0b46198a233c3792dd20564233898929d2099c18c969904ca06c401080c516c22f540b290db2192445c5e88fea97ab42742748671243a120c331812f048d2d8686a8b6121763f648598bd18f160aa43388cfa96c313a404f90eb218643cc7f285b90a2653fa354c159270a21d4354826110b60a92354d44329d214043aa465b82b20cdc208820d041e5ba41bc865b27ae1aa49c286032a46216cb694a35a22a43c40b290ac9447288c2ee85df1acd288e6b085e11ad5119e23394e90c79262687390f902ca428a354c1592af6196a331d5bd0e22320a32dc159066e1044106820f06f204d49d781591e7e053c0a984e10c6f0094132457f8afe18dc7798e9501923ac231bc63702da05a475f46379d0a05ac747457f8c6e196c33180cb0afe05ac7944663a1aa05ac79b465b82da2d8231bc63721aa41ec0b38f7e8c6f033406596d71e5d15fe74780cb2dae3cb2216cc670bc231ca19bc379036a10d2106c1b506f2103c21a41e39bb636d40668e52836b083c1bc81e3085a15fc5e88c85036a133c26884d31b1226cc2c885a7041a5c845118c4d0c6e0cdc20782fb1a421c2432d847730ea2cd473c465b866e06d45e889b3041a13441028a24866f06d4269842d0b223624267820f190a2f444d98a23189a18dc2688379041a169c26a866306aa196cb4c83372daa49a43d39603119e48844464663841e06d426a866305fa0982331c477036a13542678781041e32145e889b31446313421685911b1215fc59a84d30c6e13441bc820d2e42169c0f18311060626249268a2503ae198cb6a87090d5128961bc926900565a6402381348cc7198c34d849f0d85288e0da820d099e272a106c1b509aa083cc60820c941310440d543bf9afa3eba106c379066e1e9450187a72daa10b42d3859117a226cc6c481b509aa134c2678c85041e0efc1aa820d00de580c3bf8c4d119e18dc44643bf86f20cdc3d28a032daa10b404385a70b2236240da84d3099e32142bf81e3062211dc9268635077e5dfc59a80c331964702501c40f041261d24d9c37901d6301a354c3bf238106d61bc81b5066e1aa43d396d52d7e10b42d188cf338a10b42d196fe8d5306d4b6a96bf190a15fc21681e32efe168c2c8960308260efc59a8639096247022b8cbe1114a22445fd41b58d52321c0da81bf190a15fc0f182d3041e5ba44d98571036e49a2354c20f0d5226ce17d8d1e8d53321c07986a9279d2626a8a8e788d53321c21685910b4603ac0798c850afe083c1bc94e90cb60824b5584770d5202ec62646a9b0c2680a32dc20f1a3d15c65118a2f0ae21f2c690961103f228d22b8ca251446360451741b5990e32142bf842d03c6083cb7485a30b22169c5ef8bd517962e940da847717fe183c2b887a10faa2fa40ef8b591a46580cc3a888f0ff65b1c5fb8bf1140a1d840fc89b30d5115c61078d230afe083c642842d0b4e2e940da847717fe208c2d18bdf0b222f54307830d2dd22f2c29c87f5147203ac1bc960330ea223c3fd96c717e2280c50289c51312196cb758be9167e53a4b9081df189a02ec18141b58afe083c642842d0b4e2e9451c96e9179616445ea85a317be03ac06e8355036a580c934888f00de313459f81092dd618444c68a092d8e2ffc4608bfd0fa2176c2b84c8786f204d41bc83390fd659fcb4c4c8597a203c40c381832d32140c91b4c7786f232125e8c42d041e2f4407580f102aa136426985a30a652f46643842c8aff10b40f1815918ee15fc5e88f332f8d2f4668d8159041e03aca59815509a62f422bfc57f02b2372a68dc57f02b2372c63b81e31a353cfe0ac985712653ce60b090a29e67168cc2b4dcba826362e05480f32d3133f60da81ec98ef12c42164933926631dc8298169217131de4998f388aff0564216820f06f233f4269857f02aa03ac63b457f8afe0a049c2457f99fa134426782f905fa056421681e32dd20de42818d1b1b12180cc2b96d301e607940eb9269010e169c24f8709040e15fc03b8411018533f60ac8d8b19fa3ccc6e593849e67) (ReplayFast.packedGroup 6 0x91c13c9114848f0284042833702220f841e783790622091c5168a2304e64452511ce5114464dc4b218723081e07fc9c382d0945b281c8994247810a04441f08247219226ce11a863288cf20840ea95d9032502361bc87e1025e0cec3fb811107c20c44046863313b210acc0e442d8116169429a408d86f204bc233833a8117169c19b811107c20f8c1f283790b46022c0548b4f036a12cc09a832d011a12c42528cd917de336c7cb408d822202341bc84b3026a0cb41f283e30b462d3c0da83e1136610a419b80a3085a2d4215cc35d177a28b415c442d836a0c44258851b076a61d412687fb085a0e445aac1c521992d46241825709621294ce64b4f811a022c259811107c20f8c0548429010a0f3c1bc8311026a03ac7149875177a28b415c8f61166f3b640638fea945b31340d585250769091e0888379026a0cb404290c8811b02342d1808502220f841f183e506f2022c05484b3026a03ac1968a3313660bb416b82e5085a091c0ff8a2c94673d840668ed88403323c6908ce0811b168c042811107c60f9486d81b5011a12cc1bc8135065a4302046c11107c60f841f289b301160f3c1bc81bf038a10b4046820101d604d2045c37901e6022c09a4a23a2d609e497c9132836b288c0da49ff93fe06ec104825c8403091c10089fe945b29ec0fe49b396d628b44d98cd4945b17842ef8cc2885b28b421685df0bb62d3a516cc6b18e617745ad4a07b292281a512c0c91fd5281e7d4826d1ee52816c31981b28a927fe0dd968d04c510b62168b509367177466349a58e22477c38348cd88226634acb843c810b194404240f5b35e10f2042c11107c60f941bc860301ea021409a47f1845233f2042c11107c60f94301874501ea0f842aa859d0fe213742e180db010a18ca3f8c11107c60f94c6b4085808e0214a42438f871e42aa3acc1972b09196e28894308ca7437c322c0c91fdd0e3e1c791128c67011c9b4809288cf08f49b491f6878f13dc95a43b7881e5cfa1dac35d27790e3e0b18f64866f04441f283e10ea10836037820c841f083c0b1815f1e89083e7d6815b212d08361aa835d024a03020dacbeb178e176c5ed411186f206d408883550869075e26881fc83ab101c1c74193876e5bba0a9c9a50c8904460da820f2dd20de41888477041a0cdc1ac841108ce04444d981532da2064c36281d50fc227642c98339119a23242d3812f1872180c12781d729d2194c1e386eb076a2dc20ebc6c5049e18cc51a8c5518ba2d5a0eac467022226cc0a996d1032606d40ea81d68ca72d346318b7b16ce0b5486a41d58d8a0de412492530112021404681df03aa194c32d86e1147200aa32dca330055194e516802a87230e44aaf8be887230e445a986c916a90e4636b86e317c9075e0c9811102a65b444d98467066e0d6410696e906f20e443f581d72f390e460c995bd0ca611dc0da85a30721194e0c992a5036a194c362812f24a5194eb74820d066e0d6423381111366054cb6881930fce1b1423b820f06223144319d3470d7a31ec35f41d78d8a11dc18881df18a24a0c32e8c7b0d79064e0da819303ae04440a996d108ce0cdc20884770ca618ca05ec0650179194e29a859128ca196a319c1b50875075e465843a832706d423b819303ae0e46467843a83af064c08881532da2119c19b841108ee06d44ff843a83270de431994e90222054cb688467066e10441ff820d08ee06d410796e90876223c466865303262df45978b8b170e2e043ea8a07168e5b944f192db0fe2185c2c68b7e83270de4b7483ff29d2194c0c98bed178e2f9c5f492e507e2075a0c9c37907fe53a432987cf0eb22fdc5d18b3d17f6064c5028b568327208418687ef03ee0dccb7289e3127e4b6c49a87f103260e423acc37907fe53a43298a250eb22ea2512c7cf07fe0c343ac8bff16861fbc5038b5d03ee0dccb7289e3126a04242c68bd8940f0de4a748a0583b60a9438e84f70e9d1d66399876525ca281c4ea82e10f35194e5d38c0117122fac5fc8bfd10461d9443d8759140918ce08881532da2119c1068477036a083c3298667144a18cc59b843b0ea2223c5cf8b7517f21cd45ea4b9f973e1ce45ead6431f052e7e5bb8b710eca4b9439999b50f352cde107820d08ce04440a996d1036a11dc3298a250c660b5c59b43b597f20ed45d14b378ca6083c233811102a65b440da8477041a289431982e116e1289659b8a2516ea2ddc5b18b73112224944f996ed16e128960e696431ef5194e08881532da2119c10681b5041e194c5124b37ac865afa512d0d506f228945c082d716d92896b21979c8ca704440a996d108ce083c5cf83792f3a077c233811102a65b4419b841108ee06d421d8653119a27fe40885930cb718e459a911a8ca706d421d81bf2dd2083c233811102a65b446bf820d07e218cc3298bfd16b62f545ba4653911e2cdc3298b4505b62dc2329c3b505aa2d22319cb7917120ed45af43f18f961f445fe41d793fe200a0a9c111136606d4b7481530a0618cc1f892e301e231dc21d87ab0fc25a640238653298652ac26e865b144a075c0564bd585aa360a32dc06b010e61ea319c1530a06490431941538cb60444079815326692f3e5fe8b4116b62f5ccfe8bcc978b2f3c5e2845317d928d65a98bbb0dd62f9a372c6dd0dca2d5a354ca350d512e865d08cb496c3))) (q (ReplayFast.packedGroup 6 0x30dc6628c9b06e620844028cc91122154c10081d525be302c0b1815f08223dac83789c9087908061008942900b166408883cf07c2326c18681b5198a1fbc32b83a306f211dc2c682b903ea3304605840703aa042446e45538b3204441e783e1193606d466287c707ca064c233c9f90403279c40341378cae16640da811107c20f3c1d18379026e288c1008c37198a326caea87c7114a5b2c0c9420186f204441d183cf07c206d42cc8657026e288c04287d10402104c23b858d087a07d416982b90aa6229423395d506e61ba44f589e5123e4aac4d5821d032606fc64e927901ba582a233cc3308ce300a2a9c20108ee07d43e881b5010a04441f083cf07460de461e8ca1199a0c3441087f50a7230540ea8943128e24744a7897513fa19640c9884b0f261ca42a99279026a06fc03c821e8aa71fac06e832d0aa6114434f42b9882618b446688891412606c09a42018fa206d408883e1079e0e8c15c8ca119da224c20495590eca1d8410042b9914a0ae44fc89f313ce24fc96d95d5188230cc40e89b303aa300a09bc599036a04441f083cf07ca30fc6758cc719460dcc37487cb141e33bc44c813713c62012507c11107ca16641f08cc7036a33ac3e586e906e629b432b83790ff2104c23b858d087a07d466782d313ae202403c89e3026a168c4d880f301d6081c65e812519c6283c6484a238bc230dc6628c9b2baa229441089e3127e4b6c0ea8c0b082210f44d98cc90c5a49dc181487b810a04bcb624137927e4b6c09b480786e6168c403880b0f961f1c3768d429047208c204893f25b6288c43d8b890ec234845f94b4f90421cdc42383f10f8e2f2a401cb732baa2dd2263cb6317462e9c5d48b9d174a1cdc40e83f1108e27e44f395d51692477c2d184c71005288e202838c826f04441f283a30812208c0ea92df2d8e21ec09b860b1412306c6158d210ec230a24d9d2df2d8e04dc3058a0891875b2c40142b98fa20ae23f8d7010c7a1a7a370c413111104962078a0302491aa6224844f09a2313c34f44658826230c21e40e9807e4f442a580e8866f091c7ae420dafce2db47b041b58b4a169c29a408d9e963e440af8f3a810b02142cc859d0a69022e20796428113011c3f84085811a03cc08883e107c602a40458465065a022419b80851ece3d743388f56810b0234079811107c20f8c054808501d6022419b83cf07ca0de418881b50c96195c7b38dc91ed6083441e8a091e8e30945f581391a39021604680f30222022404283e107c602a47b0420da7ae618c626898709b21374106408d82220f8c1f0808501120de409a808d16d23d82046c08b06f204d4046811107c60f845b48c5316d6022404283e506221aa4370883d197a331c5cf8cdc8dc304d45b486e108563daa370cc53134a2d3c5a846a996d604441f189b301160de409a86a914461044046811107c60f845b48b6b011202141f283110dc23d62511c11107c60f3c1bc8a232b2e006462646a981160de409a808d02220f8c1f08b6918a62dac044808507ca0c4435489b30dc2103c16b8cff05ae33dc67a8b9f88a63d72370c9a5173e1cd46ab8bf91b261b84be34b9f85da36124d9c7390e6e358c2f08be68d530de4088808b01122dac09a808d0d521ce439b883d136610ac5c0c42921c926ce08883e307c20de409a8b6918a602240458b81086226cc6f4987497033df479b854b1ac526ce1f083cf1446006c158825c8d530f8c1f08b691eb226cc19d87a5085261d40fa83e307c22da403c83cf07ca0c444d98a2324ea0cec00c87c5029e2db43548bfd13ae2d6a5b6d28f1e692dae044833702220f841f18379026a3d9c5b4c04301512d467d38f411f2a5f1c2a58b68885b24944f142b98326557440e8ca4848f43e40b490608113091c216808b010a0cdc08883e107c60f3c1f2837906220ae409a8c5316d60064044804716a210c4214959710025f9c354871121fa554cce38bea96a32d4409a4b6b86f204d419b811107c20f3c1888a2316a32d4405e963b087902f6208840f01792d465a8843d081e590c5b680c9218241748708b6b21ad2db67f08fe31f7e3f9cca38ff096d709e4ca24a2387c20c4421489b306761e9493a94be8573091c511808b01e6119409782b896a310c421589a50ca62d3eade91df0cc50ae6088832d0c820cdc1f183cf06f2163415c8657087a104420793d72dae2d3a15cc111065a03ac19b83e3079e10c421482b910022d3e5a880c71d9e3b5476f8ee3169e3b2a5a8cfe11fce3fc47fa8fd5169f09e4ca642b9822210a4075833707c60f3c1bc83112c0a0ae4c3a8e1f1b524c0c7118633890e0042123c42d0116021408883e3079e0de4188824701e603ac1968633166e38a45a78429057261d25a7c0a1146728cc86d46338c662894032851b23ca64444d29202944b289486d4633885238a46a542478116288c123842d010a0cdc08883e107c60f3c1bc8311026a314c03c863306761e943e28b4f05a610a493a959730ea44dc40081f52fce2dcc35489d716892d3e09a8633219243e488a90db0ce203245b68feb2fce4d9c32b88cd279118ce09a89b30c6638a486d981d0192104420780bd1fd528b6279845e9447022c29a4247810a0cdc0888379048e006c0798a23026a011c8644a2387c20f3c13582791cea45ac12e8429056261d2123c085066e) (q (ReplayFast.packedGroup 6 0xd4418a8353062e1afc03b968d0efd131e27f85192df911de28c846789f2513a216d89532823502215d63b103110a635f91d4881312c48fa4407809a67a20f5c7bf0f5a0c5418881e903d6015434b43f18916095a1dbcdb7019a37721c6c03b27610b660668db2857303346d842b18932642a117c4913215081e0fc8220840313e414e41df83be367c0648d9a83bf03340658dc083b312448ed41d7b05a571c73041b5896655ba088d98706a20d3c1a283531b6e08546d540db8a7a1a22043c77f110d021608883e507c2021406d808706f204d4196805303264e2421f4193aef65c8a09bc0c71fc104967798e8d02d23af2075c0690125021e2598086817b0bcc1728ce50dae337a043c08501d6021c0f381df0125022e0458b5917821bac5fb408b81162d343738b5681171bb43748bbe810f0de408880eb065a02140f381df017a022c21580db036a0f8c1e783e50622007c034808700ca4edc23b8c4d10021ff43fd9861024a2e8459a93531cf102f608883e107c62da2045c11101d60f841e7808b017903ce0648fec817b0de405e811107c60f84075898901e60cb404281e710f6036c1e783e5062210f40928801003e472a092c20d0c061674a5f81251b9103ce1bc811101d602140f3887b01b60f841f183cf062203cc2c3859d017a024c89b8c4d00d211dc31c8b35026e10a471694be826f10f420790dd026e2d1416b8b46826f0b641728b5e81e703ac04281e710f6036c0da831101e6103c25985a90ffa52fa079c11101d60f841e79642817b565c05e843c81d702141bc812f24f1036e04280db2d8a04bc09b808501b65b1407580f306f2168c0ef86570b3203d40c981d7045e118421f419386f2036c088808503be195c07a84292d8a03cc2d181370b321facc3a87b1040d04de27b811107ca0f84bad41259c1a056c70140db86f204441f183e10cae049409a8b6901b604dc10685a3079e064c15888cc83270de409285a3026a04441f183cf040104de1bc812502220f8c042927907ca16641e7887526e104962d18111065a03cc06d86570b3206d404287eb07c20f8c1e783e506f2064c092843d081e04dc32e81d9040f4e4c34f41d9810a0de432b811107ca0f3c1f183e10fd606d42cc80db065a064c09283b70879064e3fd87b126b60c3c3f881930d31049608880eb06220de41f283e1010a1fac2cc832d0852163407998750d520494103813782220cb406d8599036a02143f583e107c60f3c1f281d9026d0ac62e4913702a9081622484d10eaa1a7a0ecc0a10e1e0c3c0ec4201a26e053a09bc0db0b3206d4042811107c20f8c1e783e506f21c3c1878137026a2da47b241378fd60cb409b81d983264d1c34c4193afb2618c1c788752d7504de31e9701087d036e09b8657036a021408883e3079e0f941bc83110326103c690843d18a208045fe8a3917ee0ac44498bff0ff211dc15c927714060c041029349110e49a43dc927901b60762158c11107ca0f8c0da8bfd06f2195c5fb8737079e2e94207843d05a616641d18b4f13f627543cf4201836a04441f181931a42314409b8599079e0f941d183f104022d6c5a48b57114a230c5a7420182220f941f181b50b320fc41bc8657032634846288137079e0e8c1008ba717f20ac42b88c012dca208c4f142b1881e10f42c682b924ee182c5e7420182220f941f181b50b320de432b840f087a0f841e783a306220804158847684030fc42b896e5098e27944d58b4f17f610244a0419382220f8c0c98b470402168c5bd420182220f941f18b89079e2de441081b5170e1f1c32b83a306f220144f1893f04020b4c21e83ff071908062cc811107c62df40da8b8707ca2e243e3880513ca26ac95589eb123e278c93286ed06e61fbc1e78b7910420c3432b80850fd60e8c1bc820113ae087403c81bf026a163406e8b7f0a7223842a8865908a2121c34f89ef0e522cbc42382b911222e2a100c3e507c62e240fa81f908ee2e0c5c587fb11222e04c3a4193826e06d408883e3079e0f941d1837905ae064c5fe8ba516b2101493581f7128a24a415580b3167e313400c801f01d6168c0498134832704dc08883e5079e0f8c0da85990402101c2d183f10746064c0fb82d7100e154c4f18bc3173624fc9354407840204441f283e3026e0f8432b82d716b62d74448830321c9080608883e507c606d42cc83f1026e0de41e7865705ae0e8c23b858d057207d42d1820116b62d24595840524d602d44a28929055508063f782d706e6154c10043f187e21f1c5e6420185ae2e6c5998bb9061a101405a81092479064e0c98ba7179a2f0c60083f1085a20120c9cd530f8e22445d488052e5249aa09bc1b502220f841f1813716e62d141b983e516ea195c5b888a510061ba417990e513d60c0c48f8d2116de07e4111807f0b462d9a09bc11107c20f9409b8ce7026e06d408883e119ca04dc08883e1079e327c100813702220f8461d8821061a1fbc3e885e102220f841d1837308ce101c0ea8943128e279c4fe81931122201440e84770b1a07d449b81090b4632ca40ec11107c2168c65f480586e61bb440444678fa2166408883e107ca0e8c402846719d1201632b811107c20de42098477057210f40fa82d30aa6168c60445538dda4a9a233c8211122119caae42018cae16640da811107c20f3c1f283a306f2) (ReplayFast.packedGroup 6 0x12740359765324a273e27a8f47214e09e48c092cf20a127263da90ad33be3d1c4c4d21127f1198624d84a3324a599c76592a91e8d09f69408264845f1ed485696531e8e08bc857827d214a5dcc76586612e2a428a330ce0d1c16677c00890ab090663b213ec7b5215a08bc85796531e8e1464234827d2156253c85184492dee13cc7658533018e3f5416093a525fe030c03689890356107c3be86610f01262628c864f0c4a1c8427186618cc21afa4a7c485002109f611790af0a32594c7a387b5215a383470582370d1a428c0088483090e3b2c8fc809723e6019c034813309aa5a1a117d6531e8e1ed48568e0d0eb608bc11b868d21460044241827d214a121c76591f9128b025c29a806932bd09f6117827d10475194858427d845e1ed485696531e8e08dc34690a30022120c28a964d214e09f435a86af00761d6ca8c8789215257c4a6d857b2c02192c850802109a618d414898e1083e62b213ec4830e1e4fa440890a92a3242c2117c7b5215a1d6cb298f47215609f485297731d96677c851849123ba4aa41179235288d09f63da90ad21561e1c38a8e0d1c161a94411827d129e3f54acb8ecb09124d0c1538944929f42ac13e86a508d21ed485687870eb6594c7a38e0d1c1602cccbf90a300aa273c4a790a1036e5d044e484a923f25abc9db494faca63d1c3da90ad04f6337a411c27d0f6a594c7a390ab0a3665fc85180550a2e06a426d86a50a16110c23490ad0f0e1d6c4e790a90e2a1d6c278809b184e63049e29437054e608a3dac4f7129e42bc3da84db0a3614547ea90a500be208c76595a11e8e262484e82952f062e64a1990ab21464a4433384eb0076529a4c4c8231d9656847a387b50a363f5428a90a500be145c4a790af131242ac35289ab214612a4aa780490a6a1a3cb3b939305063d1c854977b0fe217cc858885f21424e140c4827516dd26264118ecb0f6a14544a784b5048614d404b828328bd208e3da851b1faa208c851943d12e9208e3da8515214a121c28d8fd50a2e42a427b80c71e8e675414d80af20a205644c490a709ce50fc2a585b712ba489441149898f6a0a6cbbd94cb003613dc05784db03025ed23dac4f72e4659642418989213a1ed4765803313ae3d1ccea943d053602bc82890a302b21904328864b214e42a427396a893df0174a0f49d793ae3f544f3d5eb056a5e424ebc7b51393031c76547b593124274b2c894f215e13dcacb95a1096a5d942548fd51e8e42ac85287b5214526ae275941e93135964241894f215e594c7a389891d96565c5cc9773096a3f5485190a5215613ac01d969112ca4b44b3f4989931250b47ea4989aca625d60638f46929f253c20490aa929f14644a789890d8a26cc7ea8975213a1c5c28c84f7006626ac85180c71e8e675414d9051015e5c8caa48c5b02b219042fd84e3214e16d427399f69367146427b99eb242e0b04a2398c29357146427b943d23ea3d1c24880c71faa630ccf549898a32120cb2c4975aca63d1c28c942d2552253ebc28eca928f21543e14945818201b418197e9044d250604e98f0925324a417982ef176924a65ab82f51695247602898128bef103446583d5087117be2fb85ee91fb0e0440c48e18836501a46ec41b3031236e3e983bd063d233629c80e10aa10486c8f92870241230e3f096c090f71f841bd833a8237046c8e94123820e048a43ac1070a7203842b988fd0245212e1ef9500909351bc9d34847b3ce4ab43aa48238bd617940c9c8370c82064a40ec1812ca9201e00c8150900b120c8f94803890614c23f8c6c50eb6223c3c68879255a35646c886d50db2365496c8c8c8f3f1d3c14a869c8ef3121c06a46ed890e11c20ebc1d71c2a0d441a7834506a66314981465989f25e920ebc6eb0d5238543df87ad06a20d3c1a283530e5213a432c965309f21a7c376824d03ae36dc6d597a50d7e36bc8ea8485288a10ac2d089570a66258c28d85191b3e5a446de41d78dd6385432c99d51b4213a435496530dda075c27c877908b2257c46d8351068a09343df87ad0e521a7c18897a50d7e1e7c3f891d5338216842cd85a70a661464401983b0f0e4ec472397b71a19200e1888e091c9608646248c6901c22c623f8c6ed1c5d1e7ec92842b2c763524ade8e810f1239f23bcc4830916121cc6385311cda136ccdd46ed9c2a196427c927109b60a0418a87788cb31bac376879f0cb2371a3cfd3c71c291bb66e386eb1c2a00446d284871c411bae3f886eb0eb63854acb86a90f7e1eb4376879f0d3a4c1cb3c98c52cf638bc40281d7100520166f0997f1ce1200e3c38d7b0d4a3882215c7ad068a10aa3dac4eb2f751e7e3768e150dd61d6c1a887b5096a090c3cf85352cb2025c28a995e8ddb3854375875b06a21ed437647f18dd61d6c70a83510f6a1fc4376d773046a1bb425a88028fe31aa470a87f1318a3992401c84927291fc6375875b0d521efc3d687290d3e1e7c0eb8e61260e1e1cb3c8d7b0d4a39623cfc6a90f5a385425a824310926292377c4b3322d1bb63548e150dde08d4023981e8dd73854bdc8e388d53385435480490f7e1eb4aa784a90a6a4e4c3758599012e08d4c6286988dd714d4121949a8d53385431e86590c051a2618983170b92586232ccded018e369231ec4f3094a485a301d3dd1b8d167625285348ae31e4c87245538f7e)))) (q (q (ReplayFast.packedGroup 6 0x36c00592912156122c76596311e8e5cac2be94e7045e427c4a2932927920b1c0d5400b898e428c00590ad045e427c24a8ecb019a3d1c99284ab2139125624a8fd5001642b426390a301b642ac99482cb215e4ec4000803f214a5a948284495898e428c117909f01923d1c41180410929208e117909f098e428c06d90ab001642b433580c91e8e1e5427493b108b242bc4af89c10e7a27ec28c800b215a4ccc850883f108a42c49d390a68017002c7ea822f213e032c06488231d951dc628882a910f21dc2005c4c72146036c855851b0016120c24592912c0a3b2c03893c929ce15f4507d9110355280e27b92189393011cad3400b9392131c85180db215608bc84f8e0d1c16275c7a3803b09d6280c144828d213a428410a866f288251eca7e80cd12ae0c740058ecb12c64144994997d214a0b2cbba90ae94071c7427b89c90ea5275e38e84f7051e482c3ab80af04c6212c1c997b49393131c06d89c91e8e13e44eb92472f360a3c38e920b015e649c13183df33c5275e4e48f47098e036c992843e939308bc84f89c9019a12cc76549c98cce131c85180db215608bc84f89c9213a10fc10a89d71e8e13ac50180c9019a53f47ea8ecb001647d499490af246a26acb3c90a49407131c06d89c9087e5db494849d7898e428c06d90ab13ae122c94896311d95275e06d84c7139210fc27b9705098e272406d843f23ea429406d84c7139210fc85590af2cee1a941478cb6939308bc84f89d71d9603344e449d7845e427c7068e0b008e5bcc7ea80c913934c947a344c7845e427c2638f471c1a2724be889d69393131c7a3822f128a427a263c4a501b642ac117909f098e085424a44c7a3b65d24852804f01b642ac117909f1c1a382c4e496f32ce2131c7ea90af2cee1e3c35282a9190234040ee81ff049227f61a382d09393476cba490a501b642ac117909f1d9612244e487950f1e42b48fa90ae93f7032c76549c999724e3c63046b980ea1ae423e4615851e5c1a06dc9c91d9608bc84f861501b612524fcc4f93225272606d909d13920a1cb3849c981b642747a3893d845e427c06498811fa91256992909c81b7036c85684951d9608bc84f96dd1faa0324411d4491e8d1ed643c87911ab118560668f46892b036c856822f213e032c7ea851b2e49036e3da8f47092a036c30a90a28cc356ec358994e8c2b1854854848323b6199cb0f8549045e427cb8190a7104618fe2db84ed280220f43219517137d185624184ff2c01036e24a84830f6a3d1c27c960121521ed47a3849501b63b2c27c8487214a13a4220822f213e084c24191f32c8e42bc8538715298a5ffc28785b71382003449e40db892a120c3da8f47045e427c7068e0b008613e4b7984af1faa42bc154878b0e2a036c85194c5137251942c0897921624eec85440db8f6a3d1c06d84ed0cc1036e3da8f47092a120c8ed86672c3e112425790af045e427c7058e0d00865bcc7ea82a9013a6594852844309f247ec4dc88f312f26124ae092950b6a063c43b86152152145ca7b80db0c7d12563da8f47045e427c24a90a309d219c4911895f138247ec85784ab1d9612be25a9924895708bc84f867109d2488c4af89c123f642bc391821329fa032c0d88fd509f20b2ccd59958892b1254765822f213e1ed47a384ff094e032c90b8fd4892b27243da8f47095e013c7068e0b092a5bcc7ea44958e2a1ed47a384ff2c9e199c24a90a5088608bc84f809d055212ac85384ed23f626e4479896312f26124a5e95c12b264a542da90a9031e15b443b93c2892b1ed47a3849532791ed6117909f0f6a275e0668eca8f6b08bc84f89d713f242bc3c587150f6a609c25790a293f308bc84f80c926563f524ebc22f213e383470584830f6a42bc4eb90a30ce21464b2690a723024144c49894493af120c3da89c9ac2a42ba3dac7b5214608bc84f8e0d1c165f2c4a2c0c91fa91ed62788039045e427c7068e0b298a270c47880a701923f54c4997452fcd03a618c80e88cc312ac853429790961d52117c7b5215a0a5c241822f1e8e004425290a2845f198485289d7128a42ac14b8483045e25949c190af0966129476589c9214508be117909d0f6a42b414b848312b2488c9ee90a293af017c02e8fd52b2e3b2a4bad23b319e49624a2c4b1052f275c85180530f6a42b414b8ecb13ae428cb7b90af00924e4c117909d12ea3d1c3308e0d20a22514855901d0aba5f9a4a2d6f704862514b9649d7845e42743da90ad12ea3d1c13c82971d961984852894f0ce242ac1219719250a275a4bac2972cf63b2a14bc661214a08bc84e87b5215a0a5c85184e9090e00449118f4712ae13e4c9291ff0a6a485c85785171faa1c54854809d2e1e1944853429789e6485c7ea897533aa587c91d9259052e14d24f9c4f30a610a5e14b85f5030d273e28a84e92766454c13386a32a8a47a2330d7150a2a08bc84e87b5215a428c33889cf093647fc7a382790cc23b2c0359765240a13d402289d7a14e46048284661845e42743da90ad0a2a273c24d91ff1e8e09e4851867109d2110433090af2c9a429c4eb87891045275e04d87150e7e031c4dc8fd5297a5c7485449cf8f6a42b485190ab139e3b2ccef86591e8d273e3da90ad045e42743388515093a01acbb291ff139d1986117909d0f6a42b4b8a90a30ce2198485589c91d96) (q (ReplayFast.packedGroup 6 0x78433f86870e8e1d2c3a687e311120d3cb2f8c0f105118ae00e87470e9618ac44185232a852e4606681d691071d1c3a5801d104a1fe4b169263069e24f4b2f4829904a1fe4028804d003206fc4148cd1255a54e44469437111e217c42e88c13162220c0c58933061e2e42414c829187d2e465e083b925262e4261fc01d0a32550c27188bf271a30f61aa86bf210d303e20e8355003a120c49e884710521afc9064829802e147c23d8541291d042e2108c8d181e228c2d0810a89571ff441484aa8e1f090c387438b81fe0e2cb5f4c398d3a0a5434b4c37a532352463c86d91af5220e1aa88830d7918de31b8154986713b4b0f91db0a92199cc3585ea818b149c16580c498570b24391826504be0e4c1524c298a164d8a5cfc383173d22f641287db117a21b2612c0e117d9306e9628320982b075c3548e1c981706dc14296ae980f5f4c6038f3502d63d82604c82b10e50de611c8047012e47f41bc81e8980f5f4c7ad4c01b05208925ffc067305518ee2e485250c7525ceb14897291ff1bd4b3b45518822103c06141238a72048c47f855097fb103c5fe4bf78fa6070c18f952917ed2ff617d843c93a7103c1f482f9086927363b189cd13a61e725fbc2d52db52fc6a50848097df190c82c815b1ea903169d180c497db0da4b6c4be5a0c2056c7ae4be181be5b625efc37507c210da5ecc77b04161e025ebc4fd0d261d4a5ead4f726c12f3e27e8460979b648435f844f00552f2e38b877a8f431294279959e8ceb4654cec913c8ce719cc3d08674978f03248704bbd819243625dcc94521ad2ed6133825e970301249c94b7f97022dfa5d4c7fd30a52e9639193111a2a130c8f140b78ab202da5d1c073210e07ca5cfc1ff11b92e7610a951282b7056c005496990f2143c35289692df52e6eaf097eb0aaa215a5ccc28526292e2e243825697131ff43fd8478970f35dc6bc88a91a652e0e1a58347035d0c86071832097032e04656889119552e0644e889719d52dfe6778caf115233b21c5c38b01f52df60bd969c96f70a2c6494b7988d21a94b3b8d8c96eb145424e992e96e71034207931096df137c014840d081e09925b5c48305592da614784d1003a02b25b3cb570ea92d8e26884d713e92d7e2d08aa496bb224c5584b5b85061d525acc4df09a21d525abc85510ca4cf25a8c95d244a257c4e0816b108a17ac265873a969f16dc41e9492969b0604abf4b4b83760b0cb834b4986aa0d1c1274b4789ce1d543a988370cce65ca3e4c7c92c0d03c6078969887b70f6cbbc41ad835a534428e8c94968b152c22085e5131e264c49d895b0e2650bc9e84b3f932225c4a9985e8928316dc4a04b358a2e6742597c4ed107a61accfc4b2b89e6673a58cc5492e11288e13690d493f75ed43aa49d782de55f24e4c71d0a0a138a410c82103a9251e1f38438920b07fc4fe824e8d23045c1338f670d2243c41349251219d1a4608b8f6704ce5fdc348800a9047097c13081bd073250a2348d23b21fe1a447f884f90a3647a4057992b002e060483580bf222a063cbe797372b091a4606596711dbd0b969cd890527a1045e133826b04e609bc08b8e3521e2433c71981b70a8a0b94348804701125abc0f8832f267a38cc71a80c91fe24ca447093c88d23045c139937c85cb09cc08b82e521fe4df47198e352f9603247f842e58cce09cc08b8e3304d6433c71a826709d600ec17282ed019a032476f8ff1008e620498b96f3224644a4241849d136e1a9488540d1b01e0344c0e45458e4e0e649b842299bde5f54711411784ce563c38e811704de09ac27b82291046595c349869121ce387c1cc965f267a251c2a280c91fce27240668ed4939301949e0494789c6146c4a2c0c91fcd24f628b85c509c5208eac790c51c2603340648ecf2f963f82114c1170cce09bc13582d304ce13ac01d82e505da033406480a304523b3c7f096dd26520b2c86690d1246a59e4c4390c6845300ec275958f0e3a199c92f86872cae1a444118399128a120c8fa8229090a38c499e893c928b00ec27589451c6237bcbea89b728a6388c3528e3c928b13ac01d845912ae47bc38e964b0016595c1cc838924be13dcac7933d127a26dc4a286a3128e3fa4b3c8ea4928f146c27185b5027e063c9e492731dad24f60db8653127a3b724a2d65707321c7492f841509ee563c4db86a30d4a251428c954932b61dec42f862b111125160db8ee11fe624f602396af279250149c34823acae13dc38e8e1b21de3b4c7f2804728a665bcb7990f321d2120cb9744c789ee1a0c4a38754845319fcb2b86870e3a497c27b958f2ad208a47698ed71b520e6428a99bb08f212ae2a0965e84531a1c33f871d24be55a4b2b84150d2206dcac780472cf243a471183992d5e5bcc99e93b705a200ac1149136892b12949dc4297872e098c0de8a04845f13dc3a9411784ce13dc38e875281b7045c0d7400b81b642ac005822f213e0a5c7a380cd04d63b2c49e909c852f002c133822f213e59c492891e909f23b2c84e8017003602bc065826d1faa42b48f2871d058e0a5c13140db8016099c24a8f472476036c8514495801608bc84f8e0d1c16033413580c91d9642744e48fd481b708bc84f800b05da1b14133967124a247a4765909d002e032c1368fd5215a4d748f2851b13ae42bc91a953d31f64292005c4c72146) (ReplayFast.packedGroup 6 0x3e547c6965f0a9605ac46085b7127a3eba0f1c08b090602f4028804d005a1a4c343883703c6083c6ee8fa71bbe3d047ca8fb70a9610ac2558fae841f083c0f1808b090602f40288047003a00b434986870e8e1d2c3a688370cce3c4c7828ec51e4a13bccf881690a96257421592251e36145ca3c420f83c6022c05e8051003a00b434986870e8e1d2c3a68667041e444c87e83b989de120ccf8895d019a031c9128b790a3651e42a59068841f02f4028804d0d0e5f1a0f1c08b090602f40288047005a1d2c41b866703c6083c1dc85470aea67c44ab895d12c64894299995b0a3614542bf85c50c4205a406389288c431884b7d80c7207d1886063902c8b8b13ac06385c5266240b4bde903e8b8b40bcbde90448aff13ac5e0857f02d24cc47598f0d1e3a16a602f97748aff3c5c75896911e1515d60f1820f0772151c0c580470d261a1c3a585330a36146428a96770aea15fc0638c3e8aff303c80f45759e063c1cbc58efe8a8f1d2cb7f43b983c602f4028804d003a1a4c3a3874b0e9a199cac783b90a2e12ac27198611bae370c6e785c9031e4ffc6e243b98d0e1a4c107818b009a0ee47c985470a321454b3b8f992f163e3a2a3c1e30e9614ca1dcc1e30e960ee4294c4d90a650ee6107808b090602f40c5804d003a00b434387470e96199c41499bb2cee14a427383b88a533e9425ccfab2f163e721dcd4fb03c6062c0288047009a1a1c3a3874b09723a14b158c4d07723cf225cc20f0116120c026802d106e152c7b1842b89ce16dc3219640841f022c24180bd00a2013401686930e8e20dc333842b1bce3e6c6f48f451f5a152c27384ab1f6216dc4609641041e05ac5f7964b21e912ae00e87470e9616a2215c1e30e965bfc04d81e30116120c05e8051008e00b4349874b0e9a20dc333842b088213accf8895712ba258c91284ab1e323b2478f81690a9616dc25c95348957120c063853332b6146c28a904f2f5a40da215cf09018e14cc28d902a877f056c1df41e38e9a1d1c343808b2b1e078c0c5867f093217ba1dfd2cb2115079e273964083c7192c320808b090602f40c58051008e0784026801d005a005c00c867f0d261d1c3a5874d0fc614a427188270ef616d4255886f090216840f38c5107d606140a383df061262c47148b472202078c735978b1cb5079e10685cb2cbe372471481691c05022e05e805103c2013400e80170cfe1a1c3a3874b0a6a0efc0f3808b08560d141a892b7061e1e0c94184e30c4211ea215c42b10aa078429a83bf03ce310c00c965f0b8a0c3c2cb8574885701340f08051017a14d41df81e7011600743a587e310de145c41341e783c20efc29a80bd00a201340f3808b90be231c0c68c0701150ee6b7d8f4283cf07841df8c430a6a02f40f38051008e013400c867f0d0e1d1c3a5874d0fc647d4c6385313376146c35d830f0b2e162c2f892b70856151c1848349068e2e0cb2f82d110aa20ac2bf818d0771313628c8c4b97b24a0c3bd45a9927a145c413965e877f645c29a8641017a0144023804d0d261a1c3a5874d106e199c1df8fa71e823e547d785b709ce152cb1f93d0877f14c4283851b077e16a4a0498f30b6e13bc04d8169168931262a585b71181310e3fd87f7061d2f067618ea12d223b1a494cfc92df63f42460c4e72b124f42441cc8d0c1e31b2315c017003215dc2a384d908f517c646488fc8b8b1fec00e867f0d0e1d1c3a5878309c6209c2e2965e8bdf1afcb3b851917b102f632880bd0a6916b62a3965e8b533b140638fcc82171fdc2d440bd80a2011c00e80190cfe1d1c3a5874d0fc6563c31580bd0a36138c2f784ab274217c41af834d026a16b205ec74d0e961d1c00e958f10a6217443481e10032042c26c9261105202f42f985890a8e220cb2f40bd8e961d1c3438693003a011c08584d9105219fc93095690a0e02f400c86670e9a0134ac7862b0906214c42e88690316078401688832cbe4ac42ba85470ada15dc4608bc1188240dc8179031125240d2620c0c71dad303e0638efe97832f04607896512b267c461f80c71e063c24bc58f06987f408c815978b2051303e23695732b263ada5e0cd4d16f3403c06a902491833da47b288c11f463e7c494c78d10f25e2464686d71b2923063528f6b0f1a36445bc889b1ad9220e1a6835906ba0b4421c83088b7f376c6e986a52f1237a2085c74b0e8e00742f78532817b1d2c3a3801d1106170c271851b24c202f43a58747003a011c44185c310520b4c00c874d009a563c315885310ba21a40c581e105a20d741a4965f086e16fc2c4810b1ed6032475c40bd8e961d1c3438693003a011c44185c31052138c16980190fc61d34026958f0c56214c42e88690316078433f835906aa597c35e85bf0b12146c21d810b017a1054a3940bd9886230405e864491833a7c4608fb691071d343a3886900365ed2315c8530cfe1f8c3fb859b2cbe4e842c7854682176474085862b05c634dc696889b1a7518ae6728ca9116a334a085d91d021631620c5c74d2b1e18ac41287f903ce01440f0804d003a1d1c3a5874d2cbe24f4441882909b2172c0c5938d210e0d5424c95c49183086c62148bf8c862d1a0c5c85f10ba23040c5893309860ee61dc830912524352414c51909c518ae3158829110750e49304829905222fc3a595ba905318ac41287f903ce))) (q (ReplayFast.packedGroup 6 0x1b560da86c518b61b6452a86d70d460aec5758afd15621b541be8abf18f6310c1a892b298f706d426f84d10892135c3aa8aff03ba2244bcd824916020d540ff808698b7137c26b95d118f5310e3a68c5b09a2135c5ab99ee8daf310c36b8afc94ab1b142138c9f07022ac43698a4e8db31b140da8ca10fee27641d38427193e203c2a98ca30db21b4c4568a550e9a297236ccca315d629643a686d915fe2afc45785a115c1328e36386cd14b132865db8c9d8d921b1c57e4bb788420aec0da8c9d176d327e1c28426976f1b14224844d15fa20a45768799174a1d347268e4f176d327621086c5036a11343ff88b3116a22744148aeb15c22c043a687f9104a316cb2f834f1937192c4444c938ff2209499e48db86ca236a648c0e120e52f760568bdd1f0e3df41348f70991f1124225915f0d4a4552639c7dd0d390aee1698c1509a206d449482bb0506316c63d8c7309ae67ba63dc44b089e1aec2248e5b1cc631ec7344c87805200744ec8c85a57207a2641caf711322bea61fcafd15ea1b5e36b8a588f3f29ec53e88a514fd0aee6398929036a137c22484d7089657443cf82bb1cc230fc6418c4b190220a42098438987f24a426b844f08960d2435f97109537137c268875505f220a23cfc4d709be5744268844f0892112c4ec83a7084e0d241c2880f0d7e4cf42a9877b104a1e7a2a9c4d1089e112422697a30d3a51f2213c4df09a24adc40c87dd0e9d0e9e1a287ad10310aee26b842709ae137cae88c73125206d4227844b05762bd496386bf05260d441a4835517b2321c57542bb936631cc49482d3089e112400e84d7089630fc1888313068a0d3c1a88e550dd6154c35f843905760e9c54d4c3f89ae137cae881b5089e112c61f92c70d7e0a4c1a4835517b232145768c87990210e44144c3f89ae137cae884d10ef630fcaa48c81243132160da88a50dd229546408a5c99071344a4e4c8189be134422784d726ca20949504c73925206d426f844909ae31cc7318c812ba239a2640c4490896396c3fd8c7b8d4a1e3457a4c7988d64622639c2d3182a1882636c1b5251a5afc4128ba498d7137c268844d0ea6314c41292c098d31374268859f0b4a17fa414c82915fe2bf44548ab098cf008c26b82f9018131866308ae315ca22945704c63947628dc4528a3898c3318457f88b11605318645588a715f931765d28b01113a2bf262cca8911462a4a629ca6f14d222645354ba5974a22844598b0498a322645404c4f989e22844568b06989f2c0444b8afe9783020450d4ba5956e22645594acb8102287a414c829156a22945594829916622b4581474b91662b8a2e2d001017d16b627797df0bd106d62249103105244ac0da85c5159616b42e286c5174a00a45e084870e952f060da8ee28e9757ac06a45c58b5a20a42e2874b09be1344014844d1bce37a47dd87530eaa54ec96045ad836a1d2c2d68e9f006a3edc4148fbb1bd2379c2258f0f174a171426f84d1089e113426b87530eaa316c333965f26ca20947d68c4b09ce3ef4c4d8458976f316c412965e8b5b06d42d68acb959643922d6d127105244ac5d282d303ae2f0402e803b089606d478785c509be134426b875318b6199ccf8895712c64e0c2d68bb6978320a40da85c509a2135c6df8f2718b62ede31099ee905306d42258bc1176e24a44148f0f00212b2e0668ee2836b112c8878829189e008c00e92052b2e2edc268844909ae12cc8e581b52cb214bc04892cf087e65fc2cc909b236e45345654c4f976e313426f85c50052098c189801d1c82569a626d0e501923fd25b3c4df09a22d9a5fec37d17f90aee268844f09ae112c15d8531313a1afc2d08c3e98871b3c3698a5a987f137c26b877f15ee0bdc607c6e914ad17162248bc10b8a440a5e0c4d709a214c43a590e51ed603342598ee28b8b17145e04bef8b46286a5e0c4d709a214c42418bb70506095a5dbc74b1ed52e9e04780b52efe291a5d2c44b221d2da63f381ee94c3134400e80ad0156532cb58474b96d21d2a4d1c0cb1dc503d61be80f48e974c943a5892989a2232626b92708e972324414801d241e112421f90e50496449c494874b14a924a610d82151dd91d2ec16874a9193134426b944e918f2bac52a86e915d920a62249102874f0e9c53183ad15090e9e1d383a514c11e0e268801d015a0f9c05545ad89be135c2d641cb801e072a3a5c66f229d188626f84d105322d9a2e2c02309ae272a2d6d5d11d0515fe06690e48aeb1f8c34b454786964b52294cbb7074a0ef45d344ab82ce268a23ac2b717490c5e38e8397051a666413141e389ee0a543aa418b8d0e3d9205ec0cb1f01022e18b80d92cbd00b6016874d0116563c0f1884d0316006432b88d5095662d42cd858f0b5900b60f1885f017a0144026818d005907860658f84805b1a1c33f808b0e8e00743a581e3119612ac271882908ea232405e802d10be01440f0804d180e314223ac4750d7512ae3a585288773031c7f3420f818e3efa016c0bd0d0e444c10781e310be022c05e8051008e007401686930d0e1d1c3a5874d0cce12ac762908d1e9e0ee2255c20f01160144023801d005a1a4c34387470e961d3441b8667095643f40b4854b11820ee42db8f1a89571d2c59a420f83c6213442f80bd00a2013400e86930d0e1d1c3a588370cce37747d38ddf1e82) (q (ReplayFast.packedGroup 6 0x134422784d708961c2419f86c32a0e103cc2a8bdf068a0d8c1bf936513520c8c5798aeb084f22645764323889211340e387d70ce626bc4d088df13ca0c8c06e84270d0e26b63f2856a93532a34547889915251a1e5688acf11322b52213c0e11012287219fc2df04221d34a8a82e707d22b1c15d84df09a2113c224801d09ae009c2258413104a47645ef8437084e0d141bf9365283203fc34382db15d62a3450d833f159d1a1e00e802701fe112453c8a71142a29d419fc1c719210b9e19f828d158e1a1c17382de92df00a400e9732867f1a1c16f8ac7067e0b9e53182e715610cfe5db833f05125afc247c82903690cfe5db8ac70d0e0b7c36a8729036a113c225874d155a2ac416d8791067e29cc0df8673135226b44d8896f13c22abc10591d90d7e2a0455b86f9113e2a94555848f0b4a020450b4bb7851e2b1c34382df042206d426e84d1089200a400e8a85176e1d3455681ef1562071c16d87911ee229cc8a0825326be03247fd4bb789be13443a78687156a0b7c10881b5089e112400e802308962ac441488ab0fba2aacaf985a514a21bfc50b8b59012a020477f433f836a137c22784d706225afc4148ba50e9a31b43fc9450844b04e485b421f844a0cfc10f4a8baf0e070c0e28a8a96b32ad40da844b10522ac494488ab155e2b36555846b0b162aa2565d26f04c52b1e15d844921ad294655286ff1051284e41486ff157d1a1e34384df09a21d3c36a82bb0892284c8ad868708420b7c10881b5003a008c41486ff14a202547778ab9115a2f0455f4ab995962b0a528c1b50d0e108441484d70b4a550a526cc8f160622d45724a1385de0b7a343c4490d0e387c70e8b568d0f0b7c15d84490d0e0aec5ac81b48d0f0bbc8a844278052007434381ee85bf0aec0da84d7084e31ec65a82df1426165c2cd954294272edc3fb8a4d1426294438286fb159e2ae456688b708d62b242c58ac6976f1f6c3fb831116ae4cf44128bb714be228452c4bb7a6ea2eda509c7f7149a1f6c22484d714261c1437d8c5d19424cf44128bcb16b245f48a8879116022afc57a88a308d62b842c58ad896b311245ac4ca19c9a108c72a4c5db2022d5a526c449089639645ab8ca094271fdc224801d004e293465b8a530b4a284c07f80e118ba108c83b4cb7916e296262ec449210638145ab4a558b2a2b3a16fccb514aa06d416f8c5c996b29545278427036a112426b844b15620b7c5d28ab70e0a1bec44f8aa517962abc55587610b1646342358aa885bf31ec16f8427083a5d0caa34ca5960a225c5814c7b98f6109c0da8a55196a20a2650c44908964554211917698f7295465081b485bf295416f8a4f036a137c01498ff04ca31ec652870114b222cc52d4ca5836a29744568a588e031fdc26f84d1089e135c41593652f410b7e21384df089e00a426b98ff04ca31ec16f87f70e0232d4a28882b2f410b7e63d84df005209949308a55084e1b540da844f089a0b7c5598a8109864a0493795a90c16329455899910fca22c45428aa715560dac8f08627148244ec5544a81974a2ac216fc42714aa2a040da8c5d18f6137c014826524c21b5415d81b5089e1134261928124de56a43058ca533221f9416f8a8d15fa2b3c45a8ae12ac2478431389e3148e2b64932962485bf112416f8b5922a12a0663d84df005209940da84d714e632dc54084c32b5229ec3bf88b30df629f265bc8a114f532d626f84d10e021d3a659ca7305ea29ea655c0c71ddd2dbe8738b598846435a52ac2bb09be00a452a837d18b62dbc1468b58994b137c26884d70efe1bdc3a74b6f94aa0df415d84df00522dbc21b8c9f87aa0fa41314bb789be1344380875294ab29545db82bb069a0d145ab843a976f0aec0da8a5d14b222944498a5b14be0e042324427836a109c5db8c9f08420e041be8c0f993a303c52e4c9f836a20a464f8ca194b2293c4568a5c976f109c5db86d5057611248ad8e611cc606d426f84d1089e007426b802726ca2d5c8bd8423193a1e448d0877b104a4a34a0c8ca5149e2a1455383831942285a652c449003a009c1be837f149a29445098ca181fe4afa64eca5906fa2ac264dc8a71555323e45488af15c5109e21381b50daa0aec224915b1cc2398c5ab917b08464adc6478ab115661e445d288b1234220945558b671935323e15d8c8189be00a462dd85518b610da213c1b5084e20a452acb6f14a931ee26f8029051a097a62dc40d04c92ede227844b258e1afc1a48bb714ba06d452c8427181f229452d4bb78d461b5415d844922b6398473181b516ae2edc8bd84230db12ede227844b0ff61afc5ab880f8692490a36cc44f08962abc9638a4e8dab1b5436282bb036a137c227844909ae112c62d86d90f321e34726915f176e109c1a48381101e1afc99e877b155e20944568af8976f112415d81b50db21e6472686c518b61b54227844b181e20a45d28b5719021b6c9638293176e2ab236dcaf70db62ba2607c6c5057611240da86d90f321e348af8b670daa113c2258a5506920df435f8c0f15ed2d9e26f844f09ae112c61e4a55857610f236cc6c50daa0aec227844b15ea4b1c35f834906aa109c1498bb7087a2ac236ac6d914aa32740da86c518b61b6452a86d70d460aec26f844909ae1b543cc86cf1c9a323c5598aed210e1dfc1be843703fe2d9c621c1dd0491) (ReplayFast.packedGroup 6 0x23340f28aad1452293c0e381c507d928a637d870515622abc55288ab15990fb653183ed15090c8e0da883705be20a40da82bb142211245f1883705be137c0148ab111562aac2c58aa90646289e1f68a2a86470b7c55882bb089200a400e832322c20a4464381f0864706d4014801d06462944552870503dd0c8e014801d16b211ac0f786fb155d0b8e4928449036a0aec1718be306460fb44668285089206d415d8a67142222bc456844f089607945708aeb151a162c56c81c714b216845148abf258e289a533d13f107a44f2514c5a10df62afc513c46b15e92846224844b231620f48c34323836a22b415d8323119a07945348aeb14ce1ce45088a8c864711240da82bb17c622bc456883705be00a400e8a2730660c8c50988290892008c225928914b22b8457a85a50b16286ca088ad90102499a513c449036a0aec5f184df0052007446692b9145607c2466c1b5106e0b7c41442e389be0b8c49287d5857621c41f980290d970f7c13142e385c6164e16f848e8717113c22481c3038a2a4457787eb0d3d0b8e4928a2705c602541c583ed2d7d0e2e04a81b508920074013844b15221f5417592d90df61c1457f8af9158622dc57285a50b2e162c50f838b15a62b74070846b21110bae15d81e515de112400e80270fbe2b4c2c98a1f05d60e2c070908f0cda20348464593889e1124225880d0b4e164c9638ac315ba2be43658c788fab2a4415d81e515de29740e3844921890bae50f8449003a009c569838b19210796227844914e1025615d81b5089e112400e844d00460bac0f292b90fba2a4452e86970dfe313c57f926f116e0bc45508ae5074a169455c80951df60a4477742eb837e2bbc1758a910fae1f54572859715a6169450f991f126226042c588cd15b91f5651481b485d706d41f681db11865a1452e80dd01ee0db456987d505d629d65728a29916e2bfa175ca1f0b42162c55c812315b90b8e51382bb089200a400e8a6d14520b8c57781f103da276411b8aff05d61cd48ae42e3837e29b40da844f089a112c64392b925121f743628a5d15f2313c57f836d05c607e43f9926f116e08745508ae512320c3420085a50b1624d450f810715b928a649282bb089e11245338a2914e31f7434f4a6789be00a4b5f8a2b87ae098a514ca2715de29b415d84491522072489f873515fd289e49282bb09be00a443887db10d620ac50ac3f304c52846224913f039229a2492c2df057606d45158a1514ce28e449288af114628ec51e87db104a21aa492c925144e299c51c8a310b4a009c00e859701f6230c3fb83110fc24cf42a2887a924b28c45338a39142a0b7c51582bb08920074226802706320d945388a1101f229d451d88710fb60e8c2b5886b2ac628bc4158a3d0fb24b345148925125529d616f8a2b036a22b451b4a7194ce169451c4a6785be28ac0da88b3146d285616f8a2b036a194451888b7146d278657e8b0111222bfa4d8ce0510ad26be014801d0fc62da24d0c4df0052327a494c3e524550b7e49482de8f9301ec3e4496f89be135c463c40f2ce520862589600886f1ccc533417382de05c40b984392d861034bf143e789a2007405543d394da0f4653588a514d10efe09c800a85bf0efc26f802907a25e3c26f83d100520efc1e981b50ce6318426e802707ce05540a882df086e2bfc57e889116021b563169280886f0aec0da8449086d0f9e0da867318c631841df878307ce0f3c36a43e787a2137c014826287a319cc1df83a3057606d426e844f0892007401383e107ce0f441f4815518c6231c06e80f902020dfc92b882122c20bf414982de904306d46308a8d15fe2bf454e8aeb11220dac9c88b011256104c49f843d1042319c9518a46918f1e0c407c44917c91b562248be50d0f007401380f90b320402339c4d109ae62742d08530877f112487e81b5057611241df84378f2643fa1dfc3bf08760a0421b43bf887610dc17c82fd089e112c33983bf15ea0b5435d467388923e5421d843705f229ec63382fd089200740119025174e502221bc43b0576137c268844f089200a400e844b015a29a49d4825f0d760bec57a83bf233e45ec13d8f94877f328c36b8aeb0fba23f216ac4df089e135c2258b670efe0b5421c433f94ba2b0c57799b315210cbe575873915fd0a4e14988c68647113c2248029003a10fc34b832f03d10b9e227844b06920df435f8c3e811b0efc04642df889243f215dc6d508920aec87e42d586921afa15dc2e705760b7c1c0833f09be134416a874f0d060b7c17383810fee1d5415d84dd267a0c8c1e8846510690c8e1c084df09ba4a6cc86843685bf137c26882d50e9e1a0c3aa82e70576113416f867306464b041ac828d086d0c8e191843a8ce70b9c15d833f869e10f2191c4df09a21d541e884dd106a104c21e42df89be13443aa82e7057606d4224801d09ae009c1a6834506fe0dd499e843b07ce0a8c9a580f917ca318a16ac2df04220aec0da84d108920074191896f0ce60b541a6834516ae2f7463542d585ce5b5456382df057611241798a69151a0b540e18a7b1c86391419f467386460b7c108896f158e0bcc17383810fee5b5456382df057611245348a8d05aa070c53d8e43067f2d5cc2a432385ce0aec26f802907d20c8c1c08c5a86470aec17383e9101e0b7c108874d2a2a1b5439481b509be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d416f84c10e962acc55b8891156a22f4466474b91b60252260c1b505be0cdc45484c10ca21d2a433d2ff03511d2e3a586df04491d2e013809502b2137405881550892236c45e808c898306d416f8ba515f90dbe0ac8449089a0dbc3f286870ad50f6604a8159089e112400e844d004e1d2c2f98857151e040456880e31c0d0cfe04a81590576112400e802710e21d2c2f98a8f02022b440719082816302540ac82df057606d400e802701622e9419b833f115220ac45895d70202089457e433f836a0b7c0588a80866f0cfc26040b185be06d4227844d24de0f640588a4d1566326c55a40b1812a056415d84dd09a2112400e802711621f94080860110e20f74058833687b31134227926f106202540ac82bb09a2112400e80270daa130c2c983d92bae219c1ee8101016202321ddc2df036a0eec41446d589ba009c0aa86d502a122a665288a9113a2c1a1ddc6c5012a056415d84dd0892009c1dd83211162055445e8be511b705641f348cd804e02540ac84dd057622c40aa880e917b0aec4588095004e056426e815509be00a41f6815909a2493c22488bd1e723d7245ec44921cd0c8604a8159003a009c19087cd8202158436fc09502b2007401381010fca0b7c15d81b510d61a1c412833f0dbe2aaa190c09505be0aec224844d044a2a141b587cd075e21c41d1956113ca24b419089ad154d0ebe0da82bb05be025445b8449075e2adc44d8aab0be62a9c0719060916f11247328ab10f2e30521d7c8250ff2056426e84d1089e1124226802710ae4cf43f28aa70c02038c8f0908302a20ebc2618a94844b06d4224844d116a227445982250fca15ac2f98ae0844b089404a815909a2112400e82e3057621c404a815909ba009cab5454d88920564268801d05c5089604a815909ba134422486010a9a41840ac84dd0892009c45b91e102a2130c45e82251506038c54b42258752089245eca3f01c6290a2a6c4dd09a20564300844f0892113401388670a9a22dc3fc91e124de215c0a88e0f148e04e454e48b795aa038c549454d889e11242268e0713610eee04a815905be06d42278449003a11340138ab305d615342f98ad10e962a3c08083bb01c6381c70288b68e97025416f8ab3057622c43a548b790ae420a458c7e710560f64436474b88922a7c1d490e709be00a41f6454d836a025416f8ab305d6056415d84df089200a422688710a9a1f94aeb856b10560fb4343454d857621c40da809505be2acc175815909ba1344224801d004e2bf45d2956323c21f9c0a8810106de02341ee80b087db0fbc131436f82b2007401381010892056426e84d1003a009c0aa82e381560232103c0e32115025604a83ed05c6249416f81b5040e20a445988b50bf62b82103c09507da0b8c49281b5040e17ec175ca1115c5081e04a859282ff113c224974e812b081c1f682e3124a0aec0da80950bf622f446f88b711422b9a04ac2eb02fe06fc1f682e3124a0b7c15d81b5089e1124014801d08960dbc19181ef012a1f7494488ad0d2e31a457a8a8d143629643628a1303f20d941de87d3010208821b7c1b507da313c103817f09be113c224844d0fc249bcc608b6e85d7081c1f681b509be113c014844d0422233462782eb26ea1f8456542eb836a0fb410888cd257205fc0df82e30ba224941918095115a22bc2a642078e960fb40da8925116205fc1758323012a22b41d181bf05c60b7c15d844f089200a400e844b30661f74944869718d21b145098a1b151a296457a808106de1f4c103474ba5720fb40da8925116205fc1758323012a22bc45681bf05c617442a6ca8d15c22bac3eb88db0bea162c4988acf15b2260429c854c864700a400e8c8503e10bae492817f09be0c8a0bfc2e3124a0bac3a596bf02fe21ea3a5c2eb07da0b8c49282bb036a1d2c2c985fb0fce4a7419f474b89be00a451342eb85be06d4175882905d60fb41718925036a17ec508874b15c1284645b88b515f9260e20c8264867f0cfc573889d15c50cfe45a88a316090bae175833f119b249417185fb07da06d426b88cd098a49fa46fcb0111462b82466ca59116e294a458c7f705c6113c22684d70fab215c3e7c4c5074d0cfe17587db124a0b8c2fd87d50cce0fb415d81b508920cfc3dd8e4310da0fcc545433f8fb61fdc2278449089a215c99e88bd105631640e39139074a2a644518aa285d71f5433383ed05be06d43e78a9111620bac19f8449089629740e38667089e313c57f870b05e24764183913085d71f5c1f6836505c6174449281b5089e113446685f515a6313c2c58add0a7215344c188df239e29b41758c6924de287c55083a52599233653a81b491630b8c26e84d10b3616842ff47cf8faa1f3c1f681b5115e22b417185d1124a2a34570858b0bea2b6456785390a9a260c46f95570b4a286a3eac3ed05c6249416f82bb036a1f5441481e515de22b457547d5889e11242fd87d530f22b7c45a8aec8fab079456f88b715d51b7e44d8ab687db0b8c49282df057606d455883ed156a20a416f81b5156222ac55584d70b4259321f6c4df089e00a422685fb1556227c4588ab715661f6c45e926f14290c8e1eb937085c7249417184df05be0c8c3ea8ab486470b7c15d81b508920c8c1f6843f155a19d441e919f15621b1c36f86d887db11240da82bb0646299c5088be305be) (q (ReplayFast.packedGroup 6 0xab42418081011a137c268802309ae030419182210eaa095c19b422185fa088452d433789a200741e880ad0e6e3d9a191c4df09a22d6c268801d298e0ab4241808d0046037c26b80c104ae03dc0da879f15fa081c175808109be113c22583230d8a1e4c3c68f311f7202d43bf8a490d7e18b41ad998c86470ab4241808d0046037c26b80c104ae03dc57e81b5040e0bac04084df08920c8441e883f0f121ccc39b8aed07a60c8c3bf86f5087e0a447c64323b08619247d540df81ee2bf40da820705d60ab42418081011a1344227801d0046135c22591d915ee037c17d82f91536296c36b83d1015a1cdc110832125fe1712190c01d0046035474d92051f65088603d85a31439037e07b8081036a081c1758413027210f41be837f181e287403d80f7010206d410382eb082610f41ba8a8f0fa6112c22791d915ee04e41be8c0f03f20dfc50e86d706c610ec1d18afd0442070c1e996b11472037c5f6892f123e0bcc11142db81ee02040da820705d6104c21e8375151e0dfc50e813906fa303c1b1843b07462bf416d81f717ee088c1e9891b2d6224b451c80df17d90bae58288a516010b8e2d082e281ef03dc2d082ac83cb23f43d3864b24a903de26884d70a5a169c04083810b3606d410382eb082610e4014801d004e03dc0f289d907c60f8438286ff01f607b443d41e5951222ac54640f7863202041c081b5040e0bac23287f7082610e404682d303ae18841d184dd09a2007401385ff01fe03dc5648a1915c2038419b864d107a28c44a383210646079483a81c915bd0cde84a87330f262b7c37f909281ef1f4c4558acf1436176c61280e1126226042c7960b15b1020609c81b5066e123c09c80f7150a2d7c09c858b1552165c553808d08a62ab495c8b59149e16941b38a17010221d219fc197001503de19f848e8163112422680f70bea02c219fc139011a06d422589d90d8a2ac44558aab0b2e162c2d285a1154e2aa450b8aa508a614e40838aad25724a245ac8a4f155e15cc1b881f9131626d448f86ab0f225b7a190ca65115629a2175cb0111562b9a103c1b510ee081c17589e085e30dd420683cf08710bae44c88931605081e43b81b5040e0bc42cb832105d60d0c548808d0896162c2d085a515ba2b0c50f845306d22bbc95c928914ba0cfc57c42eb8b2e0c441754343836a224c1788597064202342258a8d0b1616842d28ad9157e286c071836925724a2452c8af5067f0204235887486432b4c4498ace85e30bc4449889515c10bc657f889f15c90bae3fb84df09ba007401385a50fc24cf441a840d079e556c07d88c2844b0c2c33786690f46647a103c139040e06d209cc1b5027221dc6274139844a0bac58381b5089e1134225832125721f749448a5d24de2be409c8aff06da0bc40fc8aa10fe61b4c2c585a5061a100456e8a1f020e24d448c82230b422ae2190c2eb011a06d457781390b422b0c229859715a50bae0da8139044a165c17581b5115a023416fc0e305bd0bae0da88ad0842113c226844b25721f7494485a5189e2b3c52c8a1b15ea162c93787d106da1fcc0fc8ad9153a14e4083830d08020eac49a8343125626349668573151a11ac50989d885c72b14579845315a90b7e2d08abe8577137c0148bb4844b06d4210882882c3023495c80e395d6114c56740b18fda15aa04acacf01c62a32046c1b501620894171808d0fee113c22684d70faa02343ed82df012a056415d84dd09a2112400e802710da20ac0aa80ab02c2056c7c3815d1e950586841905502c23cea171c08d0fb60b7c04a81590576137c2688449003a135c438886b26960b8a16fc2df011a02540ac801d004e0c8216fc2bb09be00a416f88b105d60fb443842eb85be02343f083110fee02540ac84dd09a2113c00e844d004e215c46196e301f6169430042df836a02c4112cc4f01620b7c0da8ab7040f2d7455a40b1811a02540ac82df036a1374227844d004e0bac1128ab5040e1f84937815501620cde55588ab1561081e046809502b20074013820706435b84080420785be0bac1128a85156a023404a8159057606d42278449089a0cdc5f183f724de1f7c55385e1040d0bae04682bb09ae1f6c4128c930f9e21aa112c08d012a056415d81b509ba134422482eb0b3e181c11288ad064246542f08ace844b02540ac801d044a009c04682eb0b3e040426884dd0c0e11245488ad301c6422c2ee8ae50daa1532175c2eb012a05640468225003a009c07c8337057606d422488ad0642423c54680df14350cde26e84d10c0a165c3034321836a20f422490f885d702540ac8225003a009c07c8449143e2a4406f9060844b023404a8159036a1374227844d004e1f849378155016204e653a88ad115e2b82058c08d012a0564268801d004e16942cb80fb10f6230cb4e880e811b0b7c0da8829064202540588225153e0ea4046802702b213740aa81b508920bac19f91e1149204e47078c9307b21f9c1b74225864202342c98337044a0c443f38c9286430b7c0da882905be2acc04683bb057606d445b8c930fc61f9c55683210dc61b2436c4337812a056400e8027117a1f32046c027012a056426e80b102aa0b7c0da844909822acc55b8891156a1d2c45483370dbe023219bc2df098222a45428ab3036a2adc4488ab5066e02540ac801d004e17cc08083ae9153) (ReplayFast.packedGroup 6 0x88c07880f70d9e0bee0bf8b0281e3088c225844f0162021c36292c701e203dc363817f15dd03de0bf8af881e3137c268844f089203dc3ee81dd01e1088e0bf8afe810f02c426f8029010e076e17e9416810f134426b85310162021c38288290445021e26f84d1010e1d3c89180b1065e021c17d8aff15d60a0417b84d70046030422490fd05fa2ac4225982d03b608d41488a8d077a3bf4cf642fb89ae137c225844f01624b1c19782f70efe008c060808705f6223c268844907162ba453c876323420a041868fb48717112c22780b1258e0b4c3998af9139a29fa197c08709be13443a79123065e29b421b8a68865f0cbc39b873515dd0c3640180d485f7112c22792c709be13443a784d70272020457f8ab515de2be417e82fb14da29fc3bf87350ec6470a043c0b109be1344227844909ae112c111888f027202041038ab5160e0bf417d84130eaa021c96386970efe1e9c443408789be112426b82370dee30bc043422396c606d2102c76315f507563fb8ad0820f01ec0838902816302c40bfcb63010104367b088451eb503de227844918e502c60588673160503c63aa869681632974169837301e203dc44780b114fe07dc57f830706061ba4218843329d22a44a7089eb123e2754bfe8223332606fc03d8ac3143e043437a8af90ec61e72086c44909ae10fc2d19722816303dc52e83730ffe0b4c227844b15fe1ba405882f911ae23448ec8af903f205fc4f5891f021a088a0bfca5d15fe1ba444783731015043652e807b00fe287c2d18ac28163297457f86e901ee223c078837305a6137c268844f089229b43aa810d0162081421f87c503a902c607b830914ba134426f875514da043400e80ad15fe1ba444780f106e61ffc16997a302fe071446780b115a61f2c0ead6e5180227ac03f891f15865ff437a81f915f102c6011859901624c0450f8a3b00f6028c74441c5918a627207bc0f114ba0dcc3ff82d3089e1134011844b036a023409c820703ae2ad458387f9082603dc17c91d918c22bfc54d8a6d15f21ba40fc810d2ffa2464490893f13da0714bd187eb2ab61f0c9378a3b0daa206c55083b303aa292c31688672001071626f844f040a1f14404410d837e0e2a07bca7f040e2c1c07b94cf154210141868139156a104c44387a7111629740fb81b501e20dcc3f787ff05a6113c2248c6115fe0c0c80086270dd230e45258add016a042449c923f123e1d8ccc98af90dea2b0a078ca5d06e61ffc1698aef0dc6071453f81f701e206d409c80f7040e2ad458384131116182c63090010c4e292c56e81090f92261450f859915a503c652e81c514fe07dc57786e306e60b4c44796e713d6247cbfe8223037e071c03d8a91143e0c1c3a284dd09a2009c218808501e20434303815107ce4e1451d41c594ba2bbc37187ff05a6113c22585db111e5b9c4f589d5038a07d40fc8af90d8647643ad8aff11a21e6c17c873514d907165778a5d0ffe1b8c2ed888f2dce27ac48f82d32ffa071453682f90cae235a2edcaef14ba113c014801d089604e41038ab5160e0be48ec870914da07b45aa43bb807a0eea2ecc4e125d50db60b5836c8b8b13b45a745a7889a24f22cfc2c328ad166e27699f88b2713dcb154573914264fa173c03705cd156e28b92d28a9f00eccf8454d8a062d3229cc51531f5130627499fe8467191c119448f8a32550a0e9c8cb03a50b3627999a684570b3411544658fb617c2210c4a91701100628f86b887db104cc2c4081906e02021f1d25f23e10f8624c993487b362d4b5043d389da17621e8c4e71b710f3e146855a87874d6ca4843bf806e560a1ddc27523cd0ebe020947a8753139cac04371806e62121b7c06f0c510db6276959086c713b4c37434389d253fa19bc4ad29690c8e26a94d486434d6c9ca42f18ff6475a175c4ef24510b9e13d98bc85b713a4bf942d589da4e2a156c443308d089613697fe83cb09a4adb40f7810204e455a8207160e023416984d709a214c4241802325fe03dc12b8a5d0826137c53f877f060607dc0f286f90dea2c0c57787c9143e580c1f0878305222a440e38f5683cb020409c8ab5040e2c1c04684d709a214c4241802325fe03dc12b8a5d313a2bfc0f28b0305aa1ba43c18f6481ef020409c8ab5040e2c1c04682d303ae135c26885310ff2137c3aa874f0c420be43bf86f505a902060da80f701023182110c1550419037e0e38af2810303dc0408207036a008c175841301be229416d8221151a0bc4aad8a9d18c61b541df8a47200218b497f99dc8443037c15681b5114a2fbc06f82ad036a081c07b82eb0b12229456c82db0ff2023416981d70102104c11084390c420e8c3e387ef089e112408382e7125624c4496926513022794ab086c50b2a2b3c29c80e110fa153c30588390dc208943d3869715d5088606f82ad036a081c07b82eb114a0b6c241808102720234014837f06ea32741108a1b151a55844f2892d05ce20fc1e183b107a62a7463394cf27f20a0c03d832085cf309452a42db836a2294040820701ee0bac2098139087610f41d1836306fe0dd464e8a1b151a088494b956107a62794b58892d17c2318a110c6c505cd037e04081b5040e03dc17584130272037c3cf8221087a0d241be837f181e2874191807b05b50c8e227844b0d8a1b5c35f8af68443037c07b8afd036a))) (q (ReplayFast.packedGroup 6 0x112422687e50be615acaeb886f25761a1a0b0cb63011a62742cb82df010262742d28a1b16c6165c56787db0fee041c546808d010a113c224844d25720c3452c81d7043e1f0c0df82050e9a30ba083cb63011a06d4c4e80850102112c18887e7192605cc5588b01113a2bf42cb85a50b16168450d8ad9157e038c0b0928914b22bd40fc830d020d05ce04087e70622324c5b181b5010a19cc5d240df8ce24302055c2e905ea29a204ac2710d2102161f3817f01020becc4e82d3011a075c268801d012a02ac0428081089e113401380df02e62b5451787f90826551c36a82f902020874324893282e7037c169808d03ae02043f28c930b2a2dac56240df85a602340eb81b509a2007404a80ab010a020426e844f089a009c06f889902e60f941ea83e902aa074c42b81d50b2e169451780ff0419075651c86870419074e44c887709a2007405584df09ae1fec3fb95d1190628e46298761014637920b9c08103a605cc43841d3810a02042f9867315a105ce169808d03ae021404084df09a2113c26b81730be607549b2417385a602340eb84d1003a0254055808501021374013817315a228bc2d2870101f6055449941738b2e16545b58ac081bf0214567859516d62afa04ac081003a135c01383eb02e60b4c0ed808d03ae02540e981f514c2037caad960301fe1654b2c409583b6025404083eb010a135c56485fd2e4621c20edc2fb010105ce04083eb05f610ea06fc3eb09be1374268844f09ae0d64206841126ca5f8a04ac64131390216c4e85490102137400e8027119602141f585fb03a607d45308189273e05ca042c549010200740138095254a0be407d83570109025600e80df03b608442a48023004e04041f382af011e00740138101146e286c04a807b1d750abe04088cb003a008c96185a30125081654681c314d1037e33980de83eb020446583eb0bf6074c530818c81bf0cbc36281db05e60204c4e88cb011a075c2a484dd089e0074226802701be0aec1a08a8f06ce081410f8a1d06fe580c0fa85f70f060fac3fc91e102ae0c7a10fc07b323e54a410f41f583b60204c4e88cb065e1b14179808d03ae037c15d8341151e07d458282af14fa0d9c10282110a9213742278029003a1134013837f2402580c4e98d270f060fac0f48e13063f28e4080821d90ae08320facb05055e29f41b382f3011a075c0da831f125e247c10e821f03ea07e403d8c83143a1fec1bf88dc863f1f6418f991f07465dfc50e42af8fb20d9c17981f708161d9410e89191236248c49682af063e647c05a83a3143a5dfc5244205889e112c1aa83ff081e25bc208841314fa1b0c52481f7040a02d4bd9821c86830aec0ed82f301026274465808d03ae0844227801d0046135c22587e719260be41ab8355081e64444b78411010a29f43618a49011e287410280b500f63ada17cc8cb12510aee04081db313a0bcc465808d03ae0cbc36280df036a0dcc44c82bb05f21f9c6498d81080a103c49442f991962a4c209954723c2559c30583b285770204c4e88cb036a22640ed82f3011a075c19786c501be084426f84d1089e112c1c587e30e120be4133875303a60aec8ec8a3d078242fa17cc6c51196084417c841307da551cab387770c161f2cab08d812c22278c53b834124ca21f217cc1b514de55846c089e505f210121c5c8cb036a22643e5808d03ae037c64995611b020e2c4f2840514de0be6496840f05f2647c9008a208717324c44c844f089a584485f81f9075a320c55187fb10561f0a06fc8cb036a113c22481bf2daa0e2c06f87e30d3e324c3a689a90386314a1c5c1bf089e112454781c703862bb453587e331ed0cbe0ed82f301026274465808d03ae06d4108846505260cbc0df96d507161f8c06f8a8f038e2bb206fc1bf2daa232c0da83731132037c209954723c2559c30583b3038e291489d8ad6876728fc89d8a8681bf037c4d4438b837e113c2248c930d3a26a40e3842715e50cbe04081db04220bccc4e88cb011a075c2328293036a0ef41974293889e11341c582930ff60ecc3f1927a865f0204465808d16d611940eb81b509a243344d78c93160a0cbc1d98c830ec245d491b8fb50102324c1978e7f1196023401184d7002203548e1991118ce24a42a943bd85e6084437487cb219a26bc64983b331f2320a1d9c44f08960cbc35d41db87660ef444781da880b314453d41db89be00a40ed8404840b10c41028b0088631d943b48af4880b020426f8029193e0df464043e7934202021ded89d01020ef452f84130766223c3259546877b0ecc52c88990ce6296a1d9c081036a0bee465989c8447032c7f7417f96c610ea040c4d111920202043c03b29710206043817f010229741798afe810f021c86f8223076619cc17d43b381021ba40bf8a5c87171b5c52b8af50dd22bda197c4df003a008c26b802708962f645e6877a861b0c3452c82ef15610c3617982f5149d071696381c485fb0a343aa42e1a1e244bcaf28f82816302c457e81c581622bd43648aea81631b6c36386cf15d902060588b6317fa0202058c1c516c602c20e2c1c50052137c4c142dd84061bf435f420799660b741708ab0838b07145b18080838b07141be8087087904e614e818681ef032c77040f1882a595a040c13901022ad2058c081040e2c1a043c0b1089e112c04386c5258e) (q (ReplayFast.packedGroup 6 0x17fe2ff8ff904de3fda07dc0fb265e08441f341cb863a059c0e545ff84ea09ac86a44ad809212b42ab8bce898709d426145fd8c8616dc2fdc54b007e0ea2255c7a52c2d0eeebcd85f31112312a0e9c31d09560eec0e988ea898719bc043c4eb010d0dce146837283fb07f412443af842a09a418e83ae82c713bc2dc81632b5d0f061e082cb12fe4d74261932c8397072c07344498a0a11222fbc16b08462104998894d07790f0638b935d051a00841e04437a43607921e5c2a32d750dbe0b683ca852f20dc9984101aada0a5cc0d85c90ace040218fd79b3396173c3d5869c82031eac19885cf01a605c408041db81a600aa0dcc2e303b621ba077cc55186d03b60dc805106de61fc0f7831f01da03bc21b45f58e460bdc0db82068be70d5494190868be309ec13990d48bc3230c38843418aae1182162c723047a011c60593712cd20e4c9db82c5302d047642794aa81a30cb402881b70e460a149b88c0b2cd2598c1c995f706824edc068810f023604722eec0d3264d176e2068757082a218c16899e10692040a044c28924c2595c04494948b6356b44b245878e3a0a34b2d455389fa5f92271c5c305ed137ea41950901f513762b38a0483a30ec40e844d7ab62063c31c44d182da4c62264c83d0ada171430b854911721ffc2d744b782d643c224bc72305bd07e638e96bb03f11196acc8eaa889f00f40b58269063a072c134831d27d90f6e1ef83da889b06dc0fc444b851e1c74905996c88930a3c38e920b13f510dec3295048867211487a443197c64662213c7232c951096a66836088270e5c9b3441186be0d640d3930c881b1c741468e00880b16f4292829288070d7c1ac81a730c10ffea8e85fe87db218cccd431b863624da1f5c17524b10f9e00c950e87cb141438e828f0ea50f06165825e877b09a418e884107990eceab28ece87370e6c60c43ad82ba002a1d2c305060606ecbc943a190e22fe21c5c2bf16e60c1a1b9c39904c509861cc826086d70b8c2e7401d803a2ffa1b3c01d17a90d9600e940486830074470411b803a046a197c01d139107f600e81fc821f0074087431f803a49a2186c01d243d0c2e00e997085f7007448e42f9803a1dd217bc01d26750bb600e950a85d3007497942e3803a209a16fc01d2a810b7600e94f68577007490a42af803a4bc2149c01d09c500ae00e802a84ab058c005421f896e62820e7c96512b2153a009c0130992500c0e7421d8a96179210bc271108a30ca103d9db04c508160208b9c84070b0429380c325fe0084af1872304ca01b48e6936d07420c1c418819f2a421b820fdc28b32b107e638e89fa83eb1844ab941dd805e00d47ae41db8f56173a0e1c5b3038616c20eac2030dee4a0a0e9c8f9300d07269f993ca838b17349a841c38fd24dba0dad72b2cf2553c210974b0b0e125a0bfc01d01a6012c0a894cd035e0954a024173803a4e34cc2888882c356f4941830e82173c8c10a8eea8213007427a85170c92138c9ab93090645041e970800a81c7085c49b40b18c624e32056c51509e6124423d992d08f102ae02e84890b6e53c2046c4992c09021613b8a2281031ff40854023868a0d3c011402989d21d02013d4f3248a0b6a011c1d705a610f200ec085015a2ac404080290ce602b457e80e30d8a2d8c04681b5010a00740118027089622745808c93068a0d440eb8bcd05a60c340558c430161038e362844f08961eb43f181c5052502b633980290d8a2d8c04681b5010a0204227844b0f322e940eb8c9305261f8c96380b080532d8c046989d010a05840148aad015a165c553845316bd02b6042810700522a141858161155a038c5b1808d036a627404084df09ae2e94559882523c21fbc1b5817314822a9c2298aa50b122aa408489850c165584956888913c60ffc20e8b67210e24d453986fd03ee293a014c16101c6041c5b1808d036a627404088b305ea075c0bf882523c2324c0b987c50fb62b445478aed1492114c185836508062b042c48adb0fea04240e181d315ee075453e8029015a0724535825305ee2a7c1d28c1b21aa0fcc51c4029951e00a400e81f104a62a7c1d282f709be4dc486a40ad81022d8c04681d719261f6c576845309ae008cc4e91e1017e430406a80ac83ab07ec3b1929e815b2bb4040882516c6134400e841d05ee221c0568a6b24321cd47bb41d3889e112c16e41c381c62d8c0da88b301026274083816102fe478404682f503ae324c3ed8a4915da2a3c26b8023017e0214227844b135e296c0e390cd0e12476453e8307016a3fda0bfcb63036a2284046989d010a2e942cb82e282c3038c0838b63011a06d4c4e80850102137c2278449003a113401184d7004e112c3f1816103ae324c5d287f70b2e169494492b90f8603fc3bd808f105605fc4508a9315aa288452f8aa301c2087c03d83a5037e070c75e8ebf185e0a64537417f803a009c07f8ab7150a2a9c50b8aaf149e03843b0807b1d8d058604087e3010a113c224830d05ea0bb40bf8a6281c72d8c0da80850102113c2248ab102c22bf444e8b0101c61f8c6498c15061a02ac0bfc1dd31ed038e0428ab1010262745b181b502c22bf444e8b0123c2291c2018825020e2a341b2808d02e62b3c0718abf0b122b6408489852ac2182c4f692811112254c54e841d074a081c212417396c6627404084df09a2) (ReplayFast.packedGroup 6 0x12b606490da873709fc1c99716866f12b419b88550735202621793b48fa30dcc1cc876503765d8c1fa459f8d36521ca1a450184da1f42192c1b70b3e0a1419296a6881b17241494103836e0a2438e8501081a1d5c4318102900f092c61d47ed8fda51c23fed33f1dd51fd60bb85c3100e53923a5c28d0e950c5e38e828d2cc2040418b474b8e3a008403a8263292a5c1a225c50508950abeb2b9261055e1054a2c468f80a252da0f8c2892cae4984a5b81f116961054cc7461f813a1c54a31861e88eb578c23a44ffabd600844e5417f92ae4f42042c0850ce21fd2054c04b02de53b405484d302fd040608083972b99107e028926103e20ca417d43ed87da107a208c5010821107e984947e882321744544341843209dc18e874a865719045a341db80a2076a0d6c1b70a8a0a1419596a6834f06b40d3432384f62022119c0cf032e04f4487861e838b013c27f851f09260d048ed8b89038906b60bb85c3302a140c28e857b0c8e5c9c64a930929ba0c8a0d3c5030a3a15ec2de841104661a3c0d6829325ba107c5f881a706b6629a018c033006241ca3d9c5bd05ed16162c296048d1f191cb4b4113ad3e175c159811288ff1ff423f4113822606ba26bc16500151336017880288db01549308693051206dc48281ec8013110c2dc809b0e2a133448582ad138e259435294f108da1dac004856d10ee135a33ec1691d7507169e98695038918ae347867d003618ac3d948a98e3a2d6a409c2830e3a2f5a1a0c493068110ce41e84328efb0ad413f931e8a87052417b449fae3e127a290c52100e215f42bd8628893f147c2a1849f1711150e358851f29a618c4409801f057e150c843877d09c25872195c32b0f85073614181cc912f1634b02487dac96161e270956c862f6404146871d0b0e0e5c1318025037606f4168976306b20d1c20d83173162134c432928b0ead21d6ad1845c90db2114273867129e619b44af84cb2ff119b6273958929e50e7e0db9657008e0e7c00e808b303a52da0f2c66d03c9059e01b8166822b492c1ce811490d320fc420916a87a70f4ca7948678ce2634242bc2a9040a017c35284bf1851213e922985e8e9719c43a547b386e61f0a2b5c7a50f6615acaf44205890a081241cc8550ea920d638e828d292d20c638a8370905f19b4a004829abee2e62413c4231a712096274963d27a11f960b4883d27aa0dc447684cb31c914a63358606820b26b43f298de81cb16e4067940b273617ac07280e732760da44a18901020911ee23d96830a51208e33580868acf1c8cafd92bc86630cc42b3481b807209ac053480f84ce1da2405c485287e508cb48447f8ff611fa404c037316d200e3c395f08943607425047ff84da09cc7b847ef8a3e1ac439187ee804f1c5401340dba99a036a3fad83129e51fce1a9835100ee0ba23f8c36d132a50fa1b2c1b706c91bde99c82c90ded07563ca81d48fdf0dbc17b47ed86920b423f3d64b03191f869a288d68fbf1eaccb347db99a6304c3098ce883ab19b4afa40eba506075407541d38a4e0bda0b3c16703a51f66cbc88e727a9046e012811a8fab152c3a2943e8fa719749f847d1b0be245c00247a389de1e8a2a9c7fb0fee1c1a256c4ad2992154a3e7c6670c410ffe280886905325f0cbec83fe8f9b679c442882f05251f2e4c88a0c8f9305a49ea922704391f1e41592a08f8b50dcb6681cc8f4700e413a945a8f3f144c0cb861f23da02e20dcc1b905251e76672889d19511b56c8e86d50f3a22d44518d948f3b1b54c8e8d3b113634da374c49f0db61ba223cc57708f11e6e2db86208f071c7414487548eef1a9468047759aaa35644488d568ee349843a0c0f133c11c9e267996086df1364cb1426f84de0dba10ec4e704391136144844c83f314040fc41618d8a0582085d987021504262de8108820f028408342038f0a080a0d6c49f035917063dc874087a3027c1e8411b8032046a268c4ef09a104762e0811c840f138410340c5b20a03121dac35107691206290848086e71c9c1b943ed8a020fb22c9c6570b251da62738b44898f19dc26343e381a60f8a3b2d8ff10451d8e30587f087c314541f045ef8cba17ba3a5c0412bd91d162768b5087b70f6c9bd41adab6606b23a0c7af19950f4622083d08787127c1e140c58f0a031239bc36910e91cce3c88770876b0d6c1da4709b38e6732372c4ef33c90f2651a86e507911c062ac945c8dff1ea43db886e854314141504543a50210543be411b8a86046c2c1461b8a22186a37ed0fb067e3f9a250c51f00d61b6c25084012e611be601a803f00763a1237bc51f08022e24374d4a129de0d822b9c57321e91b4e20086d28a53045401543ab8a522e345cb83ab171d1b8620f81728acf159c07e46df970e34c46ba88971a5d1b6e3fe97c483e306dc14481f08db3107c20d87808daf5eac0a846d5b23a35cc6b7889d1a5915cec648f4502d63eb2216d895085a49742b988a51a7d1b4ebcc94a125dd1b3e1c482e4886f19bc21b46c38cde188235cc5053311162628f87170d62658a240c0713216162424046ab82d617ea343c41f2a8d19ce75d956d1da519a600d84608c63534c03986308c9b05ac98c4631a942473440b99088c53283c05f4437886e4f42310c4e70c41189e02281da8c434f444ca821c8c2f09bcace46078a962302300c1690bf9)))) (q (q (ReplayFast.packedGroup 6 0x4bf411d83c2884f16dc27584410cd614a48c093d10e6225044ab411585925594064972b0afa147c03586db008e385408a42c9894228e476a84271dbe126427c9981009a147c5c48ebb1dc63694391933926e64cfc37b82f7107a0b240ac834b0b6a20cc0a4852926f620a476e44278a3e12645c48d9b1d0a3a6c39184271d32534c3588ba30785109e2a5866b084e4f4251cc4a12c8e3b62250d72b2c6215f428f806b0db6011c6e3811589421c8c164811510b528de28c84f70e2e1a142f9cc4b0be605ca518c5190e2e078c1dd8a03053228c251ac5190e2e1dec843979494631bfccd48c3d2a8d28be41e842a945715243338a2c8ba7129c28c84f30a5a1ac42e9482f84da20ba514c793165d186e8cd908d0c3642f2499c4d50a1a24cca3686ec8e8b1eac9fd42df89ea0b7a367c4f50a3908ee11d80732bed109eab28e8d0e4619ac3ca87451d1e109c9b886cf1d0d20a60db82852d4620a2502cb7d1409289e6e4872301a2109c9b88f350d9e002a372c5f10dca4352511c9851dbd1cee41e87930e75288606590e2943f3b5425790fc90130cfc21f824b10123b3a50ec0c71dc1286e06490e294331e4c6104a178196437250ac5c30525284e27b871714060fcc3a7429f8a321c5c50783bb053e26ba508c7e30cba1a7237ac6f523e90dae1b58292941f312c2f9954683c7146427b871703c60eec3a74627989622241b783552505106e24e940e86b3034c0b895792a1a0e5c1ac93d70f6206f49a3841b0c4d07de27a81f6940b0a1c0db933f05ee05bc1034809842a3012387c54932ad034639193710626034206dc171008a631c06d897c89c713d428c84e285230a4440446618a32126c330470d89f253b21c5c4b50e1d01a6034838a85c70b8c6c94069846a146425a91f72eae4f940348067025a1354924438b896a090c903870d07163842498d06320d24184498905a918b436486090df1262435a3bbc78f0eed0f5eb2b9261036e0f5c3f6469ba1ee431c83188b721d1150628a849d00d6231223fc28d32021c74b3c849d00d65cac23f88010a82131c34d89fbae0e27ceca196b28c4f4edc313480189ee1c74cdd46a7ac6658e4056435981a605c41cb950d140a0d7c1ac8800881b145c20645d78196031c7ac412793c64372089c1d71b59042613f83972ada05c4270950d04c6006c35340d982f2175c08980d90211044e0898126919f14545c497ab119d1a9e13f80d32ada1a9cc0d8171072e13842e582b310024f5c131835f2a21098613f826093db5eaccdd4839853220e24f5c2630ee609724f2d3d323b9236ebb98235008e236a3b7c0b50edd278e28b82dc91b712d490288db2ead235eb1884b511ad2786bcd844a8f8f13dcb2b97810f8e1e0a3f6c71d0512595c93081b7292e10543f649d580be15924e9c0c91955273625a9756939319c4a798277309d1ae638e86b8936f13b4c948845339126d638e82dd081a26d2072c15f01c9072e13a81ca8bcf63142f34041808262e2436c485279912ee13b886c877b108c1de40078976001a1f0d8af07c1174e24885d29197121446549b585125eba1b7c4e106dd080ec8282028b831eec2e049b18376521a018c03500610ed61a483b4935f13dcaa449ad89ee512a4d4c5cb2c5d0c3627b830c8993184426441c39752070a0e5c03703950406c468100934313b4c224973888225ca263c4c7045d03b63d880ec877b05ac1de43e18a060f82102c78f04092636241964480131e1c00442e385c621aa4c5d4332e450eae60383aa930b032c87049838e3a5e04141859e9303032c86b496f9db2259e06590da92a7129c4f9494da1be032c76e43d3818e3b6201cc44100721c5413c867107a524fe86a87a321c924f601c82792a3262e249ccd6d30fa33e2009c0cb1d2d001e0038012926f031c78047d389e6145424896330a5e118c3e9994e926b3e8c4988f9a926723d44b295b49263017c497c4e7283d17b6277994a8bcf1c741419707290e509a25ec5ed097a179a496c0c91df124ae06389269253032486b492781923b42492c0c920b9248e14181f89243031c76a432389e20c8a48fc0c9218112a6bbd84a8923b09ecb5c491b8f1e1c5413893b290c3129cb2c44a9895259622e9c51508fa653c00b96328817075c6e640e38cd613a44dd895901c663520fbc65510c107b60db93372e9e07b2071c455106e174a031ce990f0e3a6a030c66f00821a94285871509d21e1c46580630eda507c4db876b124e102c0fb806101c52466b4993b6873f492cb2b839d073d245e04a98ba921f032c76740278f16009a481c515093647fa480d0d711c3032c76a48d78a6a010c121920511ae025a46fc4a704865cb404b88db8a6a235e03485a50641181630292ad1a89234676996ad1d9d233e9aa99ba8a3b14742de8292868313a41a042d79196000416b876c919b491c3c7848510ae512476742ab85524c8a031c8cb0eda142c3c386a50e2a1dac20584e9283e017c03182aa919719ac27489669193602c86247718ee2603a1ebc3d70e8207a2462d6830c4d230606490de917b106cc5848b9902e0c82433c50310cd21a686a886921c9219e2e1886690132024184461f8b76187a45bc2770a9605ac43648b18b3643d2456c6711049125e2818496915757747b6486782ee1812431c73b30b6117242ec27710cd) (q (ReplayFast.packedGroup 6 0x31c2f981e701ca3d741dd898083cf039435b81e70be6039427b80cb23ea668436e97a5096219440f1905c83cf17cc07284f70dfa079c06591f533421b74bd2800b090612c432081e330d2436a0f3c6fd0be600d407284f70a321c5c14985b50b9a032c8fa99a10dba5e9424184b10c82189c0f1874f21b620dc2a581e6877713dc28c8717324a0a6cb2984b109321b741dd8a028dfb1acc07245f381ca17cc35bc64b334117ce07286b70be6039427b84690d6603248fa86dd096612c40f18ed08be703942f986b7a3ea12cc24c8ed68d671944cd045f381ca13dc28c871708d247d4cd086dd096612c43288e89052617cc1b78a030e9e0a8c37f83b3b3521afc1aa817283c7146438b8a3103c6283c4d640e581ca031c07283b3130226247ae43b381ca031c35983b30c964eb47b346b3876641ac35983b301ca1adc0638f668d6f1adc4c246f78916121c8d646b789f21464c9296530906066c29986dd087e16542d0911d006a4454ce3912b0a96358c6b288a508551ace07289f9018e3d9c1d9c0e5018e0ecc32593ad1e6a039406383b30c961acc07286b72d6a1bdc37e4711907a1e4c39d99f30e791bf6a1f895712c6256429193ad1ebe1be649985328def122c24391088d6f192c29193ad03363d82359d919076517ae41e866c87670ecc07280c70bd6032c82e45eb93123cd21d9c0e5018e0eca250c27309410ece1d980e5142e039421b83b30bd61acc2a58f6309f2594cc92843f305a446c28c85330dba44842ca87931ac51ace7d280cb1312459a2f5c3b3096264947b143b381ca031c1d94497b3be444a1d9c511086e039401a809d092e17ac359854b0b6e1adc06590df09161fc41d998408d6f13e428c84e92ca66494299843f305a120c320897303ce1cb42ca8d628d6726244b345eb81ca125c21b8f611eca032c2458f590fe20ecc7ad974d0015125e0728437092e27e42eb4497892e27e428884e9088202cc2f581a9067e0614106800b167a25ec39593fe8bd70b4c0eb849f1ebe121c3f8974d1eb5125e25899251ec10ece0cb97ce85db146412b84832c9907beb238f3c81cb07bc0728ed4822b26e439d40e583de3b7c07280c901ca07bc76880b304ae120c75d85192c9a3b642a58169333e0eca072c1ef1d76045435981ef092e00fc27c851909d2192c35b89f705da0bdc76c85b50a9650fc4ab895d23de23ec91285e10bd620f442280e51d9917860af800a892f1acc24b811583de045476b81ef1d761acc0f785e109f227e436e8edb0db63b642a5943f12ba48942e28ee28dbb195ccad46db890a3b722f0c6b30bc207bcc8a8ed109c602cc76e8edb03524c9433588088d6f13e49ac46b383de3a2231bc51909ea1eca2f0c1ef13121be474284e9086e3a542a595651d1622dca798e8f12ae2574ba691ef11f648940728e86886f14640cd41ef83de43fc21b81ef125207bc21b851928d612cc86b90f91eba13e49d79671095e287ccd2998102b2099c3ca90fb22062cbc9928708886f045431b4427a3e658ec13ec4d504f907be08a81ef084e24940598257090610dccbf9062886f47cc26a85350a3210dc834442783de04542f08bc70dde178405984b30592032451290dd02d2152c2db8427333e194c860823d139a14d42d286410f9e1c422f0c0b304ae120c2f0461ba20a05a421386ef220d178629a91f309aa1464b1d86ef0c350b163358b2e83df045423b81ee83cb079487541ef9e6a3d9c2598637059207bc7ac8f611ebe3d943358795090a1f547ad8a27087e35220f7c4b305923d842a599192c763d8c7b585c51326256c9e88dc71b92199c3388f57008e06dc11e82c50bc207ba31bc51909661bbcb1d91f30a6a135430dc43704fb0adcb88936d324209f2251c66b0c4110de16986eb048653ac099812b0b4a1acc92442c98a3251aa092c179072e18da08ac2c91daa0b2476f82c91d760b2409281152c8e02cc76782790ce2460459b43d9900a095a164c125022a0b24251843f1252591cb95856d0a3e01ac36d849d0946028405982d323e61bacc63853509aa1904a73857d2c7655542c682470032025c11f927506021b643c0928102ae1bf40c2861b16662ce436e8b3c8593045409282c9178e045409282c9124a539c251982d0166591c1ec8279230228921ecd0cd2192432c182c169084d0b26275851f00d61b6c251972b093a5dbc16986eb23e614d4c6384d509ea0b24a73857d2c7655542c68019012e08fc93a8301118e1b643c083052502099c0ab9551014e23ac4ad9115338e4f4483542c9893a47cc27a84d5318e14d416986eb0a3e01ac36d84a3087e5cac050982d29ce15f4b1d95550b1a006404b823f24ea0c0436c87812502055cbf381851a49075624c84f933025c7c3f74125824a1264c924125822a3a24b188f5d2c623d9cb1881252c623cd2092c4a32cf21adcb95851f00d61b6c21f849d024a591ca7385771eb23d8c7ab826d305a10047b08dc71eca152c21b863f1eb63dac428865707b252240ea4125894660b428f806b0db610fcb95849d05a647cc37598c70a6a135427a94e70afa58ec2c6809727fa08fc93a83010db21e049408157030a08346924115aaca0b2408a89d3125a032409244a18f2e1f92092c1250477192cb5a41259d7a385428f84991712028477a96471de604942138ef729a6) (ReplayFast.packedGroup 6 0x127e252964488f31554c4544618ca2167222fcf21131a095a22ac789277510ae9f489db326614720e5c31d0395109e243943e883f1e9c2e0441b916243b21f1c05513ca155c9c943b38e2a1e1c4b443a5896246d21b7c71d051250720e5c1cb145600120ddd901051a1c742ab836f037650a4a649499037a27ca0ddc28d0e3a158c42a83730fa206ec4fe833a8737190c119439589fa1184315845e86df0a3438e84fd2e0e1d94334436b8a8a27921afc2670f910bb6bba84850b610b864ea978c81d3199c07481e883e34e9c26c927c80a3014420f806d03e10afe2529393145a16cc2d580170fbe1f7440c86f3069614e42c1429f896e41aa13fd9ad1dc505464178f56829f1464ca840e5803a036e25296f480d305d49d7401d803a036c49080db003a24ac00e80c701ca01a411d82d303ae078c0a780db02a23b7a0a7c01d01b624ac394801d01b601a407280b305a60bb40eb814f03c6031c05981a90e52028476e8cf31db619ac19f9565087e3b3c59c8279031209fc60841e38a3e12645c494d30d624fdc318801f002e11e415f9087260a4d3ccaa8661101a163438387eb01fd053e00e806901b6039406382d303ae02cc39482ed09323b6476d97a52c76053c7718ed304f656720a7c4d509a6034c28f8b8902e225f40a78b830da5036e034968901c9034627b8717053e280c3a78a13306d01a606886b701b603440348151803a078c49540dbab16034600e80c901a2435c06880db1256007206dc0e5003a03440348437177a2f1c05980db0ca619ac24280c90dca436a06dc4b30166032432986ef2c76036c86e848521ca06a419f8a1881a30074068815112410a8676a848921f90346068801d0166095c241991682a31bbc068c069003a034449080b304ae310424284871db9034603485190966109a034c4093232034403484b1322a007405980c9144a58ec87290e121ae435486e85f12b39034603484b1322a146400e80e50166032406385352c76385487290db21c2435c768864101a220f4a58800b2fc209e48604069803a03940348099124101a616984b1322a007407280b303ae01a40a880c7166e58ec76d8ed31dbe09ec771959d1da5034606895d101a60344c0d8171029e22243bd8bd90d5a04a419886d70f862e0cbcc85591351053e1ca86d9029d042645582e0803b146400e81091eba435c23388e08213007407299d51eb9007600e8523021213dcce841e7acbe0a82084c01d01ca0d7c08481e706d6032c870991909f24c74c1e90d521b6437c860839b047643621b5c4f906d603920f3d9a51dbe08ec1d280e5263a66941b7991903ce25bc76e8ecf1da63b5c3ca86db30b90e96072931d334a0dbcc8c81e70c9613e47798ef71dca43541cd962b1de10e6e242985d13ee15c21b7c4f906d7148c502435f81ca6754084c01d0a460d7c325810904763d9c7b28f5f245e122c4ab895912c61be21afc01d0dde3a22084d919003b0394084801d13ae1024920827da48e1c5c27b851905265c0418f8bd106d61b7482b401d803a175c08482618812078ecd0865109ee1b74bd281e282130074072810913f267544c28a1709f20394cea804b019649048f486dd249e437c86d826721ca05643358a2883cf60f40724109803a03940848f671eb6079c7b28261086e3d82130d22f12ae258c0658f5909161464ab297111eae1a8cc2e86090f263d7c0fecf6b0cae5ad20f3c5d71ece64540868f611eb63d8c05981e703520cfc26b8189337e2d020f3cf67322a04347b084b11ec6144428c84e91eb6371c01a80b3093e3d7c243946523e614d47b5887109aa1904215854903ce02d415b8cf483cf355c2db8c2317061b640d7976b2d86046469485af1142528c30e8159133a264498c4109803a03947b381090bae3d8c19f851100b601e40a88f65245e255c47980b9054e5594c75827f0749054628c84b123e6519426a936d056e0e6c1308888821302cc08485d681f7110427393d881a305c4a8684e112fa53340d7976b06be04641988701269d007600e80d101ca49044eb871709ee146414999cb0dba1c5c27b851905260dbc8fa84b109320eca068c01d2b163a2200ec0e5016610dc00e99d509f211dc76d81e703520cfcc1e86dd1dbe3b6476988451da221c421d8c1f1dc5007621b827d1d12039405984b31ece3d646e48f631ec200740d4833f01f603449c28189021a2d04b1d887081f73d9c072812f09663d5c07d99d31ed503ee1368671008a20f43cb94010c7e2cbcc5f89bd0a92056448980fa803b3d847b18f591ece03940978045096602cc06983591eb600740c781fd054a3d5c20d86573302134c0a8815909761524a40961283fb02cc1ac8f5b01a613a409784b324963d7c4e68f650cd61e54242985f137226f44df896312b648944cd959308aa13242b685491ed6195c2d5401d9eb202cc0728f6706b23d6c04a810d1b92371c2598519003a0a947ab86710836195c0fe8c11182e1f8c9a2869e83fb1c8c069812f008a2e0c36c83e32b7e64e4ae981fc88373d6c04a8f67021a21c421d8f6b084632b200ec0d3025e011425981b7249600747af9621139a3d943ca848518410d66097817106620d6213ece8905a6075c28c80e509660114097806923e658ec20d827c8be75ed460b41e7816602a208ac9410229039607286b70be6))) (q (ReplayFast.packedGroup 6 0x591cb1d96591d9e3b8c59b8edf0f1a0b9c41e87151da60a1402a89210cd6209202ac51509325a0c5c484f3015a01541f185772c661e9c3db85452e26233c103406b80521454a358029036a00e403590c52ee624a2035c02929ce00e403590c921960c14baa90ce80d700a4a7384992ee601ac12380c9095a0c1486e406b808e00a403586c50a2a037423d424780525dcc3629679260e145424c8b8901920e7c8704075807200a48688a1d2ee6286a01cc029018e00e403a81b51dc101d60148039036a031cb238ed902d240741218ede8073031c36280290932091ca7393e913b63b8476a80750a2650d4c53892b0d9e5e0476c8edf0a9600e2123c02901ba09ec14b910121fe4074b238246852f031c0148297223e44a41829647222d0a5e01482971db63b7c182964707a50a5e014967933a61a8cb238297223a444413c8570852f144c14b8169060a16dc361864322550a5e88a91190e2a1e1c13c922d10f2602213dc02904871454bac4029818e00a20b1c0e5221903ae00e910081b312941f14089831a0e82014c09d016600a476b80e51dc2249c0448edf01d63b3c13c80d902c63b54051825682c71c54278844309e6208476d84611db262ac9ea40d99dbe3b3c6d280dd1dba4074378816902b6036459b40eb8052022476f80e51dc236a46d2803701d63b5425293ab0d1a0f8c76c8edd1006151476940eb8052039477080891dbe3b5c49380b304ae65fc052cedd0147120c29a963b323219447718edb2a323b62044c0291dae249c0728ee100be037405980a31d9e125414a93f501123b5476e896505da12144ac8b370a9e58d40cd40a3924e13dc0728ee100be143404e80a31daa26ac76e974309623b6c29a86410ca23b640b485b705061da2051c4f701ca3b8425282cd2c763b6c7719781115250543f18edd13061d8a044c49527ea3b54bba8edc805303240518bbd01ca12cc221850d21c6058c49484eb0112438427e871521be5194872878905ce43540e790db09ea1944a3596450a6e437432d800b02f262649df88370a9203ac01489bd12b653cc05241cf8f121c54275854b007220f43f290c1104a099c11e990323ed02260648bbd02c624a428684b3013a13dcb0090dd0112190432890db02d216dc40787c8811302cc064805f01ca438c0b18929039e199c275975d0ca6507c04490c0839f12cc27b960121ba090c86d86512eba073c329424382d20bb42db90df0c421904bae416381ca438c2598e1701ba02ccaa7842109f60b3433385490aae1fa486d90dd09de058c8708495096e43020b1c5b709de110c70b8c15013a1c54cbc865b1372239c005827b27aa4d5486a80eb84f20296b2590c0814712ec259963b02c614d4320864b0ca2028c88c91272242237c09585b706be440a051c4b32c7614d4328864b0c82032460a80eb0a2612ec06e80a1013a0c0c3c4824304ce028c052812b052e38c488d91132246132c389875d0ebe13dc42382330ed21d4c2f7800b21fa0bc45fa42438ca2192c32084b32c760cdc46f8243099253ac0958667026616941c5832106aa082c1838439053244548c090fe860712cc29a86510c9619040648c1501d60c0c1e4911310620cda1e4c6510c9612ccb1d84bb01ba0284059824329d604acc639137026616941c5832106aa082cbb58307293e251c0ad8b85016a2cf219bd11b2226448c2db84f705d620dc4544303896658ec29a86510c9619040648c1501d6144c25d80dd0142027413380a3014a0f240958e312236444c89185b710f213dc42382330ed22fec00590fd05e30cdc0c6412b848653ac1818309025604cc2d2840f05e20e2a14bd1092236444c891970f2cb25dec4c782968793144c25d809d01661c5413c851f2212110c1e4451f8e52237c46d90c9218a432c254d51904ad0f2688d91130b6e241c2cd4163819230540758163061f1b14259963b09765c643778535220a446488881c930fa1aecb3b8251060e1ea447e95bc83931e34352978b20025b3461380b51a01058e36284b32c7603ac25d84ef02d21bbcc6385350c820f243339677061e08fc11a85ab09e6108402485490fd216649fe98e90122058c0e4851f0f6240740b393b72e8243c20b1c067084215242e8803701ba028405984a904ce0a640b1818d2cba002a254c067084215240b484a9106e12f44c791ef0b6251d43b1800b1c8224622d8ce2d0bcd16ae0b486c50b5610fcb2c82832ef516ae33388370fc616ac2a593d1132a12f22d5d1030ec643ea187c0970b4a0c3a1e4c1690ba21b1425d80dd0142553c2d585232cb250cc3938299031a1bfc1e486bb24fe198a2d5d54f02d2174480e85ab05c2186a2d5d67f218915c69ea88ef138248b4c2891028a47442c40590fe8a3f431c86790d32196110c28ec715022903ae25d80b3221a12ccb1d912d0a3a4404aa78421009213ec46f82cd0a9203ac88b911f09de05a42db86430bca263c4cc91ef11e251d49ea800b04ce44942598e3d0a6a165c2cc830f31d2024411f89188a3b1474333851f090a4494b8c99192eba445c88f864102d21e6a28fc4b32c7644b4b8c86ef222e180488f451d89661324892848532fe5964b8c9433222e099cbe444fd81920b8487044c98966090ca7596752eb9073ebba8485039d12eeb7b801c896f059c0dd90d484f713bc38a827b2425) (q (ReplayFast.packedGroup 6 0x21349bd802d011608221d0c0291ed10e560dd8394816f00a405b80e51ed10e4e2c89398871f3a247af96fb1ec90d7e252963a839b15e44d440b7816e5e04333802933a6164c7448f5f28ca3d9401496fb091225944ac963b094a3d740ee84e708b102de27b88a905061c74bc087e3318a144c01483a10b6e02dc0e68263054e00940de835f1b923dac4f698b110f2190c7af818f0c3a47b4ae0435f89ee00a47b5800b0c861e7c02f97a51ebd02de1d0875b05065e04c6284f711520d7c3e2871d13621f8c2e88029016620ac1c5886f067e06a41c983df1b923dac43c838f16864b0405b8b6c871f21e46168b430f1a0e3a05bc129016d0e86bc098c5050613dc454835f073f00a47b1438b90560e5c437435f8fc61c743ad84f70ba200a405985172e860b7420685a70c960b34b00886f0806597cb15947307aa533c1af86d51f6e24d47bc435f9032163c96e863886b31c5422a433da5ea61420b1c44129ea058a190c8cb0ed90c3e33598d485ff0cf4a3b875685c3152c01342978ce24f420e4c4e7090e11620a0c0d302e255dc212413d828204f415393ee82c709dcc5140c9890a16a42ea8964817b00a405e406b89324fa2014c02901925d9c03540298052032403580b3093e24ac22f8920818f12c4b224029819200a449540a3859a3992014c0c900d600a405980a3018e3c5484a8e731cea014c8ca8b8b07e246a48d9816309a620820d0c1d71cb9031e064806b059a032405180b3005201ac06381a10192028c49b41a1892e3b62063c2d3182a20847148ed920ca0b34269816321f22e2c88240a3818e0724170871503420a5c277851301920274059800b1daa16e422082571276120c4dc80a32c763b74771866b2b910a5e06482cd00d5068617f81a1039203240148ebb1dba014c14b8ed483430bfc064806b0c96145c2e4930905a607243ad8c15061e12642bd93e9034258ec4ee430f8192310217fc0c9323201aa170c0c91dbd072607281c882c712c432585170af60bfc2378162840f075c73341638af6522c0b141c9819228720b1d8b3025261ca06ac35904a90326b8c80e500520354064968920d9032606a80e5005241b406a80c901ca026489280d502c60324942823f09664b3c033812f31d2035417080e5016638f407585e732fd035601480d503924194b449104839303540648469061e0354064802920ca026488940d585c21bbc064802901aa12cc83390fb013259ac96796892236432c02c89ab220d035606499d301ca00a406a82070132236cbae906f20c2416c09587a3127a417c14c906a81ab13bc06499d3005203540e4832106be418c83097552ee6110483587090a390d7e01480c933a60c8425982d30dd659ac967968900ce43dc8638e231a961e8c49e90e92636442a190d10f2d1241ba0e4c02920d25a2488440d58192674c25980290166072489390fd20d238c406a812f259e4a14a8c98e900ce08fc2f391228393017c06480290392674c83791032cd626ac86941c98642072423480c9096600a4059906112623264cbf41c988d2674c25980e5250a09440e4432190f21e3435284690192674c25980e5005259dc190966b2f3622146c84321a0c212146a842e18192674c25980e500520124029954f059a2dd446f967705c241bc833906320d207260e485348607535c05240c981920c82170c02920d90326064835e848f539c2fc967910021504ce591d081930b84ba184b3025e0c0c1238451003a02cc06490c1250a5c64c74946521ba436c41a893e86bf5a24181824708a20074064971921b62314871430386060c8219bc047041206dc3f68835226d0c0e02382e1048e114400e80b3025e12cc18142e181922f1c19b8321048e0d7c46082e12d1243621afc35f323243721afc32106be52c448f435f848e0cdcb8c9465095a24f48724355822e438a19bc24708a2007450d4321819200a482e42478052091a182c7711369091e064824686074984104874107cd091e82e805321ad04062c38100841349840db80f1022700ac10482d080d7031c03540a58b6e5d4a035c06b1dbe02941218ed680d73b6c0358113014a091c178d6471dad091e39480b31256095c76c84832a3258ec77140a5814a044e12380531241029603582f10166044c14b892b014a0352178c1131dbd0a5e05982e132fe24b213dd46521c9073e76c8ee309a23b4a089c1cf1daa3b6c27581cf00d60324089824700be3b4413d8edd2eea12144b289590ad2153a13dc0c91da236a427b84430a2600a404e84b124e258ec29a98c709b63b8c32086512f0621e476c8ecf0b6e1e8c7698299098e1564a2e856d0c32267459f867304a9091e0148eba839f00a403ac0531d7501ae063805581ca3b8201cc4f5326100a607280290a2a00e44a980390052015406480c721c6081c770405580d609ec01c80550052031c12381cf00ea65ea0e7c27b0072091ca3280c7019201ac2898029093202cc51289291da2073c8724075a8ca01d476d8ed91daa3b8c0518600848f031c0148bc71dbe081ecbd8075ae561634a75406bac8e00a202ac0290c9665ea01cc27b005200e489291231182015487e806b2236539c6a6406b805201acb23911280d702cc06a802909325464b1d912680ab00e401481b51a9900e603a80390d8a00a428a80b3093201ac0648c15018e) (ReplayFast.packedGroup 6 0x476c06b90ff2206418487b84ed32f2187c4c7800b0c9a55d4873421f8412000c10f99d50ba220f4422910321ea55d44ba421f800600949ee91028413000c9ee90fe804b144c27698d9137225dc4bc80248367432c88e912120ce1c5441e8789115a4f7487d419580061744089c4b12cb2136c27c828f0226482c3aa80af0d9611220c8d3d11d75046e88193d120dd044e1f28683051e13e438e8755241651941c5826281ef3b7c4d08ed281cf580486e40c9800613e425880692c02032c76d40a5a64a000a00ac06901ca000c770801521a2594c510401581ca01a477080c901d600d4220805b1c7638dc00184f9013a029487199d5050202bc83681590a9603dc8948297116e19c44ae896121e623ecaba800b0b724ffc17280cf032a0644336993b002a039c4a181b3063503debb397810e3a447c33387550b6e20dc30340c981ca000c02780a5241e438a052c0e501ee01a607280032ce2029410480a5000658c410f910b00be01a4064811309ce448c176941f023607f2034c003264a029410f80032ce201a414090e080d3029410f90cf00a641acaa78003334a44742db93af02b258c4b3880e50ba20b4c120912328ca5ac489586430466002c03490f128ee21c4b04831d1a090906867906b22161b14352878f2cee4ccc8789477063a343a10fd44900050826147912883fb4384cea906a8237000c03c88cd264a433a089c0c909ce000c05293af02b26694b3880e511ae519499999f50006044c14790e08227000c147911d22561e4443c864326321f2c45d40c9814a000cb38828f21fd029625980032c62029433391db0192035e220844321ed032600184b3014a199c8ed99a501ca0274064851301ae43ec33893252195035e259866723b66694b1d967104ce1c5427694bd137261444c785b7275e056427c91030cd619c489390d311ae0a7487289a10835032600184b3014a199c8ed80e501d619c499290d0814b000c25999a52c620394b1d8003275e0564b388267019202942219107221e1e2459740c9a75e0564b388267223e44b45148b2f224a1e5c46b90e2814b13b4001967104ce02742898715014a03242db94bd32d626e4ae490e511ae449a064c7150a2613b400193af02b259c413384f9013a446c89088d7107a572486e952d137e16e44a4800b00d253b4876906726420ef41c484072195029638a84ed000659c4133809d2df226e44bc94bd220e1db4154967b21b9000e01480e5014a000c08d84ed0192044c0de84410cd6674c7b48f5f1ed6539c28e8f62819300a406b8f5d035e143408d8003013a032206bc0e500523da401482cd1ec6000c352811b0f0e1c5405284210a92553c333805300be143422184ed0ba202742db970f055a540c4dc898f12ca271c153873f08e61dac133860f0bca05641068241180d000e06b80a5000603940148f671b8e3da46e48f5d1eca13cc024954f084219e4333854928ca3dacae489bf244a17144f18f6281af00a40fe80d732323d8a0fec5b70a22139c22080a500060394014809d1ece3da47b28715128225c44dc89c703fa3d6415483432ebe0d647ab86a31ed608f410f41fdb3a613247b58667305d029607280291ed2046c0c480a501ae044c0de922f12ae258c276802903a220f40fe838e83a30c3c922922e837b00a47ae40a5823613b40898029013a12c4c8c81af0a261c54b1d8f631eba3dac2db84410f1221e44b8899d138e1dbc05241af81ca0e82039c34b06ae01cc374406381ca00a474e8e931d1a3a6474880630a261c5446582a92e7506260148e88823700a40018f66822700a40018f6701ca00a47b482cd0e2a144c25284f300520e7c2db81130a2a02d47b5878910f2190c05b897712f259bc30c4113873e1c5427684a509e600a404e8f5f2e1e02dcb1d8f6a816f263c4dc95c91632171205ac4f333ad009605280b506b1000e0728003073e02dc01495f90966175c744400380060e8405b85d1005202cc6e38dc91eb20aa401283170016003c0898f6a801f13dc0074025816e00a47ac80030742046c7b586570b265194012411b80523d6c7ac82a90b6e182c28985d1111e1e4443c8423087622ec5068a0b132225dc4bc80cb014a186439993bb1d12063c19f856d097e12ccb9593191ebe0564603846b27ae50dc69541138f3e016c02f8e8908fe3d7a012c0290552035c0128f5e81af00a47b240258f1e1a9449c4003874202dc01480b30c8637247ac8f6b0b263d7c02f80f11eae000ca328f65019624bc744954f1eb9000e01484f70c863dac0078593074202dc7ac82a9000651947af8f652cee1dda007c71d051a5af2001c667005202cc05b8dc90c863dac0788f570b263d7c1d08f590552182c2e88f5b04d200940d4833f00164e140c495c113d22cb447a800f00061d341298911168207445984025805202cc05b8dc90c863dac0788f571eb23d6c13485930c821c7430583a10ba20094cf1825302260b4406b834901a610d4bce818d0755044e207841d11a5035e168835b069206bc21a815711a61734446402580523d646e48dc70e3a182c05988590e9a50e401281130036650c168835b069206bc21a87db11aa1e3c4088f64804b182c012811b01ae650c0d78c0c8227044c13189ff037a22f41684113873a096408940f18e3a13dc930965705121e0c078822f10be))))) (q (q (q (ReplayFast.packedGroup 6 0x591c0148f5f005a5c64072801d005204f474c8e9713060a0c20887c52f163a7a09ec0291eca00a47ae953d0f1a10447b54081805a591cb8c8651003a00a40409389035e04f40f881891ebe3d747b28f6b0f1a54f209ec01d005a5c64b239767037e1944014808105a6102c9c481832e46141c26d81af2bce06447cf8e931e9a3e247c781ef032e16ec01984410279064601481931d1e3a1c7428e97007a06420c9c029032a064c7a98f4b2a7a1e342088f54832700a40c98f871f1a54f43c6841121e906567c98faf2a7a10443c68fb0832700cc01481911e763d04a9e84110f1a3d120c8c19708860274067815d295a242446c81b1124504f6067815d050604f20c1d7cd09560ffa040c6510c06014c252855d2a8602049df83ff0305062e17f8c30805b06bc00180291ec23d6432884611eba00b43c793891ec900b600180291ec2194400e93892c8e3d947af848510ad0076016801c82ff12c40db949709b65932093c1b7022a07b44828b4904ba61dc9bd41158f6e1c94bd340f787c202f628a8499171100b6992802c811705f4472402d80523d9c0168077800600a47b0402d805a039405980f6805b01dc27b802901665c64b238d9d005901de0728029011607840728029011602cc27b80791bca591c016c2950e3a06dca6088a91362248c429802d00ed022e0458651022a4e2405e41158052022c0c58651052a262a081c4f70e3a0a2492f9657036e5e042ed408b80f20394059808b01ef0a24ac7871d24be595c20a82d106ba19443a08349020651340db84f703f21e0c01c802d07ad022e0728f212cae50dc0db82890e3a1b1427b802901665e0420888a91362090c2cf81f910a600b42df80778cfe0a24ac781b701164ac4b2f802b039a01da064c499085500760148f570192433c00e970301cf000c864401d8006432400e90d12182243c32880792c625d7486390c52182233486640c9a19e000c86494cb0036523414d817703f102de28b89f480d31764012863480b7512499990f0806359b419a8375061100962e3882d0525005602796328007039400184f9004a032405b8515002a013c35340158192016c018801500d2000c27c8115024e3b4476a866b01ce3b54220871509da1ca4289800309f202742db8941048203dc4ab8b7d0321049e08a805b00d2240405b805b002a00c4276800309f2032c0e8883d33ae439208dced121ae60ec86c40b7816e016c034811502363b4424490d88237045403480b72682005415480310f0e0324276851300d2000c27c809d0886122435295032c0216dc76d411580d2016c012894c816f016c0128069129a02cc0018069002a0094018805b016e013c3f984ed09f2027408a8e171da24364c05970b218216dc09380d8822b0aa499193408193016c0188025002a01a424184a5093202de05b90d721ee0aac87e40b7929a144c04e85d512ca16a49a090d880b700540188715004a144c034800333aa594c02d8483094a126449880a507a2002caba869b00be0bb486688b721dd029687b8ed53042431202dc0032ca667540188729004a005403480e509f258ecb0081b300b614543e680a5016e02e602787d2816f1c54276872922061c2421f90fd10f22bc408a40a58006594ccea871509da1ca42208451338e046a02dc0032ca61ca4cea81b30e2a13b402d844108a208cc4a0817f1261016e00184f92ca61ca4cea81b30e2a13b404e805b221243f4893970f016d016e001965300b63b5446490f680b74f740014031804a005400180a50062448c87081fd00b6148c228820880b7000c052803121c2594ccea80252246032400a80e509f2145424c99d72c0206cc89587cd10f24f7487f99b9087e122c6a74031800619640528025002a000c01890d922126754b29943d291a5d9c14d8931218e43dc0ac91070cde16dc30381930c4100c606480a5004a005403480e5000600c486f84890d4a016c92388c480b7437c27c804f094a118c24a96770496430410c8c5e8063009400a80e5000613e42e899d52ca650f4a4697670536532c018893102b2006c02d90c521fa43ecb7d86a512d623dc05c95c1067e55d4873831d13061c74bc0826311525e6ca3b94372542344432b86131a1102e6153861480b7016c289809d09ce0bb4243854b223650fca1285b712ae17ec47989632e1e18443768767017103260528025002a01a400184f91dbe3b4476e99d5287a3aec76a97a510163b5a052c0690006029406592471dbd0296034890f014a01a401282d30496032c2db8015004a01a40018edf1dba1e3c10a828f187609a47699701001e5fdc75d8ee3001617841cd40a5804a0054034800309f2032c76d8edd2c021e3c1698483094a126448088571dad009605280250191039eb008eda814b009410f84b1000613e40734025843e0294258801500d2000c2db80250cce476c0ca8241218219c486b42418a2602744708343121d065610f819500d2288a012c21f032a01a45118015043e01a4a32827f107a009210fc195014a12c400a8069000613e4cea890328ca580429a86410366087c220845109ce090438a8233023725044dc89572b92046a120c00333aa0b4c76f81fd221644ac3ac8487001617f4aba829e8467139c22087150ce2250476790c720b6255c213421f8b6e000c29a864133aa144c04e821f0cce) (q (ReplayFast.packedGroup 6 0x444c190910480ab1c34016c11d01720154a71802d2e063b5408e80b900be5c0c016805518ae05dc27c801d019603dc8aa808522b6602c99f9130810b519406f405f832a00b605c8055023a315c072802d21c6047405c805502ee13e499f801d023a02e402a80df0caa315c0fb802d21aa1c5402f84e910ce20dca7181771dca0744075402d8172047402a80f7005a00fc06f86552a4a15240bb801d010a009c052886d01d713e4a32933f2199029605c80df0caa047402a95250a92007401394e302ee13e4065933f1dcd021606f9465023a02e406f865500aa219c41b95250a9207dc62b94e302ee13e4072808501963c8a042c01d01ca032c3ca80850ff9015602a99d301bd015600580a501d63b44288802d023a02e42dd80eb032e5c0c00e80550e2a3b54120844109d25ab40c48ed280ab0154075c11d01725c0c05280df0196591ca32801d01ca438c08d90de814b02e406f8655023a14d424193a70a2a566cb29802d0a22007407287292e064e24ce9800b01ae1c2405284e9007e11644ab91ef2f7e57f438a815d21e50296052801c81bf02e408e80df18ae047405c80df2b36594c305801d01ca02cc0d4833f01d61c4c38a90d121e644b413b883f24220a042f940eb80160cfc08e80b901be566cb29802d01d600fc00e84e908821444072818912f65efc87990f5218605644dc89570ca21e24338886281bf00b4075803f003a13a422080b9023a14440c887150ca206c48728789027a0cfc005818912f661c486a81591372255cb5680df10c504f60c881b121ca21e405c8651003a1c5401680eb007e114408e84f90c1603940bb94e30b8603dca928ed12b9e436408d8549090e04f486f84b10c0906c600e81910e2a03ac2748441017204742888729013a1e2c15481b12776032c4e389bb12e2531448b85bb0016538c46841b1803a064438a80eb09d2110405c811d005a14440d890f503660cfc0c441b381720474a7189a2836306049d7827e8323064407580b9023a13e4016860b003a039405990e31c7a44b471c90d104da19440d8818116f62e6c99997f70516006c3928ee103520cfca4b8213180506c600e80e521c61e5c13690f30846217418e883f137e02144a48549079a54941d640eb836203ac05c811d2ca65c0c86240eb817219ec07541b1817206c408e40eb837e02e408e801d2e06591cb8c80a5814a03aa0d8c1952e0606c49d788e1023a02e4b8190d68363047405c970302b205dc86b811d005a0aa4480963100165bc487b419581ca440405c97030239039e00e867109d2110404e952f0a921cfc92294f28173039c05c811d0c16007407287290006020486d91190e2a1e2c15488792776032c4e881931db223dc8829671275e5704b58833f02ea21c4875937708463504b668cf081cf065405c811d005a0074001819101ce00f404081b10326436c88282a910da1db487c89c731c624440f241b18006259a0c9d6311db102e608e84f9003a03940019653032602e4ceb963b094a06540d89147228660ec89e41b1803a000c040980b22090656a328003222502e60c9811d2ca6182c00e80e50e52000c05c90c90102446488988790f124f7448184b121f2441433884871a92356461788848173594c00190c90102007436296530e52000c38a980b0f0e065424c89cf017243e20cac0032209064e08e967b02250646992811c8313002c1d6897a80bf13a4a9288670a9220dc4e4403180be13a401f8030823b000c014811d1ec100ce38a8032823b047433d802d035e674cb23963b003a00a424184a503123a647498e912d2213a401f866b29f5047607280291ed219449c4971900520474744413d803a13a42208511013a064208ed719023a04f4b23818883235094a6c860d2d6d062600e80291eba3d940c1d83b1ebd04f6328860b003a03943948029275615742528a2d27260afc00b998b1eca50d41d985391ebd04760148f6a80671a94465876a80635dd4335848529f500b60148f35005a00cc016813d01ca00c483890812e06064483b4031805a04f400e803109d204740c986512c8e4e2483197bb20d100c6b818189030500b609e802d0061064e072906c8323194400e84e92c8e41e402f941f271241fa0c4c651003a039484893892c8e4234844980b2cf63b020c1d70320e504f60019064823b416c019d65320b900c6992905a805b039483680cb1d7600b4b818511003a0274a719061001616ec1a1402d80523cd200ec031006600b427c801d037e5c0c3289389103a0a3c38e920b015e1854131817713c2506a018c033005a5124018811380063b62018c0310103000c0729116806300cc016801d0006032c38e828f0eb613e40df90db33aa50f4a46978124225d9c089906511525e94bcd859f0c2a098c8889113220a50e41ef954d0d4a43ac01892a1063a195c6848c1d0c263442019c003222a591c01990e10102442c0729129005a0aa476f93af334a538c9208159223a002cb78906a8103032c870803380064454bb484b31dbe00b4b8196472ed2120c88586512712566c07284f9003a06fc01991290e1243fc89185a92a7a25943c68959050214cc895845b2efa136c2a48177023a649a016c02d00523d9a016c07701ca00a47b48651271219442ce80810b86194401682d309ee00a4205813d0a2e103423c83ec827b) (ReplayFast.packedGroup 6 0xeb60018dfc8757000c6fb43a1800637ca1cfc0031e550e76001903c8737000c819438f8006409a1c5c00320210de60018ff086e7000c7544367800637c21aec0031be90d6e0018fd286af000c7e7434380063f2a1a0c0031f7d0cfe0018fc2866b000c7e2432f800637aa190c0031d450c7e0018fda8637000c7eb431780063f7a187c0031fb90c2e001900e8613000c80c42ff80063f22178c0031d5d0ba6001902c857f000c7fb42ab80063aaa154c0031ff50a7e0018ff8853b000c753429180063f02140c0031d4909fe0018ff484bb000c7f1425980063f9a120c003207508ce0018fc6843f000c7e6421580063f42104c003208907f6001901283f3000c82741f780063fca0f8c003207d07be001901683db000c80d41e5800640520f0c0031fc90746001902a839b000c81441bd80063ab20d9c003201106c6001902e835f000c80641a780063fb20cbc003208106560018eb28327000c81141918006410a0c4c003208d05f6001900a82c7000c80f415d800640c20adc0031fd104f600190368277000c825411d80063a8208dc0031d69044e00190248217000c7f740f98006401207bc003200503ae0018fe081cf000c80340e580063ff2071c0031ffd037e001904c81b3000c82440cb80064082063c0031b3d03160018dee8173000c6fc40b3800637fa054c0031bd9029601d84eb022e029a04ec7c5195d022e3f38184810b1e14c8289870189020600f801701f101de59388911649017eb8c80298052017c86d4063896659ac8fc8235008e0a54010829106f251c202fced90006565c7f540558a8a0362014c0291db100b6038991124e6511c904871d051e0cbc90582c30616013c13180af028e0dcc1ed94350c5e0c7a014c02909ee00c428d944e8053445400180291fd612d402a878b0e2a1ca49949881005a0a9c5038f611c4a38a487c90c931260b6c338906513724724a32897902b64464adc835922210156021803100ca146c1748e29262500a601496712c62099c018802d222643e400091048063000c7f5402980063fac014802d9c525f42014c0292226441487c848505ad00a62609329054e1ca424e967924661a8c0238a0721f21e2c38a982d0e7e26e44bc975f29ce444200ec00320723e94009c51b2701000e02a800300be004c014801d096200b4b4d8f10803b00c4065806300060394009805f00523c5c789801d03263c2a00ec03105520074242932280c7017c009802d0006015478082cd1e21017e0148013005a000ccd29110805301dc009d647010200a4009805f00620b4c00e872901965914258806281036674014c05f0149004e02f8031005a00a427d849f0025017e02a808100be5c0ccd28ed4810300c406580810062007402f80e5334a4c740598da51d76069c01f8ed710da031c76e40818062032c072805f334a3b8202fc02d01ca447c02a8503006200b400e85130e2a1e2cb81865100be43b40c096ad275e3ba4781826d01cd017eb81802d21f600c400e827100aa00b476d94e30016017c88d84e908820aa438a85130e5202749209647220e419ca3283ad2242245c990883f137254b4479813b2b81017e00e802d0002591c8834055819600c6045801d017202a4016805f00aa0204b81915909d2110432885030e2a144c04e916f0f0e00c483e817d010a547a018c0b9005a02a48b7805f00aa0204b819159003a037c77a96310062459206fc0b9005a02a450b40b98116015402f850329be017c02a97032c8e02a4040802d003a3b6c87d911b3076441a054c0550c8e4eb402f406980d20a4a02fc05f014b00b41cf408b8cf6015202fc05509ea020400e80e50052160441080c92bce017c0528f65090a022a052c055093e06f2045d38301c6259202fc029003a039402a84f50192127c20586510b7a145c98480811d263e847c784e903a220dcc47855500bd02060d780e521c60154b2380550cf60154016801d01ca02048d591bf2e06566cb2999d5233a43b48a49099090a0d04b3d8f1c8103015432393ac80bf157c1b3405580ee00b400199a3222100b602a80cb005a017c040802900a63d72040c05f01ca00a47b4801d09d2110402f8055000600a438a808130e2255c9178f610cf63d92040c05f000600a47b0802d0072002a02fc02d248200b4cea800321b5015602f802d2482017c01699d500a613e402580550c1600740728003016645b48ab8ef323d25a24054992b0e2a13a41339163216a4354c418001137245a4c5d827a80bf01540168511003a0394001802900a6017c7bf8fab1d2a3e4404c99d31f4e3eb4b44878710f200cc7ce405f805a014c288801d01ca00a404e80390ca25c647488e9d1d0e110427487150b7625c44b296471d2616a49c48e9880ab00b4029802d0a2200740728029013a015403b803900be3a4474e8e87088213a438a82a9032e16ec4b888f52b820bc202fd71900ed01560168511003a000c04e805500be022c27480a502264ebc0bd94b128ca020400590eb21921c542dd937702c5022e02f802d0116000c87c405f8006017c87c80a5a48200b202fc05f0102015402f801d005a0cfc059860b035213e416980e50e5205f49d78f230cd64cfc085843f0496301202fc01d09d2110427c802d0a22027438a878b00be05f4a8f8651010b1584133952e80bf0aa400e80030326))) (q (ReplayFast.packedGroup 6 0x173c05f86252759031e00590d72f9e417204ec0e3013a031c0f0409d813a12948fa40c7813a1c5c28280e90576146414985cb0b9a2854ae880c7034e00c4054825903ce139c07583bb04ba17dc4fa827e81c7038c04e82a3135e219450185190a0a1c5c14995d1057663bcbd5865d1469038ecd19247013a0a8c4d7885514061c5c1e585190a0a0a4c51a853f01c61bd450840e3813a0a8c50197a9009e58cc51b40c7818e069c35b809d813a07da063c341018e032e0298258818f031c1a092410061031e04e80cb042a5c0406340cb86821744228860b13ae038c32080cb091d038e30584510ba2275c071815b0e2e141428c829304fa27d42c440e393ae11dc14080352e02078426b87170b6e1414243828f168d031e2e880c6819712c413e40c7813a141438e828f2416482413180af009608540c385190a85027604e99d50682027428288a9291a532c00d829b0e3a098c12f82b31096103406580c7034d032e04e943d04b1031e04e97810cce14144548837291a532c00d829b0e3a098c1ef825f0566212c415954d0fea05646248030813b03a4bfb89d70e3a636c06580c704ba0a3c27c81e1018a0d0404e822f0d0619dc1b7947713da038c075815b04260c74243818b0e06325a04ec0c501d25fdc065825d051e59c43ad810b0f1e086c04e80f101c6201a04ec25d0e3a13e4074840d034e5fdc0f0828f0eb610ec13f842310f2027492880e281d303a40878031051e1c7427c87550e3a13e44299926821f207401840e98e3a031c14784f90ba247a4057920b00965c1c1319943030e0e241cc83db0cce0d04172800a81c7078413480ea81970a3cb388280818f563412c40ad8e3a5a0c4fd847c802b00840749368800f013427c805f0eb6001c00a804f050202a406380eb2ca61a34c91825d02160784c9489b912c65bec0ad9633015a12440ec853d0d2a1a0446740c7800e00541f58015018e4f7412e40c7802a013c0f0805f0502013427c8213325226f447c8913089e01ae0298340802b001c026805f0502096400a834133aa09743c5806b01d6031c01382130ce207842a4936b0a0101ae00a8341000e05bc9f0401584b2017c1408007009a13e43ad854b002a03acb29992304ba07840b58363136e121c2da85b702b6069c28a864b0af627d4034401584b201342a58007004e22dc12e957503c1001e00a804d000e002c2dc84ed0e2a097412c99d52ca611041a080eb02be152c14b866d12ae20f4c38827f3362069a00ac04d000e174412e99d512e9001e00580070f160134276805f0e2a027c2dc80cb0502042c10d970b02b6005412c848b14020f44351850f00d6069a00ac007019601342dc815f021613b404f805f05025c2c0ad801503c214542e884f90e521d6c0279633015a12440ec85630af614f407186a10d3214fc9ab40e3818a02a41b5401580be0a040268403136e09642a480148197001c1a0805f0502042c0298259123660f40f040078f16013499280070196038c13681e1108a002c2dc816504b2129c61940e386360aa414f81650b72129c10b40cba64a12c4220878b009a13b427c871501d60b6c4dc800b30e258040d34007a64a1e2c02684f900be032c1408259015203ac062800b009e5c3433c826d0426027c2dc866713c6001ccb5850f034d032e99280c78f16013438a80eb04da19c4c1e93e3068101360f6804d264a038a026c0cb04ba0134087818102ee07b4065875b03de110427481e101d6002c138809f018e069c28785bb32d2199c143817f25ed031e258969a809b5c0c12c80cb03da5c0c063810f02ee060408d80eb00be0134111878b0e2a1ca43ad81152765046e02f87150e521d6c0d9830b057e1e1c9d9804d022b099c093410f89f24cfc0f680ea818f07b427c805f053a4cfc02f9703037a13e40f6829d01960dcc920811d007e5ab4155827109d2110438a875b02ee0c84063811b276248b4000848313720bc4c38842b0329031e065865100be07b414e96ad248205dc087804d018e1d6c2588287036e04540bf92f703d21a2c461833903860d241a382d130ed043e02f804d050e043a0f6c1ed0f0e032c38a80312e0609dc12c93b304da097213bc05f050107b60f6803103df5c0c12c41ed89d2114422081bf019613e402f87150eb600c432881ed02360c2c3c5802708360b6c2a48483090e26e4a92815d062e10acc38819683db194427c84b10a5e017c14085150a2e194412e84e908821c543c58027306a0b6c2a48487137254940d89871063d032e065959b0061032e02f833d019607b413b81ef0052591c33d82f10002046a0f7c33d03da032c01882772b9619ec08541ed867a017c1ea83092c8e19ec0f7980b03d90cf69ee965300be0a7415480e32c8e19ecc2680e481974f7402f81bd0196591c33d81633016044a02fd9d300be66949d781592ce2099c1ff833d04fd109699283c880bf01e402f441b822660d486644118f7a58da207c6672a55101e3c7953c81fb05c407e44038cd648bc3ca884e87ff069c2cd827e87db0fb42a5834087db09741a084a104fd0f9e40a989e87c713542678e4887c3120cbe443d78a4e0ad41da93c71396080c061802108e90e0e2769978821f06dc0878c77026a0e0c99b4003800617fa1eac00308c90f4e0018b788453000c11443cd800614ea1e4c0031975) (q (ReplayFast.packedGroup 6 0x3a605c81d2815f09cc47489bb2d7255c40ac951a81574d9ca67863a80c30694beb4001800213dc140851b0a66018400084f701563b6c0748ee10502146cbd2865709623b5c77187cd1dba5e2c360987d26fd0186140800109ee485a000cedf01d23b846d18da70002120c252849909623b5476b8edd05ae3b44030894f1d9e594c744400181d23b8414097451db20004bfd8e88815703a477080af1d1202acb9c8ed8815f13e40748ee10502146cacc932505ba3b4476781110a9a64acc7180af1db23aec76a82e11dbd044614095991da213e428d82dd02fe002c04f80e91dc23b4c35c8edf2e723b642dc992909da26e4cbc811082ff13e428d819f26ce103409fc25b01850446cbb8ed681d31c8c14082cb01d23b6c4f88ee305be3b6428d935d0186005c010818f033e09949bc800b07820f5c1c482671dbe3b440888e8909f207ea088c4ed0b720a040d18da91b4a044409f890d121627044a588ed280209bc40d86671da60c9476740e985020b2c391851b0c165fc49ae80c301723b5c010806d2bc665d418682f704ca4de40d58ed51dbe13e427a839704ce3a2476c8ed3007656740b6891d1dc623aca32895b2f1a3b7205cc2cb26ba030c010806d2bc656ac0d540b3859e21fc0949397273902aebb380019dbe0004771819501663b4405580b880eb221c0d280e880030a040008edb00ea05fc3208ed103421e8476a41a1822e026c27484411db6143c38a80750b6e03eca9688f10bbe029203ac1951dc63b6c0bf8ed1022e16dc28784f1013601d476a844132d219aca328edc80eb3b6c0d0884310760654771817f1da2045c278809b037a612c47393d500e906f62288da31b4e110c22384451dae2714248896d091a195c55d41a182fe3b4408b85b70a1e13c404d95712a5a0bac4df844108863aec9128ed51dae1c3c2f141959db605fc768878b022e16dc28784f10e2a026c41e83712a5a3aec22080531da905fe2db85d109e21c5404d82810a3605fc771878910f2190c4cf802100e23b5cb87898f0b36073cc44825482ff0a040bf818b89e6060632b8c4682ff657476a40018502193c0008ed1188e02ae27980ab00223b52000c1170c9e0a04cbb87a128ca3b5c76a80011db904460ac8255261e19f205cc0ab050202cc7688011242e129476a40b38f1213c438a8281022e0dc475d80b3261e5e7cb32815907124c8476940b3822e1c549f589c311e226fc912883d0502095400580a52fba3b5432087a081570a0428d84830a6213cc14099771daa3b5c24299191db9028e28d99828067008c28b864b0a66305427c817f03be0d441a2818102fe0b4c12780a301661eb427b87bf00460b3434b84f509f2134c3258517069e0d4ccbb86bf076e1a243ca91d501de163c241940d0c6a21dc01980ab057100ce6f18dcd1ba2142c01940ab84e6095405540a389ee13e40bf8023014637845c88dba81671eb427b87bf00460b340c0869702fe0d441a283a7182a0b4c059824f075a044473d40b38f5a13d427b87bb10d61efc01182cd03021a5c27c817f0c96145c1a8834505a6093c05980b905723752059c181074e1eb427b87bf00460b3434b835101663a04088d977085102e61a8834505a6093c1d383110f2e20f46458d711a2636146c98111038e22d437190bf294a34e405c83a330aa03020c0d919004505fe3778022815703344118dac8047008c18a831328ce02a2011c02302fe1aa410381d70dd60d7472f8dad0a36004ccf5840b2d6a4e240cd95c31cca026c72c8e61015606820bfc0232712008c054934d002605fc6de80cd1bc505fe1a8834505a6008c054934d049e1f041a993070562160c009851b069e1eec44683130302062c0ca88830222595c0f58267037a05fc10d8483094a366c6d6838d1b7506f61a8834f068a0d4c1db419586a20d3c1a283530f1e0eda0c5c34f05a60d441a28023269a093c98387bb111a0c4c0ca818b0f161e3c08896571cf5065698380231ada0c4468583131a2e0d3c3dd888d031602a428d87bf0f5a0444b2b81eb0f42066caf982851ad221cc3668d710762395a0c5cc7118de1d8463a418185b237620bfc7bf0f5a14b4aa180ef09e61a5a011c0a90c7a0d3c3dd888d1c56008c32b8e3e8047194432b87bb0f5a0d441a7834506a630547128e391c3a21e43c880231a76108c70c990110d64c0c41e8d9682ef07cc1e1416b81365c2a0b2c483094a0f4a08ec51b0a2e069c28a85190a3604740fb815b04fe05940b5816f33a60a020b7c25d013a03341cf416b813a0e7cce9828100ba00bcbc0866706be09643bc85650391059628a851b02b6047413f851903ee16dc320837909da001c1cf809b33a60a04b8593890215049e24993b90729047628b86430a36069a08dc4e909e23df2020d17122b245cc0209134821f56340874115883a05ca087c09d0a0a043c38d81150a360a4c2e6844b021e027428d92472e4a5e6a08ac71b0f761ee43d78505054621543ab9247098e5e6a087c0af013a2074b8d86b881e354e444680e9883a030a071d0fd220643dcbc5910080ef038c03d80771651038e6468c891122322a057c71d01c61eac3de80af013a0a8c923851b0a0a14c43a984b10d39038e282809d0a360a4c07180af8a0a027428d8293051e482c13186b9029202ba071c09d0a365954b9e8175002e) (ReplayFast.packedGroup 6 0x334436800102b619440ca40a989d611040d381f70e2a0efc00586510b8607dc0d380a9018a00ec27a80af138e519413f82e706b20784153817917361c9409241d983960b2410341cb82de0e7c1bc8007068207dc2a681cb01d6146427a828709c617d20e5c54d03c2001c0fb84e90a3213d4328991502164d641d741a984ba06a41cf8379012a09b40f096ad01d506a608b825c82df06a40b741b3813a0e7ccd080ac82df05bc00041a9abde06a4b23815a835302741cf84eb08d21acc259833702c905f62c0800080ab667431b805482cb056c085825d01d6096410281f6827b05cc2164127805207c2081c09d073e0326b8c80ac816f0e7c03c80ad815a090c00780310ca21674056865127120004066805503ee02dc0b2853501925e040c9816309ee23fc1418849108e5e2c0e840c9815a00040fb80cd0ca24e2405b97230a6a120c0b2802f019225940e540c989d623a44ac854f2ca2199c2a494332a6e4efa05bc30b02fa06ccb7d848909d627bc4b282bf12b2153c3338102815b02dc3289389001e02b400080cd00aa07dc0648127027a05960ae8779022504f6000813787e20962093c30b071605f4c1d81b281931294b1d827f034e0de40ad83b3021502de0078b36815b591c0184055801e07dc00080550a2e02b41cf8b37019a192412e972307e2127c12c40ad813a01ae026837880ab0b34007805500d6003c0568001016b088c18540ad8c96145c169806b01b20274aa18165073d01ae28b9743098a0e7202ac64b001e07dc0008729000e0e7c02a93890482044c27a8b8b0192057202ac1f7000e0e7c02a84b10ca501560fb8007073e003cb228b36801f02b4035800104be0e7c007826f016a07dc0178803182a078402a8258816b677c12e406b80d6069cc8c810a815b01ac0fb800f0e2a000412f839f005e09e4056883d0f120dc4af891eb03c2069c12a92c9068102b612f839f001e09e403581f70e2a000405687872766069c13f80b704b102b6137825f001e01ac056839f04ba004405a9776815b01ac05640b58c96195c0c440ad834e09fc085855b04b101ae12f839f0002033400081f704be0e7c00780ad016a305412c806b27aa09e419180e783c2015607580c500a902d61cf80ad04b2014c1a0839f013613bc47388ed244a16dccbc839f02d2182c0ad80b507fd02b612e809b09de1104c258957245e0044a8c810b00d3519413f400f801e04dc00081f704be0e7c1bc81d901ce02b408580690ee203340be81b3045e0cfa056c10b09de01a406682bf02fa27bc0d94069851a1454056400f826e00040fb825f073e0de403481d901ce042c01984a5092a014c125800f0a2a2e24093400f8c16003c14687c50afe21e406682bf02fa08642448c64826f04dc241800103ee097c1cf837900d2076407384a509320a6408584f70b6e182c277802f01361c7400789832f0222a43e283cf0fc609540d4947307be09d409e88bf02c509d628785b708865bec352896517ea2cec3098b3e826f0de407381f700d2076408584f7001e260cbc088a90fc61d8c13f40ad89321d2c05640e783b2042c0f0825f01ce09d41cf84ef00020a04475895b026e50841dc427584be07dc0739715073e0004140827511cd0a062f680ea81cf039c1bc84f703b201a42db800104be0e7c01785d103ee1c7414082892b1e0a141d081e533de122c1e6811d168d0a1627b82890e3a1d4c33f958f0f06216441b844d0b6e13bc0b680c533de27b408e85e9131e09d64b181cbadf6056a073c37904be0e7c2e881f700020a1487a81cb01ce1f1c2bf41cb89de08642f6827511de239c475891512c623e44ad96fb284204f40e8849100a6072c1ad4285850a000412f839f00d207843d18136850b01a41bc825f073e000424a802f0ba21c7414481b70f8e525c06681b3091613bc0d990d50c02134419f8993103e1a3a140c81308d907661bc84f7096214c412f837900d216dc0ec86c5073e000428a828107721de40ad42818002097c13ec39f04ef033412e420f89de17441338299079a56ba0ecc4b103ae0e7c00094a90d0a5c943939433106e099c175820e83af190408e954280d3069c1bc81d700d2097c1cf80010a2e1b140ec80cd0ef209720ecc86104b1075e034977102b501a603481d903ae069a034c1a70002097c1cf81f72bf201a4322816480d3129402e84ef005e5bec4b28959018a05bc12c942105da4f9c0e480eb00d20d020ecc1d9036109be12f8207073d097e04e81f7000e0de2117c05d05d9085e920839e80d315243338068840f033400041fb85964d7405c80c3004201b4ab697ee83576034165851b26ba030c010806d28ce30ac1cb81aa83e71b04c3e86d081f716dc287871509e2026c220803b01f6612cc7388f112ae029c39c845c83df105c0a681aa827f13d42028517033e04fc9b340b789e602da004c4ef001107b638d81e883d710e421641e98a360a4a068c5a301a1079e27c81df85964d7439181fb29f10766afc849902b501a6c1c864b006613dc28b82950ea2549ca3e833310b20e4c03441d7893257e2004c50b0011074e01a958927cd073e066838a838f1104475895b11ce00bc04d850b31524f9a0e1c09d06f106f62439834834b0b2c391897f2502216a0d0c4f71071017e02f944901bd065628a95868223146c165980d0acd)))) (q (q (ReplayFast.packedGroup 6 0x8c024800504ba00dc1cf80b5019209fa01bc031001e005402999d5000e66949d7967103f207f40e6820902b2099c3cc82c4800b00140e1839e800b00c4024800f09660054097802300a600cc277805f006e13dc002826704ba1bbcb359659012e4b3c02698c700c650ccbbd822d00ce00ec33392b9106e1f8c039869d0f7a586c2d7854910e9001612e84f70062012400784b3002a04bc022802300a600cc377966b2eaa025c9fe92cf009a631c108822d04a2019c039800500c7018c0c94073802a011401885d100660f3412a80c50281001601d84ef002a029c47788eb11da24544ad922500e6152407f831913b2269c0438005090a039201bc01500a60e2cb44803680bf0de401884ef00be0b4c0188049001e174400a8053048e059202fc0b509ee0b4c0188049002a008c13f805f03c2185c0d385170609017e1698771002901260248379016e02b404a839f00be0974064c66b0062005413980cd280200044de895b2d125e340ad40b7812a0e7c02f802318990256056805f00921464011827f06f200540258031107a19ac3c98467000248bc4af89c10e7a099c5b0817b03c2025412e40b5802a014c4a2405f8092017c056c0cb0029017e00a99d5073e0fc400096890151012600a805300be02741cf91f509660122039c4570bca12142db81b080bf5d9c1304023802a014c32b802300e60e3ccd0805e80e7008c32b803100e60364cd0805a80e7195c02f963b3342656c25984f900020e7c1f881ce80bf00c402dc657269a003a011c01500b66754ce9839f0002008ccef810a8047005402d99d5073e014cce9802280b7016c1cf800709f2195ccad81f680b7674c024405584e609e415f404984ee000201bc38f32fe0e6a018c031006e10dc0fb403780621d6c0648217002b0054166801504b200dc08580490c960154000827703660fc202ad3ad073d01263778014806f646400ac01500a9008e1dc8000802b005401b8001096647d41bc805b073e012401184e7034e00dc0008341096658ec1f68169096616dc04d84e70a6a190410e86210f92263c333866b0e5e1324b87815c806f016c1cf8023002a00dc02f82611716056a02fc27d00b7008c0248015006e016c1a181b113f2065c242943f12be270404e81910cd613e427386dd0e22062202dc05b05fe017c2438485000212bc10f405f813a0d5c27c86dd06b620f402f9913043d017e04e83570f2602741ab8989264a0cfc148826d317d016e0ad85b709f2027402d84b3275e12bc0268159084a188202dc03f09f2027400084870dba017a011c015093247d402d849900920054011839f09f258c4cc0800100aa00d42458341034e017e2a5827f145e0de202ac03704b1008e011805b0932012401b83412c76313402f80551771017e07981ae80ab05a42db83790c86128a011c023006e005402d8055000212648fa8015324a0e7c01b813680ab1264c92839f0d8a14645c480552eaa5cacbb991f30afa10fc1e496b5318e1354aaa858b003256f411f927506021b643c0841902ae0614bf38bbb17ce1b9c5f4405b80b6042c24c8015080214645c480230d6201cc318834707c647ca02dc0150932100428c8b89006e008c02d86b127ee01cc20487232c765ad43bd90870b1605dc4448c2f0e0d016e02d8653073d016e00a96310002075405a404980aa00c200ac055002a049c02480b6802b069c01b805b00be005412c4063801e674c0e884b3039a0eac27b975500c6596429a81630552136c3d181e510720a64442812b286617bcbc58112802b003c2db80ad073e005427b8169013600fc2a584b32cb20134283820f0ed10056056839f02d2003c2db82570906674c06d8047046a47e404b811f002a099c3e4864304fd036e0b4854b01d6667c1bc40ad801e16dc04e84f9275e235cb298159079212cc026862080bf016c0d38037004608cc10a805f073e0274003835680bf003cce9835b09660854197805f09ee018cb2c97550522136c29a82ff0f460cd441c8299110a04aca1985ef2f16087a02fc4a906ad016e0d38037015a0d0412c800f096616dc06d839f09f258c49d7804d02b208742fd8621132e252c073800707160e6c242932500b6036407b83bd28ca017a073c13b0ce24c9407c40db8a9605a41bc80fb03ed02b60d38037015a0d02057c483009902b604e839f1772003c259809d073e05a427784f70b6e152c02685e5009f266447880a504b900de0d3802300aa00dc05682e9015e013c02a96f7166d02be1748049036a02ba056c03701b6003c0da815a80d70adcccb936c809f0e7c04e804f0ba613cc92c87d3038a04e201bc0db00d6008c01b404d8c8204742974037806e097c1cf4049813a07c4026839c806f012405681bf0d1a0154018834103ee0de408580371006039a056c09b00aa03ac018834103ee0de42db84ef04f21f62024c4f3094a012423180550d2600c407584ef0d26199c2ab84a50a9203141a0942b2992059c0f081a10375012602480ac80d7108406d84a52c3e02ba02ac055029e015427d9703015d0156035810300a902be056839e80d71acc02ac25900aa13d4035898907b20e7a035c25900aa1744057839f00d607da057d6470ca202a4085815b2eba2e2c00040a9b2fe056a02ac25904ba05bc0d4805509ea072c01d837903b20d040fb80a90216) (q (ReplayFast.packedGroup 6 0x1ce00195970002677c039408580065a2c042406b800601a4019851b0152025401f83b528ca195c05a806b019d02d63d287af316a634c68c40698006146c9ed40138006025403480b528ca58ec32b818b0906004c0298fb2816b000cacc8003278e000c034851b0152025401f80b50c96036c10180ca81b7000c06280330a360ed489184b101ae0d343d287b10fee4d6c4d280d9846e1a7a06bc361239a22e205ac0c500d202549c485351f66120c02940858006146c29984d5271200fc1da82c10f0248c406186bf033e63f2034c0030a3601a404a819b222901ae001851b13960084c4482b50186067c9e38095007e0ed4b888085078a01ac35f934507cd01a600186c50066146c0548095007e0ed42e882b513964f1c0618021033e622403487852e220214035924d0d7e205432b87e080d3000c15a851b1396008420f98890186067c0548095007e03c403486572256000c9e386c50a360ed436095990ba200ccacb8001016a0d8406b837d070203148ea8743087d035e001865710e20ad42168385060d03568e391b113de453a034c003007e025428d80a90ba20ad4061819f13960084c4480d50f42107c07893c70d8a0ed43609599006614cc29a84d509064f14132843f028a01a41b080d706fa0e048ea40d7800643c43629597060e5654cc7838501021b542b98fbb234a130c8a740d58006146c4e58021056a00cc1da8c47019e13543d28d1918120992067c361249a2054a1d40cb8006146c1da968b0582030c39086bf0f6e1c7cba840c98006192c05540c58c7a000a05bc5a1085902d67148e1b1c6a372471884cd1c7902b602a8f688153000c0368199017d0296052878d0f2644a2052d1250f12448a030c0611f25027600184f70b9a07b204cc50f09ce0c0c998406980d2390204ac9e7000501ce07190fa80d308a47168e3d2f1638c2030c0611f35018e25c8fa680c33e3c7cc978b1f2900fe001851b057a0674061402f805e16b201ec675305a5d1c8a24037800600f4acc803700060024166864b007a4e24bb387090a4a01840d19597007e00cc1da8361087e0004cbb860b030a08345ed806316a601fc03d8b0f070e0dfc02486c10722019e0298f6480c7663c1c2837d17262fa45d89623116a054a02fc013000501260318002807b000c00482cd0c9665dc292803d323201241e399a10002033408780599eae3da47b28f5d080e3d7a024d9a30006002416699190e1210fc01e804912aa08343778be704960bcc5a9403d800601244aa800b059a65dc06b80092182417486d90d721b2152c0af85b9007a437cba1946521c217ac872403d8006435c2738955001641740af854b019e00f404f8525090a5114063895d12c2063c47d88f1017e005c02c93350382029c7ac40498006192c01b8013030900de01b8030807f0d3409a856a8013002401f8049000500fe01881848013000c0348001059a65dc4aa93e10016083402f803f00ce0334870905d21b228cc86b811b0a9616e400481d321be20f413d40698006192c019806527924ca42c0804709664c2cad240098006002c325997721c2417486c866b0a9612147ba800902220d52033c003059a192ccbb85252e860f1ccd080011466033482e90d721be436411790e2807f000c02f895527c2083400582cd0c9665dc2928f5d1ebe3cd47b08f590b7200fc7b39743078e66847b28001045e3da201fc0031ec2139c2a5803f1eca5194c408f6b000220f40e9403f800600fc7b0886d0a523da4c06810c80c70b04183405f8006625c59a405ba1fe43e487b90fd0542002202ad101002244a2029c71921f9013e87b8011221501260bf8201030d00eeb2a948d087500de0bf80028063000c9b3980312a9008ebd88002802b44bc0844007886e001a007c00309ea149c0744007a222000c00580051ec2001c86d959713660004c8c84972229001e0019977220a3894714800709ee445400799192225003e0018117090a03344118001255e277a003c0cd02f900160f38003806200dc0018841107a20dc1bc81e109ee0bf40078005006200dc001883d06f25d0c0d3801500a6096402d8007073e026412e80a511ce1104277809b0e261c5ca5e81f6800700540078031000e0e7c2e880490006069cc8c80048007000c003839f015a00ec00a8005001e026401b803109de4cc44cc88f12962029c02a8022800702b400a8005001e0264003839f00b6013c00180052e86016c01884b103ae00dc003839f09de4cc4bee830e800702b4002974300b600c401b8007073e13bc02f8003014a23b4912933101e5000e05680052e8600540078099006e00c4003839f035e4354ace97350005017e056800500b600c425881d709ee001c1cf803b002a003c0978045013213bc0198171300a0cc42a48559097a264c4cc895b11e2117405380a50cce099c1b3947c80b700540078007073e00c42e8804981aa0f32007c007073e000413b8007073e000400a805307720014003839f00021b143bc80050062003c019801503c6056a01bc0690009008ec9b838a800f0014258809d09f2008c01b80df000e47cc0fc403789f2001425880313302016a011c015307a070c00a99d504ba00c441e801533aa223c21d809d0ba221c43cb882703c10016085802300620054024800f000a00dc1cf805f2d1202b439480a880bf) (ReplayFast.packedGroup 6 0x496b338002823f0044b58411d8022582208dd30f000504564bf80028227004497340c18182000a088c0111c2d01be037800280db01b4001410b80224382084c01121bd040e00890dc81ff004486b40fd8022436a07dc01120b903e6008908081ef004487140f38586000a05dc0bb000503be165800281db004421d40eb802210f2074c0110549039e163800281cb004486c40e38022092206fc011049d0196032800281b7004412540d980224302061c0c3000502fe05f800281af479400140d3833e000a064c525000502b628d800280e301c400140a5962e01fc5904095843654fcb7d40858c4a051cce5407784ce5e5c00a407383e6000a00ac011002901a61c388dc80b7000c03781ff23c9015600186e1022a030a029c6df00a6229c44d88b51a81014e02988a3115e3662029cd3d112a34fa027c01107f25d841fd40139eb2004606280030022032cacb800100a6004c245848921ed004e0018053012a004c00880cb01920284acb8001009e016c02a99df21f6440c1d983d70159015600180c9009e1b1400895970002447489583d700e60154052871312d1016e00980770169014e04a80c900b60214029405b8022032c02d80852211016e00195970002121c04290fc80270b3400180c92ece192ccbb85350906013c001864b0a4a14cc26a84e500d26464cbb97392ece004c00180c90022565c005805b2201004e00180690192565c00080132252448c4f798f5219d0326001851b09fe03647b380030022032c1eb80c88197000c290808c8193000c06280d92b2e000403580858006146cc8c927100ef1354039c0030a36004415a89cb0186008403697f504c901ae7b28f6903063d72034c00300220f5a033c0030b46225a031c34b295d01269398002807f000c2ca8584807b4d9c001401fa88e000a00ec775003a357c44c8d5a803b224c4528d5c8027000cacb8633000100460018011323601aa008c0730006036400f80130066146c0548095007e0ed4acb8001007a129425880110c9619442d085a30a56032c43880db02e601a409e836106fa01dc3c987890749004601e84b1094a126424180d9003e004c01f80850192222c001851b076a1b04acb80010336036c00e801100910076031801c8093461c8c991910766465a01ec53500060254ba28871003e00cc28d80a9007e0ed40338069239a00f4b01858d0092023406b4069869a1fdc3fc81eb1ced00f60018067007a00fc28d80a900d202540628033076a0d848e6881701a662943a287e90b5e4f1c2c140d380ce000c01f80330a3602a48e6874280cf000c01e803f0a3602a4009801f01b25d14034809510e2031401983b52b2e000406580db087e222ca1a848100ce037c41f80cf01a661b434b87b106c2089c993859702c201dc3c491b481bf000cacb800122f23e2ccef918280cf000cacb80010b4a38a40948227031a301c63f8ba101bd00f6001803f0a3602a4009801f01b25d14034809510e2031403380cb01b600f444596030b4a10b206fc83f2305019e00180330a360ed42a98e26807b000c00f97452226000c01f80950a3602a40198013003e0364ba28069018a00f406583b501be019c00180ed0d7a31142cb89d92bfd037e0018013003e0364ba2803f0a3601a404a8871018a036c065888b076a037cade858b011a1b0407740df8006565c126838506fa10b206dc0032b2e00048cc91b733be3eb2033ce29044d00f600188712b2e00040c68c07019e018421880db007a19ac033822681b72eec03e8b0e81b35664001401f8006566400f40b58302000a00fc003278e007a044c32701f9007e039801e80c32c3403e807f1611007e00180b500c20dec00f85a50b2e16842e8806b0026025428d9597000210cc43880cf01a6022407f40cf831a301c5e1807d1625022600b89ca80c3000c067851b076a00fc00f85d100d601a406586c1111602d400980a9012a031406c806101b6038c41e80df0112000cacb8001085e0dfc4388b2300f631f206fc0030ba2565c00080df085e0dfc43880770e6a1e248d08fb5237e56748c240e38006565c00091af234618cc7db40df885a21c4b13870881b7000c00985d100d201ac00f80b5019e00fc065888b0a360ed436080c5012a02a406c806106fa449c044c5d100d200fc035801f0196222c04a842d10e201ce3be800280c302248ea879306fa01cc030866b247234d444e8d8681b3000c062834d006610fc1138742819f000c05a834d0066146c054803f076a12c410180d6816b000c019851b0152025401f83b506c21fec3d287b10fee02d459584b126b6036438340b58006174403580950a3602a401f83b512a200cc1b087a510d61fdc3d887fb003e01a400980cb018a1a5c03380890cc61e4c41e852b05c6363c3648d848113000c2769597000244842db808933be3e8cc1d8fbc81133e6c8c7816b234d019e001959700025f547318e6f0c66377a00fc0030ba201ac04293890f42004c04a851b076a14cc29a96b509aa120c00f87a50f621a5c0338e630022377a033c0030fee0d34360959723aa63d4126401f80064e242e8806b010a146c1da96b50d8214d4241853309aa1e8400980330152025401f8361056a272cc1293c50186007c00b80210866019c21f841f0cca0994aa680890262137a044c871180e2fac04486c717e5))) (q (ReplayFast.packedGroup 6 0x11c03c80be80db02740934039818a3d7401c8f6109ce07747ad8415062601c4036806f1ebe0d8409484870652177404085490292115c4af89c101de004c7b481a132523d9a017c013005e03f2024c0470142024c02440bd815a019406040b980ca011405f80c100f301245cf800080af01e402b405380f2037a000c053000101260248000808301040004097812e000205bc12d000102ce11c8000814f091400040a384620002050c23d000102762598000813704bc000409982660002049c4b50001010e0218000808b01140004047808e0002032c0650001000e019800280b301640024091816e058a047c4ed3095009601287cc811b032404d40698fee01a2045c4d9017102262038010810f100c00840858ffe03fa016c02d140101fe3a3819c80cf1a440854061819a0042029c06501210126032809280830194047403f82560002016c21b0021007e0098f6704da3d5a00ec37d01d500460028181000a12640c880050196065400f820b006601c40568141017a02342be836100820e5c00e86af002204a426e808880230014b23802d002203dc07e80050476014c009802f82d203ea00ec005009208ec0088d0302a600b40ca8499011a591c00f95690f521edcb5a886b0b16021c00e40118022099c01680ff08a251940594011800a06540658041072e1264056803f28ca02b400281950932032c0208397007e00bc0084053800a01240c7810302a603fc04c883d021500be0a9802d000a591c11d802f01fe004c0c380fd01b2042c49e8102807f5a0c4f54011800a012411d8d03019602f40ca804100660404016801f041601c40568141011a15f41b084992c8e00bc40b8053007e019c0a9807901fe11440ae8061002232fc65888790a9603e2030c07900fe01f458f8b15163a03d444e8b1a80a75ad40024041805a0014046964700925ad432b858b02a6400443880ed085900b60028195003e02342be84992c8e08ec017804900f202b427b9771034200b4b1580db2d0655a40f78067010a27ac030828d0026055c0b680fc805f001400f8049005e13dcbb881950ee6032ccdd814d2cad00be017800500e202b40a0801f29a603cc0198049093604dcbcc811931ba02f411d964728ca15dc40b81531a0605f4438804101da014a020c0052c8e00bca328033003e01c40798049093604dc08c98dd017a15dc0be8871015a0504bcc8817264a00fc03380410bba032a017c005030200ba043c19f01fd00be002808d02f6001400f80f3032a1af43b984992c8e06dc992807101fe11440ed964b011610446039345005e010403385348083001424c96470b66033c32b817e805f001400f8049017a01e4019811300d20182002c02f09f2021c002992b01ba043c02f86570c96054c0768871014602da012c0250081026e311862d05f2030a002c005005f00bc0094087818e03ea039c65700bd00be06380fb01ba03fc0508079015a1144072815d027e042c27b802f020e05b408d809d02ae5c9403991f533421b742ca80d080e702b4b928109020613dc07b80f100e614ccbc581a2805f13dc088800b005e16d42db8193034a040a017c4f701fe121c01a809b3342069c3208267005e021c41b840e813713dc07f848709d600d405680f70a66026c3208267005e021c05388370cce452c0e3409b8a1613dc07f84eb013602b422085330c822cfc4b281a8822313dc07f848709d600d405685b90222255c4b0896311e2029c13381a701ee06a6b7d97250211069e38b832b3341044608880ff006a02b401981c90cce5c94084866f00a2036209fc0a100f2057407f8487006a04fc0d388eb11da256c912922f021251940a9859b3232040a09fc0ff090e026c056810702da046c0ab81030b6e21f406c922312ae0e0c09f80f6834f044407f84eb013600cc48e80a702ae099c13c810101b2002c0b9960d0b7203dc333838312ae153a08dc1590236041a0cdcd032d9a030a063c0c701fa0376056819a818f03fc063848701c9031e2e880dd006e031c08180ff287e255c4b18035015a16dc072805d0a1211c435181a70c82190c0a9946502120bb407b995b09aa03bc3bf41a781fe152c1d486ab02d2055cbfb8012818f03fca1f895d244a255c4b180dd08a2040c06380e5001614240fa986681ff031407f41a581a6032401e825b0185068e32b8152824b126c09241a189ee1c740c940958f1e02520cfc48b0211044e02d8112816f02b405b8530833b197c2ba40b381fe042c08495cb01ed000e05980028147028c00140f181e2000a05cc0b9000504fe0fd8002815702ac0014075827e000a020c0750005004600880408333000c00881aa832f104c00141958562000a0c9c1e90005031e00880c683235fec001418b9102000a0c4c1a50005061e0088354805b00b4001405180a2000a0c1c32500050606bf8800282ff0044434417d835a000a0bdc521000505e6a33800282ef18a40014173b01a000a0b7d379000502360468002820f0044083416b83be000a0b3c01124010596008854682c7311c00141618aa2000a07ac01101e9057e90b800282bb0044519415b861a000a0abc01121a9054e00890e4829f66540014145b216000a0a0d911000504f617d800282774c7c00141398456000a09bd605000504d69ae80028263261c001412badba000a093d59f0005) (q (ReplayFast.packedGroup 6 0x400c8013003e00d4033401f813a13dc0af4013822e0062000c019018a004c000805109ee00e404e815e8003037400c826700be004c01280130072006404e8001009a13dc00f4001815a019405f818f013a000405e801904ce004c019801f1eae372479a871d04d201e4ac28f5b0036592400540259f5600e4014401981ba006401680ad111e009427b803b0e9201f40b1828b29da192c0dc403b8076223c01284f700bb014c048403b911e009400c8001002200b408f803b0071009600c8001002200b4447802501da0a2c01c40258032000400880250071014e056806a804b037401680ad111e0a2c27c816b10e20094048402f80b2000604e8000803300b401980ad111e0174145801900a6016404e802f010a021c06e888f015a00b402e828b00b202740428053005e019405f80bd003200cc037825300e21fdc43d806907ee01d40c2838502610216007800d06fe025a038c0ad111e0154006842c80ab02b40328141013a223c04b8167085900be14580ad00a9006606e803701ba223c062808509ee041403d84d3015a01c402e802d07de0f741f983e9051600cc02c8065017a027404080bf0282421403c806f003200bc0aa817700c649b408c80970b5e038c37d808b011a2eac5d98b0b171e2ebc5d6846b0e6d023617a88a1178a03fa045cb11177e2e545f38bc917a60da43eb80e108a6048a042c05d005a0a2c03ec15f00b2027202ec0dd005a223c02e887109ee1d340af809d07ca016202ec07d111e02b4029819b2502017203ec88f01da00b4019807d00b20214074808781021fdc2164085911e03b427b809080fb223c07684f90121015602a819b09ee066203dc0dd0f4a1ebc435404180b20102038d6c90d0e030a029c0dd006d00b6056888f010a0164016800f001a0dfc03a402d81ba02b402d80bf111e050401680b10ff2021402c80d70066031404e8081000201e401b801900aa4a040cd96c9111213dc617802f00a606145b295df07f20472029c0dd00f200640008155029e063404c83f506ee025a017c0dd02b20882016c053005a2ddc0428caf01ba016404e800100f600ba016c0dd010a0164016803700db00cc056864b00da027498580b8805b021402c809d005a000604d8045000100b606e888f010a0164056805b017e06340c280a9028e021c01687a50f5e0684435402d810a0164447805300fa335c04e8caf015a016c0a08033005a33b44598ce8805b1694038802d24fd021e0198b7f2f2e1fdc040887a80fb037403e80fd0c86040a042c0dd015a016c05f8053111e13e48f4977d0086012c008803700aa01f4041c0ed02ca05d4504407d995e01ee17a8ce880a70374056805302c2223c076816500b602fc03d983d006e5fb4bbe407b80a602b4447800f06fe003402c8075813a025a02dc01700ca47a402c405380a6016c03a8c3b19520bbc008809c80eb01ec02d889f11421684653405b80a601ec29a85a500e1014e06e807b0fee00cc056805b070a014c03280bf026202740c880b9030a08345b888a116c9014e03d838500ea1c14029407ba9761e7203ac011032200e2038c097002201c403d82ef014901c658a807d186901ae02a80ad004a02340b1405f82de008409a405d826a00840bc405980720042028c0ff010a3e5c135913e807b031402f8f9680730334011403584f20362018c04706c900b605180a706c1008e06280031eb900760308002801f0584075400d82c20072003d7cf015e5612001c007002200347af84870006003c7b3802d00463da47af8011018a02b47b28059012a199c38e82891c020aba016c00f1ece000c7b4800d1ebe01742438dc9000e004401980c51ec2008c7b28059012a0bb433380511e69008e27b8f691ec602b425880b50f9a1ed47b5400f80063da40038f63001a3d7c284805d090e00d42208011018a13a4035878b0e2a60d47ab800f1ec216dc2588abd297a0ab44d088e312ae25947ad94d908b250fcbe096810cce3cd42b786a3065a1c2c68382110242020a007c003018a003433d806a8007001c00780231ece00347af848700223d840018f6b0f2e20f40168f57003e62fa016c003000e0622001c0071ec600347af8f6101de1c8c0118f670a12121c6e48115241a1a8c238896512b2488c917943f1eae3d9479a92ed0272000a011c0070116056a006c00d2ee2003427b80071ec600440568f65091606047b4878f0932164c3e6983f1ed500360088f67001a04947b28795004500367b380071ec611040088f690a1e1e2c38a802d1eca126c0a286a300623d5c10982db044a26e40068979011e1dac7b0887932a63daa018cf69005a3d9424d81450d5e1ad409b8f67000e3d8c0388dc9002200cc0db85770afa05f4b238f5b04e21c543c5850f09d211047b0810d0b6e0b54a9689bf013e4894005836d03b63cd2016cf6700221e2c011c02d0d460652003c0610c16004432580230062668400399191ece3d94043922f1eb6257c0c58173138205447b5403180c208ec7af848732323da411d8f5f1b92004401980c51eca016403580951ece199c79080510011008e325823b00c2372406280ad004600f403a80d30186028405581970062519401c8058814300f405680d30186094c011802102dd01be03780f301ad014e02d8052812702dc0598040810302b403280bd013a) (ReplayFast.packedGroup 5 0xc000809d2c75000600480030002001400a8006800b002c00c40018016006400180470012000c002800d01de004c0158001002a045c01283e100690036001809d0012000c002800b0322005c00680470069002e00480ef001606440188003001e01140088013800600a4016401180060004135802b004200942a59181004e19bc017803f003d003e00480050006005401a400b80060272002c0050025002600180bc800b0194001c00b000a0334007800309f205ac00e8011001e002c0028009003600640de8020803b003c0154011801e002c0029325019a000a007c00b000a01cc01c400b8022033432c80228007000c00740098012002c019801d00c2003a00ec01d0067043c00440078066001a01ac03300f100a606e8028800300040a9403180023daa017c001225500b600080dd237900ae062800122050096000906e80430004896401f8002449a00dc001221d006600090d2802f00047bc401580023902009c0ad017d003e06280011f3500360008de880130184062800101ba003427c816b264a003c00491b9236646548dd91450112675c8d44009801a003c27c801333ae195c01e86f7001e004427c816b001244a2009c0c50002003c27c816b264a46948e284e72f4a0352007c00128ca44aa006c0c5003a3e5a005c4f70169002689180c509f24c94b158709012a442a003c04500ca024c09e400181ba02b400c8267000e47a400b80bf009600dc000888f2efa020c27c805c800f016400f802f01ba006400380150012061401b801904ce02b4005805b017d002e447801904ce017c056819b0002001c031800f07fa21ec216400980de0064133805f0002001c056888f0012005409d8397032e039c0cd804f02e2002c13184e1001a5f6c05f400d8032001c0048015072e099c037813b01ce223c02f80ad032e066c000804f02e2002c01980c50176050c006802b00ae027404b806900a9002e00c8007000202b44478021003602fc006800b001e0dfc020400b80320004003807710f6002a006c0a9001a01dc1bb998f0f4a0cea004c0010032099c27b975a800f00641338007111e06dc00492510066002c3fb80590101002e000842c800f02b44478007001a02b4447801904ce4cdc1ba800e800f001c023400980be014ca67968e800f0064133925100b1000606e8001036e0064133925100660314056888f00b6016405f8049008e00c40158007029601b4004400781ba06dcb2b826310e201ec03f81828003037400c8267018a02b4447800109f247a408780170086012c43880bf00225fdc0c7800b00ce09b486290c9000e416a000c00100c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42318 : (runProg 6 (evenMask 217) (s42318,get4 s42318 0) p42318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3070,Z7091,(R u1 Z3 1)⟩,⟨(R u91 Z970 91),Z3881,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1554 27),Z5192,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2377,(R (R Z6174 u16 16) u80 80),Z2377,Z2377⟩⟩,⟨⟨Z161,Z3245,Z7236,Z161⟩,⟨(R u85 Z1124 85),Z4420,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1817,(R Z5408 u120 120),Z1817,Z1817⟩,⟨Z2577,Z6698,Z2577,Z2577⟩⟩,⟨⟨Z510,Z3434,(R (R Z7451 u16 16) u80 80),Z510⟩,⟨(R Z1249 u120 120),(R Z4720 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z1939 101),(R Z5577 u120 120),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2688,Z6842,Z2688,Z2688⟩⟩,⟨⟨Z717,Z3713,Z7701,Z717⟩,⟨(R u91 Z1427 91),Z5109,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2214,Z5856,Z2214,Z2214⟩,⟨(R Z2856 u120 120),Z6978,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z3112 57),Z7131,(R u65 Z26 65)⟩,⟨Z1013,Z4120,Z1013,Z1013⟩,⟨Z1606,(R Z5273 u120 120),Z1606,Z1606⟩,⟨Z2409,(R (R Z6314 u16 16) u80 80),Z2409,Z2409⟩⟩,⟨⟨Z247,Z3273,(R (R Z7296 u16 16) u80 80),Z247⟩,⟨Z1140,Z4508,Z1140,Z1140⟩,⟨(R u108 Z1853 108),Z5451,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2593,Z6731,Z2593,Z2593⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3515,(R (R Z7482 u16 16) u80 80),(R (R Z588 u16 16) u44 44)⟩,⟨Z1330,Z5002,Z1330,Z1330⟩,⟨(R u101 Z1997 101),Z5699,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2740 101),Z6878,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z766,Z3756,Z7764,Z766⟩,⟨Z1496,Z5133,Z1496,Z1496⟩,⟨(R u108 Z2266 108),Z5962,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2916 57),Z7005,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3174,Z7163,(R u1 Z45 1)⟩,⟨Z1033,Z4212,Z1033,Z1033⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5326,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2435,(R (R Z6348 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3294,(R (R Z7399 u16 16) u80 80),(R (R Z349 u69 69) u72 72)⟩,⟨Z1184,Z4580,Z1184,Z1184⟩,⟨(R u37 Z1878 37),Z5473,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2645,Z6754,Z2645,Z2645⟩⟩,⟨⟨Z643,Z3591,Z7529,Z643⟩,⟨(R u27 Z1374 27),Z5071,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u121 Z2102 121),Z5752,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2777,Z6913,Z2777,Z2777⟩⟩,⟨⟨Z888,Z3816,Z7845,Z888⟩,⟨Z1517,Z5154,Z1517,Z1517⟩,⟨(R u101 Z2310 101),Z6030,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2944 121),Z7039,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3200,(R (R Z7192 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4320,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1760,(R Z5378 u120 120),Z1760,Z1760⟩,⟨(R u121 Z2525 121),Z6554,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z475,Z3341,(R (R Z7431 u16 16) u80 80),Z475⟩,⟨(R u8 Z1211 8),(R Z4660 u120 120),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z1901 101),Z5500,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2661,(R (R Z6791 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z679,Z3641,Z7651,Z679⟩,⟨(R u91 Z1393 91),Z5089,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2156 108),Z5796,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2811,(R (R Z6940 u16 16) u80 80),Z2811,Z2811⟩⟩,⟨⟨Z925,Z3854,Z925,Z925⟩,⟨Z1537,Z5176,Z1537,Z1537⟩,⟨Z2348,Z6090,Z2348,Z2348⟩,⟨(R u121 Z2976 121),(R (R Z7068 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3076 u44 44),Z7108,(R u1 Z9 1)⟩,⟨(R u91 Z979 91),Z3885,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1566 27),Z5212,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2381,Z6226,Z2381,Z2381⟩⟩,⟨⟨Z181,Z3260,Z7248,Z181⟩,⟨(R u85 Z1128 85),Z4444,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1828,(R Z5412 u120 120),Z1828,Z1828⟩,⟨Z2581,(R (R Z6716 u16 16) u80 80),Z2581,Z2581⟩⟩,⟨⟨(R u27 Z531 27),Z3445,(R (R Z7457 u16 16) u80 80),(R u27 Z531 27)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4905,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z1969 37),Z5633,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2695 u120 120),Z6847,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z721 u80 80),Z3719,Z7737,(R Z721 u80 80)⟩,⟨Z1447,Z5113,Z1447,Z1447⟩,⟨(R u108 Z2254 108),Z5860,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2861,Z6983,Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3137 121),Z7135,(R u65 Z33 65)⟩,⟨Z1018,Z4144,Z1018,Z1018⟩,⟨Z1634,Z5305,Z1634,Z1634⟩,⟨Z2415,(R (R Z6328 u16 16) u80 80),Z2415,Z2415⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3277,(R (R Z7302 u16 16) u80 80),(R (R Z294 u69 69) u72 72)⟩,⟨Z1158,Z4524,Z1158,Z1158⟩,⟨(R u104 Z1857 104),(R Z5460 u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2616,Z6736,Z2616,Z2616⟩⟩,⟨⟨(R u108 Z595 108),Z3540,(R (R Z7486 u16 16) u80 80),(R u108 Z595 108)⟩,⟨Z1347,(R Z5053 u120 120),Z1347,Z1347⟩,⟨(R u104 Z2042 104),Z5715,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2753,Z6884,Z2753,Z2753⟩⟩,⟨⟨(R Z772 u80 80),Z3775,Z7784,(R Z772 u80 80)⟩,⟨Z1503,Z5137,Z1503,Z1503⟩,⟨(R u108 Z2270 108),(R (R Z5972 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2932 121),Z7024,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3181,Z7167,(R u65 Z65 65)⟩,⟨Z1037,Z4244,Z1037,Z1037⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5346,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u104 Z2463 104),Z6390,(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨(R u8 Z356 8),Z3303,(R (R Z7405 u16 16) u80 80),(R u8 Z356 8)⟩,⟨(R u85 Z1189 85),Z4596,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1883 37),Z5480,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2649,Z6763,Z2649,Z2649⟩⟩,⟨⟨Z654,Z3602,Z7559,Z654⟩,⟨(R u91 Z1380 91),Z5076,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2117,(R Z5775 u120 120),Z2117,Z2117⟩,⟨Z2788,Z6921,Z2788,Z2788⟩⟩,⟨⟨Z901,Z3821,Z901,Z901⟩,⟨Z1523,(R Z5161 u120 120),Z1523,Z1523⟩,⟨(R u101 Z2317 101),(R (R Z6044 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2948 57),Z7044,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3204,(R (R Z7198 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1106,(R Z4356 u120 120),Z1106,Z1106⟩,⟨Z1765,Z5384,Z1765,Z1765⟩,⟨Z2544,Z6564,Z2544,Z2544⟩⟩,⟨⟨Z485,Z3373,(R (R Z7435 u16 16) u80 80),Z485⟩,⟨(R u8 Z1215 8),Z4676,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1911 37),(R Z5505 u120 120),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2665,Z6801,Z2665,Z2665⟩⟩,⟨⟨Z689,Z3649,Z7674,Z689⟩,⟨(R u27 Z1397 27),Z5093,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2162,(R Z5839 u120 120),Z2162,Z2162⟩,⟨Z2824,(R (R Z6944 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨Z930,Z3861,Z930,Z930⟩,⟨Z1541,Z5180,Z1541,Z1541⟩,⟨Z2353,Z6100,Z2353,Z2353⟩,⟨(R u121 Z2980 121),(R (R Z7073 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u108 Z3095 108),Z7115,(R u1 Z16 1)⟩,⟨Z989,Z4052,Z989,Z989⟩,⟨(R u91 Z1585 91),Z5216,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2389,(R (R Z6294 u16 16) u80 80),Z2389,Z2389⟩⟩,⟨⟨(R Z189 u72 72),Z3265,Z7255,(R Z189 u72 72)⟩,⟨Z1132,Z4464,Z1132,Z1132⟩,⟨(R u104 Z1845 104),Z5429,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2585,Z6721,Z2585,Z2585⟩⟩,⟨⟨(R u91 Z548 91),Z3489,(R (R Z7474 u16 16) u80 80),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4917 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1973 37),Z5646,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2699 u120 120),Z6869,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z735,Z3743,Z7754,Z735⟩,⟨(R Z1473 u21 21),Z5117,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u108 Z2258 108),(R Z5865 u120 120),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2868,Z6995,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z3144 121),Z7141,(R u1 Z37 1)⟩,⟨Z1025,Z4164,Z1025,Z1025⟩,⟨Z1647,Z5314,Z1647,Z1647⟩,⟨Z2424,(R (R Z6336 u16 16) u80 80),Z2424,Z2424⟩⟩,⟨⟨(R Z298 u69 69),Z3281,(R (R Z7306 u16 16) u80 80),(R Z298 u69 69)⟩,⟨(R u85 Z1175 85),(R Z4540 u120 120),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5464,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2626,Z6742,Z2626,Z2626⟩⟩,⟨⟨(R u108 Z607 108),Z3569,Z7502,(R u108 Z607 108)⟩,⟨Z1352,Z5061,Z1352,Z1352⟩,⟨(R (R u104 (R Z2060 u72 72) 104) u120 120),Z5736,(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R u104 (R Z2060 u72 72) 104) u120 120)⟩,⟨Z2762,Z6898,Z2762,Z2762⟩⟩,⟨⟨Z830,Z3784,Z7795,Z830⟩,⟨Z1507,Z5142,Z1507,Z1507⟩,⟨(R u108 Z2274 108),Z6006,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2936 121),Z7030,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3188,(R (R Z7173 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1041,Z4280,Z1041,Z1041⟩,⟨Z1712,Z5360,Z1712,Z1712⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6472,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3312 u120 120),(R (R Z7409 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1199,Z4612,Z1199,Z1199⟩,⟨(R u101 Z1890 101),Z5487,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2653,(R (R Z6781 u16 16) u80 80),Z2653,Z2653⟩⟩,⟨⟨(R Z666 u69 69),Z3615,Z7633,(R Z666 u69 69)⟩,⟨(R u91 Z1384 91),Z5081,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2141 u44 44),(R Z5779 u120 120),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z2801 u120 120),Z6927,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z908,Z3825,Z908,Z908⟩,⟨Z1528,Z5165,Z1528,Z1528⟩,⟨Z2329,Z6066,Z2329,Z2329⟩,⟨(R u57 Z2952 57),Z7051,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3208,Z7203,(R u65 Z127 65)⟩,⟨Z1110,Z4372,Z1110,Z1110⟩,⟨Z1788,(R Z5399 u120 120),Z1788,Z1788⟩,⟨Z2560,Z6590,Z2560,Z2560⟩⟩,⟨⟨Z497,Z3380,(R (R Z7441 u16 16) u80 80),Z497⟩,⟨Z1219,Z4691,Z1219,Z1219⟩,⟨(R u37 Z1915 37),Z5540,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2673,Z6820,Z2673,Z2673⟩⟩,⟨⟨Z703,Z3661,Z7679,Z703⟩,⟨(R u27 Z1402 27),(R Z5098 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2193 u44 44),(R Z5848 u120 120),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2831,Z6949,Z2831,Z2831⟩⟩,⟨⟨Z934,Z3868,Z934,Z934⟩,⟨Z1545,Z5184,Z1545,Z1545⟩,⟨Z2361,Z6124,Z2361,Z2361⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7079 u16 16) u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3100,Z7122,(R u65 Z21 65)⟩,⟨Z1005,Z4096,Z1005,Z1005⟩,⟨(R u91 Z1592 91),Z5221,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2403,(R (R Z6306 u16 16) u80 80),Z2403,Z2403⟩⟩,⟨⟨(R Z193 u72 72),Z3269,Z7285,(R Z193 u72 72)⟩,⟨Z1136,Z4488,Z1136,Z1136⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5443,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2589,Z6727,Z2589,Z2589⟩⟩,⟨⟨(R u91 Z557 91),Z3508,(R (R Z7478 u16 16) u80 80),(R u91 Z557 91)⟩,⟨Z1307,Z4946,Z1307,Z1307⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5693,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u101 Z2732 101),Z6873,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z761,Z3749,Z7758,Z761⟩,⟨(R u85 Z1482 85),Z5127,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u108 Z2262 108),Z5872,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2877,Z6999,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3161,Z7158,(R u1 Z41 1)⟩,⟨Z1029,Z4180,Z1029,Z1029⟩,⟨(R Z1655 u80 80),Z5322,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2431,(R (R Z6342 u16 16) u80 80),Z2431,Z2431⟩⟩,⟨⟨Z326,Z3285,Z7347,Z326⟩,⟨Z1180,Z4556,Z1180,Z1180⟩,⟨(R u37 Z1873 37),(R Z5469 u120 120),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2639,Z6747,Z2639,Z2639⟩⟩,⟨⟨Z621,Z3575,Z7512,Z621⟩,⟨Z1356,Z5067,Z1356,Z1356⟩,⟨(R u57 Z2067 57),(R Z5748 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2771,Z6906,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z866 65),Z3810,Z7840,(R u65 Z866 65)⟩,⟨Z1511,Z5149,Z1511,Z1511⟩,⟨(R u37 Z2285 37),Z6016,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2940 121),Z7034,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨Z88,Z3195,Z7187,Z88⟩,⟨(R u85 Z1079 85),(R Z4300 u120 120),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1735,Z5370,Z1735,Z1735⟩,⟨Z2488,Z6534,Z2488,Z2488⟩⟩,⟨⟨(R u65 Z450 65),Z3321,(R (R Z7425 u16 16) u80 80),(R u65 Z450 65)⟩,⟨(R u8 Z1207 8),(R Z4636 u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1895 101),Z5494,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2657,(R (R Z6787 u16 16) u80 80),Z2657,Z2657⟩⟩,⟨⟨Z671,Z3633,Z7647,Z671⟩,⟨(R u91 Z1389 91),Z5085,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2147 108),(R Z5785 u120 120),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z2805 u120 120),(R (R Z6934 u16 16) u80 80),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z918,Z3833,Z918,Z918⟩,⟨Z1533,Z5171,Z1533,Z1533⟩,⟨Z2339,Z6082,Z2339,Z2339⟩,⟨(R u57 Z2956 57),Z7057,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨Z141,Z3219,Z7229,Z141⟩,⟨Z1114,Z4400,Z1114,Z1114⟩,⟨Z1812,(R Z5404 u120 120),Z1812,Z1812⟩,⟨Z2570,Z6676,Z2570,Z2570⟩⟩,⟨⟨Z506,Z3415,(R (R Z7447 u16 16) u80 80),Z506⟩,⟨Z1229,Z4704,Z1229,Z1229⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z5568 u120 120),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2681,Z6826,Z2681,Z2681⟩⟩,⟨⟨Z707,Z3668,Z7691,Z707⟩,⟨(R u91 Z1423 91),Z5103,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2200 108),Z5852,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2852,Z6958,Z2852,Z2852⟩⟩,⟨⟨(R u27 Z945 27),Z3876,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1550,(R Z5188 u120 120),Z1550,Z1550⟩,⟨Z2370,Z6154,Z2370,Z2370⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7084,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3073 u44 44),Z7092,(R u1 Z5 1)⟩,⟨(R u91 Z971 91),Z3882,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1559 27),Z5193,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2378,(R (R Z6176 u16 16) u80 80),Z2378,Z2378⟩⟩,⟨⟨Z165,Z3246,Z7238,Z165⟩,⟨(R u85 Z1125 85),Z4424,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1818,Z5409,Z1818,Z1818⟩,⟨Z2578,Z6712,Z2578,Z2578⟩⟩,⟨⟨Z511,Z3436,(R (R Z7452 u16 16) u80 80),Z511⟩,⟨(R (R Z1250 u72 72) u120 120),Z4724,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z1940 101),Z5587,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2689,Z6843,Z2689,Z2689⟩⟩,⟨⟨(R Z718 u80 80),Z3715,Z7719,(R Z718 u80 80)⟩,⟨(R u91 Z1428 91),Z5110,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2222,(R Z5857 u120 120),Z2222,Z2222⟩,⟨(R Z2857 u120 120),Z6979,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z3118 57),Z7132,(R u65 Z27 65)⟩,⟨Z1014,Z4128,Z1014,Z1014⟩,⟨Z1621,Z5275,Z1621,Z1621⟩,⟨Z2411,(R (R Z6316 u16 16) u80 80),Z2411,Z2411⟩⟩,⟨⟨(R u8 Z261 8),Z3274,(R (R Z7297 u16 16) u80 80),(R u8 Z261 8)⟩,⟨Z1141,Z4512,Z1141,Z1141⟩,⟨Z1854,Z5452,Z1854,Z1854⟩,⟨Z2594,Z6732,Z2594,Z2594⟩⟩,⟨⟨(R Z589 u44 44),Z3536,(R (R Z7483 u16 16) u80 80),(R Z589 u44 44)⟩,⟨Z1331,Z5045,Z1331,Z1331⟩,⟨(R u101 Z1998 101),Z5700,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6879,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z768,Z3757,Z7765,Z768⟩,⟨Z1500,(R Z5134 u120 120),Z1500,Z1500⟩,⟨(R u108 Z2267 108),(R (R Z5969 u16 16) u80 80),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2929 57),Z7008,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3175,Z7164,(R u65 Z62 65)⟩,⟨Z1034,Z4220,Z1034,Z1034⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5329,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2438,Z6362,Z2438,Z2438⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3297,(R (R Z7400 u16 16) u80 80),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1186 85),Z4584,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1879 37),Z5474,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2646,Z6755,Z2646,Z2646⟩⟩,⟨⟨Z645,Z3593,Z7533,Z645⟩,⟨(R u27 Z1377 27),Z5072,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2106 121),Z5759,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2778,Z6915,Z2778,Z2778⟩⟩,⟨⟨Z894,Z3817,Z7849,Z894⟩,⟨Z1518,Z5155,Z1518,Z1518⟩,⟨(R u101 Z2311 101),Z6036,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2945 121),Z7041,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3201,(R (R Z7193 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4328,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1761,Z5379,Z1761,Z1761⟩,⟨(R u121 Z2529 121),Z6556,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z478,Z3351,(R (R Z7432 u16 16) u80 80),Z478⟩,⟨Z1212,Z4664,Z1212,Z1212⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5501,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2662,(R (R Z6792 u16 16) u80 80),Z2662,Z2662⟩⟩,⟨⟨Z680,Z3642,Z7654,Z680⟩,⟨Z1394,Z5090,Z1394,Z1394⟩,⟨(R u108 Z2157 108),(R Z5803 u120 120),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2813,(R (R Z6941 u16 16) u80 80),Z2813,Z2813⟩⟩,⟨⟨Z926,Z3858,Z926,Z926⟩,⟨Z1538,Z5177,Z1538,Z1538⟩,⟨Z2350,Z6094,Z2350,Z2350⟩,⟨(R u121 Z2977 121),(R (R Z7070 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3077 u44 44),Z7109,(R u1 Z10 1)⟩,⟨(R u91 Z980 91),Z3887,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1571 27),Z5213,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2382,(R (R Z6234 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z182,Z3262,Z7251,Z182⟩,⟨(R u85 Z1129 85),Z4448,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1834,(R Z5413 u120 120),Z1834,Z1834⟩,⟨Z2582,Z6717,Z2582,Z2582⟩⟩,⟨⟨(R u91 Z541 91),Z3446,(R (R Z7458 u16 16) u80 80),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4910,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1970 37),(R Z5634 u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2696 u120 120),Z6850,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z722,Z3721,Z7738,Z722⟩,⟨(R Z1468 u21 21),Z5114,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u108 Z2255 108),Z5861,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2863,Z6986,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3138 121),Z7136,(R (R u65 Z34 65) u69 69)⟩,⟨Z1019,Z4148,Z1019,Z1019⟩,⟨Z1636,(R Z5308 u120 120),Z1636,Z1636⟩,⟨Z2416,(R (R Z6330 u16 16) u80 80),Z2416,Z2416⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3278,(R (R Z7303 u16 16) u80 80),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1169 u21 21),Z4528,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z1858 108),Z5461,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2619,Z6737,Z2619,Z2619⟩⟩,⟨⟨(R u108 Z600 108),Z3563,(R (R Z7487 u16 16) u80 80),(R u108 Z600 108)⟩,⟨Z1348,Z5057,Z1348,Z1348⟩,⟨(R u104 Z2048 104),Z5716,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨Z2754,(R (R Z6886 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z773 u80 80),Z3776,Z7789,(R Z773 u80 80)⟩,⟨Z1504,Z5138,Z1504,Z1504⟩,⟨(R u108 Z2271 108),Z5974,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2933 121),Z7025,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3183,Z7170,(R u65 Z66 65)⟩,⟨Z1038,Z4248,Z1038,Z1038⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5357,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6394,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩⟩,⟨⟨(R u8 Z359 8),Z3306,(R (R Z7406 u16 16) u80 80),(R u8 Z359 8)⟩,⟨(R u85 Z1190 85),Z4600,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1885 37),Z5481,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2650,(R (R Z6764 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨Z656,Z3603,Z7561,Z656⟩,⟨(R u91 Z1381 91),Z5077,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2135,Z5776,Z2135,Z2135⟩,⟨Z2796,Z6922,Z2796,Z2796⟩⟩,⟨⟨Z904,Z3822,Z904,Z904⟩,⟨Z1524,Z5162,Z1524,Z1524⟩,⟨(R u101 Z2320 101),Z6060,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2949 57),Z7048,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3205,(R (R Z7199 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1107,Z4360,Z1107,Z1107⟩,⟨Z1773,Z5388,Z1773,Z1773⟩,⟨Z2553,Z6568,Z2553,Z2553⟩⟩,⟨⟨Z488,Z3375,(R (R Z7438 u16 16) u80 80),Z488⟩,⟨Z1216,(R Z4680 u120 120),Z1216,Z1216⟩,⟨(R u37 Z1912 37),Z5506,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2666,Z6804,Z2666,Z2666⟩⟩,⟨⟨Z690,Z3651,Z7675,Z690⟩,⟨(R u27 Z1398 27),Z5095,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2168,Z5841,Z2168,Z2168⟩,⟨Z2827,(R (R Z6945 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z931,Z3862,Z931,Z931⟩,⟨Z1542,Z5181,Z1542,Z1542⟩,⟨Z2354,Z6104,Z2354,Z2354⟩,⟨(R u121 Z2981 121),(R (R Z7076 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3096,Z7116,(R u1 Z17 1)⟩,⟨Z1001,Z4060,Z1001,Z1001⟩,⟨(R u91 Z1586 91),(R Z5218 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2392,(R (R Z6296 u16 16) u80 80),Z2392,Z2392⟩⟩,⟨⟨(R Z190 u72 72),Z3266,Z7279,(R Z190 u72 72)⟩,⟨Z1133,Z4468,Z1133,Z1133⟩,⟨(R u108 Z1846 108),Z5431,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2586,Z6722,Z2586,Z2586⟩⟩,⟨⟨(R u91 Z550 91),Z3491,(R (R Z7475 u16 16) u80 80),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4919,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1974 37),(R Z5648 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2700,Z6870,Z2700,Z2700⟩⟩,⟨⟨Z737,Z3745,Z7755,Z737⟩,⟨(R u85 Z1475 85),Z5121,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2259 108),(R Z5869 u120 120),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2870,Z6996,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z3150 121),Z7142,(R u1 Z38 1)⟩,⟨Z1026,Z4168,Z1026,Z1026⟩,⟨Z1650,Z5315,Z1650,Z1650⟩,⟨Z2427,(R (R Z6338 u16 16) u80 80),Z2427,Z2427⟩⟩,⟨⟨Z300,Z3282,Z7309,Z300⟩,⟨(R u85 Z1176 85),Z4544,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5465,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2627,Z6743,Z2627,Z2627⟩⟩,⟨⟨(R u108 Z611 108),Z3570,Z7506,(R u108 Z611 108)⟩,⟨Z1353,Z5063,Z1353,Z1353⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u120 120),Z5737,(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120)⟩,⟨Z2764,Z6901,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z833 1),Z3787,Z7837,(R u1 Z833 1)⟩,⟨Z1508,Z5143,Z1508,Z1508⟩,⟨(R u108 Z2275 108),Z6010,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2937 121),Z7031,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3192,Z7177,(R u65 Z70 65)⟩,⟨(R u85 Z1070 85),Z4288,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1726,Z5361,Z1726,Z1726⟩,⟨(R u108 Z2473 108),Z6476,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3314 u120 120),(R (R Z7410 u16 16) u80 80),(R u65 Z437 65)⟩,⟨Z1201,Z4616,Z1201,Z1201⟩,⟨(R u101 Z1891 101),(R Z5490 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2654,(R (R Z6782 u16 16) u80 80),Z2654,Z2654⟩⟩,⟨⟨(R Z668 u69 69),Z3619,Z7640,(R Z668 u69 69)⟩,⟨(R u91 Z1385 91),Z5082,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2142,Z5780,Z2142,Z2142⟩,⟨(R Z2802 u120 120),Z6928,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z909,Z3828,Z909,Z909⟩,⟨Z1529,(R Z5168 u120 120),Z1529,Z1529⟩,⟨Z2332,Z6068,Z2332,Z2332⟩,⟨(R u57 Z2953 57),Z7052,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3209,Z7205,(R u65 Z129 65)⟩,⟨Z1111,Z4380,Z1111,Z1111⟩,⟨Z1791,Z5401,Z1791,Z1791⟩,⟨Z2564,Z6662,Z2564,Z2564⟩⟩,⟨⟨Z499,Z3382,(R (R Z7442 u16 16) u80 80),Z499⟩,⟨(R u8 Z1220 8),Z4692,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5545,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z2675,Z6823,Z2675,Z2675⟩⟩,⟨⟨Z704,Z3663,Z7680,Z704⟩,⟨(R u27 Z1403 27),Z5099,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2194 u44 44),(R Z5849 u120 120),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2845,Z6953,Z2845,Z2845⟩⟩,⟨⟨Z935,Z3873,Z935,Z935⟩,⟨Z1546,Z5185,Z1546,Z1546⟩,⟨Z2367,Z6128,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7080 u16 16) u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3105,Z7124,(R u65 Z22 65)⟩,⟨Z1008,(R Z4108 u120 120),Z1008,Z1008⟩,⟨(R u91 Z1596 91),Z5233,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2404,(R (R Z6308 u16 16) u80 80),Z2404,Z2404⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3270,Z7289,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1137,Z4496,Z1137,Z1137⟩,⟨(R u104 Z1850 104),Z5445,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2590,Z6728,Z2590,Z2590⟩⟩,⟨⟨(R u91 Z558 91),Z3509,(R (R Z7479 u16 16) u80 80),(R u91 Z558 91)⟩,⟨Z1321,Z4955,Z1321,Z1321⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5695,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u101 Z2734 101),Z6874,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z763,Z3750,Z7759,Z763⟩,⟨Z1483,Z5128,Z1483,Z1483⟩,⟨(R u108 Z2263 108),Z5954,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2881,Z7000,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3166,Z7159,(R u1 Z42 1)⟩,⟨Z1030,Z4184,Z1030,Z1030⟩,⟨(R Z1656 u80 80),(R Z5323 u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2432,(R (R Z6343 u16 16) u80 80),Z2432,Z2432⟩⟩,⟨⟨Z343,Z3288,Z7351,Z343⟩,⟨Z1181,Z4563,Z1181,Z1181⟩,⟨(R u37 Z1874 37),Z5470,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2641,(R (R Z6749 u16 16) u80 80),Z2641,Z2641⟩⟩,⟨⟨Z634,Z3577,Z7519,Z634⟩,⟨Z1357,Z5068,Z1357,Z1357⟩,⟨(R u57 Z2076 57),(R Z5749 u120 120),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2774,Z6907,Z2774,Z2774⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3811,Z7841,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1512,Z5151,Z1512,Z1512⟩,⟨(R u37 Z2291 37),Z6018,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2941 121),Z7035,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3197,(R (R Z7188 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u85 Z1083 85),Z4304,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1736,Z5372,Z1736,Z1736⟩,⟨(R u57 Z2490 57),Z6536,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z455,Z3326,(R (R Z7428 u16 16) u80 80),Z455⟩,⟨Z1208,Z4640,Z1208,Z1208⟩,⟨(R u101 Z1896 101),Z5496,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2658,(R (R Z6788 u16 16) u80 80),Z2658,Z2658⟩⟩,⟨⟨Z676,Z3635,Z7648,Z676⟩,⟨(R u91 Z1390 91),Z5086,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2150,Z5786,Z2150,Z2150⟩,⟨Z2806,(R (R Z6935 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨Z920,Z3835,Z920,Z920⟩,⟨Z1534,Z5172,Z1534,Z1534⟩,⟨Z2341,Z6084,Z2341,Z2341⟩,⟨(R u121 Z2973 121),Z7059,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3233,Z7232,(R u8 Z158 8)⟩,⟨Z1115,(R Z4408 u120 120),Z1115,Z1115⟩,⟨Z1813,Z5405,Z1813,Z1813⟩,⟨Z2571,Z6690,Z2571,Z2571⟩⟩,⟨⟨Z507,Z3417,(R (R Z7448 u16 16) u80 80),Z507⟩,⟨Z1232,Z4708,Z1232,Z1232⟩,⟨(R u101 Z1936 101),(R Z5573 u120 120),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2682,Z6829,Z2682,Z2682⟩⟩,⟨⟨Z714,Z3670,Z7693,Z714⟩,⟨(R u91 Z1424 91),Z5105,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2201 108),(R Z5853 u120 120),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R Z2853 u120 120),Z6971,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u27 Z954 27),Z3877,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1551,(R Z5189 u120 120),Z1551,Z1551⟩,⟨Z2371,Z6156,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7085,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3074,Z7093,(R u1 Z6 1)⟩,⟨(R u91 Z973 91),Z3883,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1564 27),Z5202,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2379,Z6194,Z2379,Z2379⟩⟩,⟨⟨Z175,Z3258,Z7242,Z175⟩,⟨(R u85 Z1126 85),Z4428,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1821,Z5410,Z1821,Z1821⟩,⟨Z2579,Z6714,Z2579,Z2579⟩⟩,⟨⟨(R u27 Z518 27),Z3441,(R (R Z7455 u16 16) u80 80),(R u27 Z518 27)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4728,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z1941 101),Z5606,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2693,Z6844,Z2693,Z2693⟩⟩,⟨⟨(R Z719 u80 80),Z3716,Z7728,(R Z719 u80 80)⟩,⟨(R u91 Z1429 91),(R Z5111 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2250 108),(R Z5858 u120 120),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2858,Z6980,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z3132 121),Z7133,(R u65 Z31 65)⟩,⟨Z1015,Z4136,Z1015,Z1015⟩,⟨(R Z1627 u16 16),Z5301,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2412,(R (R Z6326 u16 16) u80 80),Z2412,Z2412⟩⟩,⟨⟨(R u8 Z263 8),Z3275,(R (R Z7298 u16 16) u80 80),(R u8 Z263 8)⟩,⟨Z1147,Z4516,Z1147,Z1147⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5453,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2600,(R (R Z6733 u16 16) u80 80),Z2600,Z2600⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3538,(R (R Z7484 u16 16) u80 80),(R (R Z590 u16 16) u44 44)⟩,⟨Z1344,(R Z5051 u120 120),Z1344,Z1344⟩,⟨(R u101 Z1999 101),(R Z5702 u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6880,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z770,Z3760,Z7767,Z770⟩,⟨Z1501,Z5135,Z1501,Z1501⟩,⟨(R u108 Z2268 108),(R (R Z5970 u16 16) u80 80),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2930 121),Z7022,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3178,Z7165,(R u65 Z63 65)⟩,⟨Z1035,Z4232,Z1035,Z1035⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5334,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z6364,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R Z352 u69 69),Z3300,(R (R Z7401 u16 16) u80 80),(R Z352 u69 69)⟩,⟨(R u85 Z1187 85),Z4588,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1880 37),Z5478,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2647,Z6760,Z2647,Z2647⟩⟩,⟨⟨Z647,Z3594,Z7554,Z647⟩,⟨(R u91 Z1378 91),Z5073,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2109 121),Z5773,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2779,Z6916,Z2779,Z2779⟩⟩,⟨⟨Z896,Z3818,Z7850,Z896⟩,⟨Z1519,Z5156,Z1519,Z1519⟩,⟨(R u101 Z2313 101),Z6040,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2946,Z7042,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3202,(R (R Z7196 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4344,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1762,Z5381,Z1762,Z1762⟩,⟨Z2537,Z6558,Z2537,Z2537⟩⟩,⟨⟨Z481,Z3359,(R (R Z7433 u16 16) u80 80),Z481⟩,⟨(R u8 Z1213 8),Z4668,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1905,(R Z5503 u120 120),Z1905,Z1905⟩,⟨Z2663,Z6794,Z2663,Z2663⟩⟩,⟨⟨Z681,Z3644,Z7655,Z681⟩,⟨(R u27 Z1395 27),Z5091,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2158 108),Z5804,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2815,(R (R Z6942 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z927,Z3859,Z927,Z927⟩,⟨Z1539,Z5178,Z1539,Z1539⟩,⟨Z2351,Z6096,Z2351,Z2351⟩,⟨(R u121 Z2978 121),(R (R Z7071 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u108 Z3092 108),Z7113,(R u1 Z13 1)⟩,⟨(R u91 Z982 91),Z3888,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1580 91),Z5214,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2383,(R (R Z6236 u16 16) u80 80),Z2383,Z2383⟩⟩,⟨⟨Z187,Z3263,Z7253,Z187⟩,⟨(R u85 Z1130 85),(R Z4456 u120 120),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5414 u120 120),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2583,Z6719,Z2583,Z2583⟩⟩,⟨⟨(R u91 Z544 91),Z3447,(R (R Z7459 u16 16) u80 80),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4911,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1971 37),(R Z5639 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2697,Z6851,Z2697,Z2697⟩⟩,⟨⟨(R Z723 u80 80),Z3722,Z7739,(R Z723 u80 80)⟩,⟨(R Z1469 u21 21),Z5115,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2256 108),(R Z5863 u120 120),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2864,Z6988,Z2864,Z2864⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z3142 121),Z7139,Z35⟩,⟨Z1021,Z4152,Z1021,Z1021⟩,⟨Z1641,(R Z5309 u120 120),Z1641,Z1641⟩,⟨Z2418,(R (R Z6332 u16 16) u80 80),Z2418,Z2418⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3279,(R (R Z7304 u16 16) u80 80),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1170 u21 21),Z4532,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z1859 108),Z5462,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2621,Z6738,Z2621,Z2621⟩⟩,⟨⟨Z605,Z3564,(R (R Z7488 u16 16) u80 80),Z605⟩,⟨Z1350,Z5058,Z1350,Z1350⟩,⟨(R (R u104 Z2058 104) u120 120),(R Z5734 u120 120),(R (R u104 Z2058 104) u120 120),(R (R u104 Z2058 104) u120 120)⟩,⟨Z2755,Z6890,Z2755,Z2755⟩⟩,⟨⟨(R Z774 u80 80),Z3782,Z7791,(R Z774 u80 80)⟩,⟨Z1505,Z5139,Z1505,Z1505⟩,⟨(R u108 Z2272 108),Z5990,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2934 121),Z7026,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3186,Z7171,(R u65 Z67 65)⟩,⟨Z1039,Z4264,Z1039,Z1039⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5358,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2467 108),Z6454,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u8 Z365 8),Z3309,(R (R Z7407 u16 16) u80 80),(R u8 Z365 8)⟩,⟨Z1193,Z4604,Z1193,Z1193⟩,⟨(R u37 Z1888 37),Z5485,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2651,Z6778,Z2651,Z2651⟩⟩,⟨⟨Z660,Z3604,Z7563,Z660⟩,⟨(R u91 Z1382 91),Z5078,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2138 u44 44),Z5777,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2797,Z6923,Z2797,Z2797⟩⟩,⟨⟨Z905,Z3823,Z905,Z905⟩,⟨Z1526,Z5163,Z1526,Z1526⟩,⟨(R u101 Z2322 101),Z6062,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2950 57),Z7049,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3206,(R (R Z7200 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1108,Z4364,Z1108,Z1108⟩,⟨Z1786,(R Z5393 u120 120),Z1786,Z1786⟩,⟨Z2554,Z6586,Z2554,Z2554⟩⟩,⟨⟨Z491,Z3376,(R (R Z7439 u16 16) u80 80),Z491⟩,⟨(R u8 Z1217 8),Z4684,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u37 Z1913 37),Z5507,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2667,Z6805,Z2667,Z2667⟩⟩,⟨⟨Z691,Z3653,Z7676,Z691⟩,⟨(R u27 Z1399 27),Z5096,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2170,(R Z5843 u120 120),Z2170,Z2170⟩,⟨Z2829,Z6947,Z2829,Z2829⟩⟩,⟨⟨Z932,Z3864,Z932,Z932⟩,⟨Z1543,Z5182,Z1543,Z1543⟩,⟨Z2355,(R (R Z6110 u16 16) u80 80),Z2355,Z2355⟩,⟨(R u121 Z2982 121),(R (R Z7077 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u108 Z3097 108),Z7118,(R u1 Z18 1)⟩,⟨Z1002,Z4068,Z1002,Z1002⟩,⟨(R u91 Z1590 91),Z5219,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2398,(R (R Z6302 u16 16) u80 80),Z2398,Z2398⟩⟩,⟨⟨Z191,Z3267,Z7280,Z191⟩,⟨Z1134,Z4472,Z1134,Z1134⟩,⟨Z1847,Z5432,Z1847,Z1847⟩,⟨Z2587,Z6725,Z2587,Z2587⟩⟩,⟨⟨(R u91 Z554 91),Z3495,(R (R Z7476 u16 16) u80 80),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4937,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5666,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u37 Z2703 37),Z6871,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z738,Z3746,Z7756,Z738⟩,⟨Z1476,(R Z5123 u120 120),Z1476,Z1476⟩,⟨(R u108 Z2260 108),(R Z5870 u120 120),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2872,Z6997,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3155,Z7143,(R u1 Z39 1)⟩,⟨Z1027,Z4172,Z1027,Z1027⟩,⟨(R Z1653 u80 80),Z5317,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2429,(R (R Z6340 u16 16) u80 80),Z2429,Z2429⟩⟩,⟨⟨(R u8 Z308 8),Z3283,Z7337,(R u8 Z308 8)⟩,⟨(R u85 Z1177 85),Z4548,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u104 Z1863 104),Z5467,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2630,Z6744,Z2630,Z2630⟩⟩,⟨⟨(R Z612 u80 80),Z3572,Z7507,(R Z612 u80 80)⟩,⟨Z1354,Z5065,Z1354,Z1354⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u120 120),(R Z5739 u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120)⟩,⟨Z2766,(R (R Z6902 u16 16) u80 80),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z859 65),Z3789,Z7838,(R u65 Z859 65)⟩,⟨Z1509,(R Z5144 u120 120),Z1509,Z1509⟩,⟨Z2276,Z6012,Z2276,Z2276⟩,⟨(R u121 Z2938 121),Z7032,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3193,Z7178,(R u65 Z71 65)⟩,⟨(R u85 Z1073 85),Z4292,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1733,Z5366,Z1733,Z1733⟩,⟨(R u104 Z2475 104),Z6494,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3315 u120 120),(R (R Z7423 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1202,Z4620,Z1202,Z1202⟩,⟨(R u101 Z1892 101),Z5492,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2655,(R (R Z6783 u16 16) u80 80),Z2655,Z2655⟩⟩,⟨⟨(R Z669 u69 69),Z3620,Z7643,(R Z669 u69 69)⟩,⟨(R u91 Z1387 91),Z5083,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2144 108),(R Z5783 u120 120),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z2803 u120 120),Z6931,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z911,Z3829,Z911,Z911⟩,⟨Z1530,Z5169,Z1530,Z1530⟩,⟨Z2335,Z6078,Z2335,Z2335⟩,⟨(R u57 Z2954 57),(R (R Z7053 u16 16) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3210,Z7212,(R u65 Z130 65)⟩,⟨Z1112,Z4388,Z1112,Z1112⟩,⟨Z1797,Z5402,Z1797,Z1797⟩,⟨Z2567,Z6664,Z2567,Z2567⟩⟩,⟨⟨Z501,Z3384,(R (R Z7443 u16 16) u80 80),Z501⟩,⟨(R u8 Z1221 8),(R Z4696 u120 120),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5549,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2676,Z6824,Z2676,Z2676⟩⟩,⟨⟨Z705,Z3665,Z7683,Z705⟩,⟨(R u91 Z1421 91),Z5100,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2197 108),Z5850,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2847,Z6955,Z2847,Z2847⟩⟩,⟨⟨Z936,Z3874,Z936,Z936⟩,⟨Z1548,Z5186,Z1548,Z1548⟩,⟨Z2368,Z6130,Z2368,Z2368⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7081 u16 16) u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3106 57),Z7125,(R u65 Z23 65)⟩,⟨Z1011,Z4112,Z1011,Z1011⟩,⟨(R u91 Z1597 91),Z5242,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2406,(R (R Z6310 u16 16) u80 80),Z2406,Z2406⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3271,(R (R Z7293 u16 16) u80 80),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1138,(R Z4500 u120 120),Z1138,Z1138⟩,⟨(R u104 Z1851 104),Z5446,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2591,Z6729,Z2591,Z2591⟩⟩,⟨⟨Z560,Z3510,(R (R Z7480 u16 16) u80 80),Z560⟩,⟨Z1324,Z4963,Z1324,Z1324⟩,⟨(R u101 Z1995 101),Z5696,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6876,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z764,Z3752,Z7761,Z764⟩,⟨(R u85 Z1487 85),Z5129,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2264 108),Z5956,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z2884 u40 40),Z7003,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3172,Z7160,(R u1 Z43 1)⟩,⟨Z1031,Z4188,Z1031,Z1031⟩,⟨(R Z1657 u80 80),Z5324,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2433,(R (R Z6344 u16 16) u80 80),Z2433,Z2433⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3291,Z7358,(R (R Z347 u69 69) u72 72)⟩,⟨Z1182,(R Z4573 u120 120),Z1182,Z1182⟩,⟨(R u37 Z1875 37),Z5471,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2642,Z6752,Z2642,Z2642⟩⟩,⟨⟨Z640,Z3578,Z7525,Z640⟩,⟨Z1358,(R Z5069 u120 120),Z1358,Z1358⟩,⟨(R u121 Z2093 121),Z5750,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2775,Z6908,Z2775,Z2775⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3813,Z7842,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1513,Z5152,Z1513,Z1513⟩,⟨(R u101 Z2304 101),Z6022,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2942 121),Z7036,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3198,(R (R Z7190 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4308,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1737,Z5376,Z1737,Z1737⟩,⟨(R u121 Z2516 121),Z6546,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z459,Z3327,(R (R Z7429 u16 16) u80 80),Z459⟩,⟨(R u8 Z1209 8),Z4644,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1898 101),Z5497,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2659,(R (R Z6789 u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨Z677,Z3637,Z7649,Z677⟩,⟨(R u91 Z1391 91),Z5087,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2154 108),Z5787,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2807,(R (R Z6936 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨Z922,Z3837,Z922,Z922⟩,⟨Z1535,(R Z5174 u120 120),Z1535,Z1535⟩,⟨Z2342,Z6086,Z2342,Z2342⟩,⟨(R u121 Z2974 121),Z7063,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3234,Z7233,(R u8 Z159 8)⟩,⟨(R u85 Z1122 85),Z4412,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1814,Z5406,Z1814,Z1814⟩,⟨Z2573,Z6694,Z2573,Z2573⟩⟩,⟨⟨Z508,Z3432,(R (R Z7449 u16 16) u80 80),Z508⟩,⟨Z1238,(R Z4712 u120 120),Z1238,Z1238⟩,⟨(R u101 Z1937 101),Z5574,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2683,Z6835,Z2683,Z2683⟩⟩,⟨⟨Z715,Z3708,Z7695,Z715⟩,⟨(R u91 Z1425 91),Z5106,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2205 108),Z5854,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z2854 u120 120),Z6972,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z964 91),Z3879,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1552,Z5190,Z1552,Z1552⟩,⟨Z2374,Z6158,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7086,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3075 u44 44),Z7094,(R u1 Z7 1)⟩,⟨(R u91 Z977 91),Z3884,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1565 27),Z5205,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2380,Z6196,Z2380,Z2380⟩⟩,⟨⟨Z176,Z3259,Z7244,Z176⟩,⟨(R u85 Z1127 85),Z4440,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1822,Z5411,Z1822,Z1822⟩,⟨Z2580,Z6715,Z2580,Z2580⟩⟩,⟨⟨(R u27 Z522 27),Z3443,(R (R Z7456 u16 16) u80 80),(R u27 Z522 27)⟩,⟨(R (R Z1252 u72 72) u120 120),Z4732,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z1958,(R Z5613 u120 120),Z1958,Z1958⟩,⟨(R Z2694 u120 120),Z6846,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z720 u80 80),Z3718,Z7735,(R Z720 u80 80)⟩,⟨(R u91 Z1430 91),Z5112,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2253 108),(R Z5859 u120 120),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2860,Z6982,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3136 121),Z7134,(R u65 Z32 65)⟩,⟨Z1016,Z4140,Z1016,Z1016⟩,⟨(R Z1630 u16 16),(R Z5303 u120 120),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2414,(R (R Z6327 u16 16) u80 80),Z2414,Z2414⟩⟩,⟨⟨Z272,Z3276,(R (R Z7301 u16 16) u80 80),Z272⟩,⟨Z1148,Z4520,Z1148,Z1148⟩,⟨(R u104 Z1856 104),Z5457,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2606,Z6734,Z2606,Z2606⟩⟩,⟨⟨Z593,Z3539,(R (R Z7485 u16 16) u80 80),Z593⟩,⟨Z1345,(R Z5052 u120 120),Z1345,Z1345⟩,⟨(R u101 Z2000 101),Z5711,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6882,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z771 u80 80),Z3763,Z7768,(R Z771 u80 80)⟩,⟨Z1502,Z5136,Z1502,Z1502⟩,⟨(R u108 Z2269 108),(R (R Z5971 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2931 121),Z7023,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3180,Z7166,(R u65 Z64 65)⟩,⟨Z1036,(R Z4240 u120 120),Z1036,Z1036⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5336 u120 120),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u108 Z2462 108),Z6366,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u8 Z354 8),Z3302,(R (R Z7402 u16 16) u80 80),(R u8 Z354 8)⟩,⟨(R u85 Z1188 85),Z4592,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1881 37),Z5479,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2648,Z6762,Z2648,Z2648⟩⟩,⟨⟨Z648,Z3596,Z7555,Z648⟩,⟨(R u91 Z1379 91),Z5074,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2112,Z5774,Z2112,Z2112⟩,⟨Z2784,(R (R Z6917 u16 16) u80 80),Z2784,Z2784⟩⟩,⟨⟨Z898,Z3820,Z7852,Z898⟩,⟨Z1520,Z5159,Z1520,Z1520⟩,⟨(R u101 Z2316 101),(R (R Z6042 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2947 57),Z7043,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3203,(R (R Z7197 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1095,Z4348,Z1095,Z1095⟩,⟨Z1763,Z5383,Z1763,Z1763⟩,⟨Z2541,Z6562,Z2541,Z2541⟩⟩,⟨⟨Z484,Z3372,(R (R Z7434 u16 16) u80 80),Z484⟩,⟨Z1214,Z4672,Z1214,Z1214⟩,⟨(R u37 Z1910 37),(R Z5504 u120 120),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2664,Z6797,Z2664,Z2664⟩⟩,⟨⟨Z688,Z3645,Z7673,Z688⟩,⟨(R u27 Z1396 27),Z5092,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2159 108),Z5805,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2819,(R (R Z6943 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨Z929,Z3860,Z929,Z929⟩,⟨Z1540,(R Z5179 u120 120),Z1540,Z1540⟩,⟨Z2352,Z6098,Z2352,Z2352⟩,⟨(R u121 Z2979 121),(R (R Z7072 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u108 Z3094 108),Z7114,(R u1 Z15 1)⟩,⟨Z985,Z3890,Z985,Z985⟩,⟨(R u91 Z1584 91),Z5215,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2388,Z6254,Z2388,Z2388⟩⟩,⟨⟨(R Z188 u72 72),Z3264,Z7254,(R Z188 u72 72)⟩,⟨(R u85 Z1131 85),Z4460,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5428,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2584,Z6720,Z2584,Z2584⟩⟩,⟨⟨(R u91 Z546 91),Z3449,(R (R Z7460 u16 16) u80 80),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4915,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z1972 37),(R Z5643 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2698 u120 120),Z6855,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z724,Z3742,Z7740,Z724⟩,⟨Z1470,Z5116,Z1470,Z1470⟩,⟨(R u108 Z2257 108),(R Z5864 u120 120),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2866,Z6992,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z3143 121),Z7140,(R u1 Z36 1)⟩,⟨Z1022,Z4156,Z1022,Z1022⟩,⟨Z1643,Z5312,Z1643,Z1643⟩,⟨Z2421,(R (R Z6334 u16 16) u80 80),Z2421,Z2421⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3280,(R (R Z7305 u16 16) u80 80),(R (R Z297 u69 69) u72 72)⟩,⟨Z1173,Z4536,Z1173,Z1173⟩,⟨Z1860,Z5463,Z1860,Z1860⟩,⟨Z2623,Z6739,Z2623,Z2623⟩⟩,⟨⟨(R u108 Z606 108),Z3568,Z7501,(R u108 Z606 108)⟩,⟨Z1351,Z5059,Z1351,Z1351⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5735,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨Z2760,Z6895,Z2760,Z2760⟩⟩,⟨⟨(R Z775 u80 80),Z3783,Z7793,(R Z775 u80 80)⟩,⟨Z1506,Z5140,Z1506,Z1506⟩,⟨(R u108 Z2273 108),Z5994,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2935 121),Z7027,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3187,Z7172,(R u65 Z68 65)⟩,⟨Z1040,Z4272,Z1040,Z1040⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5359 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u104 Z2469 104),Z6456,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3311 u120 120),(R (R Z7408 u16 16) u80 80),(R u1 Z411 1)⟩,⟨Z1194,(R Z4608 u120 120),Z1194,Z1194⟩,⟨(R u101 Z1889 101),Z5486,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2652,(R (R Z6779 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨(R Z665 u69 69),Z3613,Z7565,(R Z665 u69 69)⟩,⟨(R u91 Z1383 91),Z5079,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2140 u44 44),Z5778,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2800 u120 120),Z6926,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z906,Z3824,Z906,Z906⟩,⟨Z1527,Z5164,Z1527,Z1527⟩,⟨Z2325,Z6064,Z2325,Z2325⟩,⟨(R u57 Z2951 57),Z7050,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3207,(R (R Z7201 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1109,Z4368,Z1109,Z1109⟩,⟨Z1787,Z5398,Z1787,Z1787⟩,⟨Z2557,Z6588,Z2557,Z2557⟩⟩,⟨⟨Z495,Z3378,(R (R Z7440 u16 16) u80 80),Z495⟩,⟨(R u8 Z1218 8),Z4688,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1914 37),Z5508,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2670,Z6819,Z2670,Z2670⟩⟩,⟨⟨Z702,Z3658,Z7678,Z702⟩,⟨(R u27 Z1400 27),Z5097,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2188,(R Z5847 u120 120),Z2188,Z2188⟩,⟨Z2830,Z6948,Z2830,Z2830⟩⟩,⟨⟨Z933,Z3866,Z933,Z933⟩,⟨Z1544,(R Z5183 u120 120),Z1544,Z1544⟩,⟨Z2358,(R (R Z6112 u16 16) u80 80),Z2358,Z2358⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7078 u16 16) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u108 Z3098 108),Z7119,(R u65 Z19 65)⟩,⟨Z1004,Z4080,Z1004,Z1004⟩,⟨(R u91 Z1591 91),Z5220,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2401,(R (R Z6304 u16 16) u80 80),Z2401,Z2401⟩⟩,⟨⟨(R Z192 u72 72),Z3268,Z7282,(R Z192 u72 72)⟩,⟨Z1135,Z4480,Z1135,Z1135⟩,⟨Z1848,Z5433,Z1848,Z1848⟩,⟨Z2588,Z6726,Z2588,Z2588⟩⟩,⟨⟨(R u91 Z555 91),Z3496,(R (R Z7477 u16 16) u80 80),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4941,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5689 u120 120),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u101 Z2729 101),Z6872,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z739,Z3747,Z7757,Z739⟩,⟨(R u85 Z1481 85),Z5125,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u108 Z2261 108),(R Z5871 u120 120),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2874,Z6998,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3158,Z7144,(R u1 Z40 1)⟩,⟨Z1028,(R Z4176 u120 120),Z1028,Z1028⟩,⟨Z1654,Z5318,Z1654,Z1654⟩,⟨Z2430,(R (R Z6341 u16 16) u80 80),Z2430,Z2430⟩⟩,⟨⟨(R u8 Z310 8),Z3284,Z7343,(R u8 Z310 8)⟩,⟨(R u85 Z1178 85),Z4552,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z1864 108),Z5468,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2632,Z6746,Z2632,Z2632⟩⟩,⟨⟨Z618,Z3574,Z7509,Z618⟩,⟨Z1355,Z5066,Z1355,Z1355⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u120 120),(R Z5747 u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120)⟩,⟨Z2768,Z6905,Z2768,Z2768⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3799,Z7839,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1510,Z5146,Z1510,Z1510⟩,⟨(R u37 Z2278 37),Z6014,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2939 121),Z7033,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨Z87,Z3194,Z7182,Z87⟩,⟨(R u85 Z1077 85),Z4296,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1734,(R Z5369 u120 120),Z1734,Z1734⟩,⟨(R u108 (R u104 Z2478 104) 108),Z6518,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩⟩,⟨⟨(R u65 Z443 65),(R Z3316 u120 120),(R (R Z7424 u16 16) u80 80),(R u65 Z443 65)⟩,⟨(R u8 Z1204 8),Z4628,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1894 101),Z5493,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2656,(R (R Z6784 u16 16) u80 80),Z2656,Z2656⟩⟩,⟨⟨(R Z670 u69 69),Z3632,Z7646,(R Z670 u69 69)⟩,⟨(R u91 Z1388 91),(R Z5084 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2145 108),(R Z5784 u120 120),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2804,(R (R Z6932 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨Z914,Z3830,Z914,Z914⟩,⟨Z1532,Z5170,Z1532,Z1532⟩,⟨Z2336,Z6080,Z2336,Z2336⟩,⟨(R u57 Z2955 57),Z7054,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨Z139,Z3211,Z7228,Z139⟩,⟨Z1113,Z4392,Z1113,Z1113⟩,⟨Z1801,Z5403,Z1801,Z1801⟩,⟨Z2568,Z6672,Z2568,Z2568⟩⟩,⟨⟨Z504,Z3390,(R (R Z7444 u16 16) u80 80),Z504⟩,⟨Z1228,Z4700,Z1228,Z1228⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5557,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2677,Z6825,Z2677,Z2677⟩⟩,⟨⟨Z706,Z3666,Z7688,Z706⟩,⟨(R u91 Z1422 91),Z5101,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2198 108),Z5851,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2850,Z6956,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z941 27),Z3875,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1549,(R Z5187 u120 120),Z1549,Z1549⟩,⟨Z2369,Z6132,Z2369,Z2369⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7083,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3111 57),Z7128,(R u65 Z25 65)⟩,⟨Z1012,Z4116,Z1012,Z1012⟩,⟨(R u91 Z1598 91),Z5266,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2407,(R (R Z6312 u16 16) u80 80),Z2407,Z2407⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3272,(R (R Z7295 u16 16) u80 80),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1139,Z4504,Z1139,Z1139⟩,⟨(R u108 Z1852 108),(R Z5450 u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2592,Z6730,Z2592,Z2592⟩⟩,⟨⟨Z565,Z3512,(R (R Z7481 u16 16) u80 80),Z565⟩,⟨Z1329,Z4965,Z1329,Z1329⟩,⟨(R u101 Z1996 101),(R Z5698 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2738 101),Z6877,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z765,Z3754,Z7763,Z765⟩,⟨(R u85 Z1493 85),Z5132,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u108 Z2265 108),Z5958,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z2885 u40 40),Z7004,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3173,Z7161,(R u1 Z44 1)⟩,⟨Z1032,Z4204,Z1032,Z1032⟩,⟨(R Z1658 u80 80),Z5325,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2434,(R (R Z6346 u16 16) u80 80),Z2434,Z2434⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3293,Z7383,(R (R Z348 u69 69) u72 72)⟩,⟨Z1183,(R Z4576 u120 120),Z1183,Z1183⟩,⟨(R u37 Z1876 37),Z5472,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2644,Z6753,Z2644,Z2644⟩⟩,⟨⟨Z642,Z3589,Z7528,Z642⟩,⟨(R u27 Z1364 27),Z5070,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u121 Z2096 121),Z5751,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2776,Z6911,Z2776,Z2776⟩⟩,⟨⟨Z883,Z3814,Z7844,Z883⟩,⟨Z1514,(R Z5153 u120 120),Z1514,Z1514⟩,⟨(R u101 Z2307 101),Z6028,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2943 121),(R (R Z7038 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3199,(R (R Z7191 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4312,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1759,Z5377,Z1759,Z1759⟩,⟨(R u121 Z2519 121),Z6550,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z471,Z3339,(R (R Z7430 u16 16) u80 80),Z471⟩,⟨Z1210,Z4652,Z1210,Z1210⟩,⟨(R u101 Z1899 101),(R Z5499 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2660,(R (R Z6790 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z678,Z3639,Z7650,Z678⟩,⟨(R u91 Z1392 91),Z5088,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2155 108),Z5788,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2808,(R (R Z6937 u16 16) u80 80),Z2808,Z2808⟩⟩,⟨⟨Z924,Z3841,Z924,Z924⟩,⟨Z1536,Z5175,Z1536,Z1536⟩,⟨Z2345,Z6088,Z2345,Z2345⟩,⟨(R u121 Z2975 121),Z7064,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3239,Z7234,(R u8 Z160 8)⟩,⟨(R u85 Z1123 85),Z4416,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1815,Z5407,Z1815,Z1815⟩,⟨Z2574,Z6696,Z2574,Z2574⟩⟩,⟨⟨Z509,Z3433,(R (R Z7450 u16 16) u80 80),Z509⟩,⟨(R Z1248 u72 72),(R Z4716 u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1938 101),Z5575,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2687,Z6839,Z2687,Z2687⟩⟩,⟨⟨Z716,Z3710,Z7696,Z716⟩,⟨(R u91 Z1426 91),Z5107,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2211,Z5855,Z2211,Z2211⟩,⟨(R Z2855 u120 120),Z6976,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u91 Z967 91),Z3880,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1553,Z5191,Z1553,Z1553⟩,⟨Z2376,Z6166,Z2376,Z2376⟩,⟨Z3052,Z7089,Z3052,Z3052⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42318 ok42318)
