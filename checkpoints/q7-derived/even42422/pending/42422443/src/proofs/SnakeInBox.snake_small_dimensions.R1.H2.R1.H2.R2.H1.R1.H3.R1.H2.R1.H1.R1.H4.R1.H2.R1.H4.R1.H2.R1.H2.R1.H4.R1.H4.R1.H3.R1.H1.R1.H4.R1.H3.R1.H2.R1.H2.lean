import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s19438 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1144030866671910996) (lf 548869) (lf 548869)) (node (lf 16845856923) (lf 120953527566384) (lf 16845856923) (lf 16845856923)) (lf 59930162520101) (lf 9482770506747171569856)) (node (node (lf 5838725143) (lf 417840) (lf 5838725143) (lf 5838725143)) (lf 8412670172896167502018) (lf 128108474212521) (lf 3342667)) (node (node (lf 1318945) (lf 14764703792) (lf 1318945) (lf 1318945)) (lf 51132995624981) (lf 1007699) (lf 3219847)) (node (node (lf 16040452239) (lf 882783597659455502) (lf 16040452239) (lf 16040452239)) (lf 68725987057749) (lf 70926889607277) (lf 1116999921246863400))) (node (node (node (lf 4630618117) (lf 1117018065000661092) (lf 4630618117) (lf 4630618117)) (node (lf 2072733) (lf 1071978764487606352) (lf 2072733) (lf 2072733)) (lf 1892455) (lf 3522841)) (node (node (lf 1269787) (lf 107764152664132) (lf 1269787) (lf 1269787)) (lf 13490512069) (lf 68727060930661) (lf 3195229)) (node (node (lf 88521357631641) (lf 14764703824) (lf 88521357631641) (lf 88521357631641)) (lf 121510330671253) (lf 8389566549) (lf 878307490654584856)) (node (node (lf 1532083) (lf 990873288056274964) (lf 1532083) (lf 1532083)) (lf 9298167940976408625308) (lf 115457138711704186634747966) (lf 900827139937992756))) (node (node (node (lf 113261375774854) (lf 8855193845887406506012) (lf 113261375774854) (lf 113261375774854)) (lf 17114341567) (lf 1908841) (lf 3375413)) (node (node (lf 51129237069837) (lf 15570108428) (lf 51129237069837) (lf 51129237069837)) (lf 1925315) (lf 140203907735727) (lf 3359079)) (node (node (lf 1335331) (lf 84665616777228) (lf 1335331) (lf 1335331)) (lf 15101255833) (lf 991351) (lf 900827138327379996)) (node (node (lf 1515687) (lf 84669643489306) (lf 1515687) (lf 1515687)) (lf 9371954918370892693662) (lf 70927023808625) (lf 1080971125435793466))) (node (node (node (lf 1220629) (lf 9371846811632964010042) (lf 1220629) (lf 1220629)) (lf 12953526433) (lf 62129453998121) (lf 3522875)) (node (node (lf 1302559) (lf 87971265249306) (lf 1302559) (lf 1302559)) (lf 7449747535) (lf 62129722695761) (lf 3309935)) (node (node (lf 10920940892388331929636) (lf 990900775847247884) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1117015867253129368) (lf 16712114361) (lf 1080971123556745246)) (node (node (lf 8120639529) (lf 5369102372) (lf 8120639529) (lf 8120639529)) (lf 17248821469) (lf 116061638510497148659695712) (lf 1008916280780783688)))) (node (node (node (node (lf 548899) (lf 1080981571400237142) (lf 548899) (lf 548899)) (node (lf 1532085) (lf 8560181070686570725444) (lf 1532085) (lf 1532085)) (lf 57731139018789) (lf 3514795)) (node (node (lf 14429708439) (lf 13153894451) (lf 14429708439) (lf 14429708439)) (lf 1630279) (lf 136904835670185) (lf 3260753)) (node (node (lf 35736342749209) (lf 15972810800) (lf 35736342749209) (lf 35736342749209)) (lf 12544308438262509879316) (lf 2007251) (lf 3441021)) (node (node (lf 35737416622121) (lf 78072573984782) (lf 35737416622121) (lf 35737416622121)) (lf 68725718556701) (lf 141304224768221) (lf 900827139535339566))) (node (node (node (lf 10134610055) (lf 1117019164512288870) (lf 10134610055) (lf 10134610055)) (lf 4362592303) (lf 108203214782563847118798918) (lf 3326235)) (node (node (lf 102815008792731) (lf 130853897093228) (lf 102815008792731) (lf 102815008792731)) (lf 127556839325892) (lf 13429788193594314408012) (lf 3162463)) (node (node (lf 123705863954585) (lf 15972810832) (lf 123705863954585) (lf 123705863954585)) (lf 12618104422856248672278) (lf 7852433461) (lf 1026927927625547800)) (node (node (lf 11363716797751741530132) (lf 8560172037099036901396) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 69825498701855) (lf 141304358887615) (lf 1026927929504596020))) (node (node (node (lf 3288457229) (lf 8855301938875533361192) (lf 3288457229) (lf 3288457229)) (lf 17114325167) (lf 57731273498665) (lf 3506485)) (node (node (lf 51129237020685) (lf 87970459942926) (lf 51129237020685) (lf 51129237020685)) (lf 5436448837) (lf 9372026984762366017742) (lf 3539303)) (node (node (lf 10773348921001831055364) (lf 891800691847462924) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 16711950549) (lf 2040055) (lf 1035935127148740636)) (node (node (lf 1564823) (lf 87966299324448) (lf 1564823) (lf 1564823)) (lf 70925010329681) (lf 70927023743041) (lf 900827140743299136))) (node (node (node (lf 46732801187861) (lf 9371909869724328706120) (lf 46732801187861) (lf 46732801187861)) (lf 565315) (lf 136904835916005) (lf 3440961)) (node (node (lf 88521357615247) (lf 10737811488) (lf 88521357615247) (lf 88521357615247)) (lf 14966972615) (lf 62129722499121) (lf 3391859)) (node (node (lf 12349415590) (lf 140746078945292) (lf 12349415590) (lf 12349415590)) (lf 6241869851) (lf 2056315) (lf 878297596123529256)) (node (node (lf 12416622745) (lf 107759387836452) (lf 12416622745) (lf 12416622745)) (lf 1153045214564941984) (lf 141304358969537) (lf 1117002671837872200)))) (node (node (node (node (lf 1204359) (lf 1026943873429831776) (lf 1204359) (lf 1204359)) (node (lf 12953493661) (lf 1071964470836330564) (lf 12953493661) (lf 12953493661)) (lf 128108474425541) (lf 3260685)) (node (node (lf 10330428900450345598996) (lf 14764703795) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 7896134315035445444742) (lf 9150666052578913616040) (lf 3539285)) (node (node (lf 35736342732825) (lf 120959433146436) (lf 35736342732825) (lf 35736342732825)) (lf 121510330785989) (lf 1859795) (lf 3383707)) (node (node (lf 7583703087) (lf 7305604288900155785236) (lf 7583703087) (lf 7583703087)) (lf 123709890928797) (lf 17249050869) (lf 1026927929101942830))) (node (node (node (lf 13356032135) (lf 1135039060579942512) (lf 13356032135) (lf 13356032135)) (lf 4228341791) (lf 128108608643271) (lf 3227941)) (node (node (lf 981886983818403986) (lf 10737680396) (lf 981886983818403986) (lf 981886983818403986)) (lf 876611) (lf 62129856897071) (lf 3318163)) (node (node (lf 123708011454621) (lf 78072573444108) (lf 123708011454621) (lf 123708011454621)) (lf 14967038103) (lf 16712114357) (lf 1135014318682636312)) (node (node (lf 516153) (lf 1153002877057892372) (lf 516153) (lf 516153)) (lf 140202833862871) (lf 9445881521099733975230) (lf 1144021519816441908))) (node (node (node (lf 5436219407) (lf 8855401018067335692328) (lf 5436219407) (lf 5436219407)) (lf 11806208975238511067168) (lf 66527500754985) (lf 3424567)) (node (node (lf 88521223397525) (lf 120955809267726) (lf 88521223397525) (lf 88521223397525)) (lf 7315497029) (lf 1974385) (lf 3244397)) (node (node (lf 6912598055) (lf 107756703318028) (lf 6912598055) (lf 6912598055)) (lf 16711852185) (lf 2039929) (lf 1144021518205829148)) (node (node (lf 4362543157) (lf 8117450185926272122912) (lf 4362543157) (lf 4362543157)) (lf 12987084341976450695248) (lf 70926889590849) (lf 1026927930309902400))) (node (node (node (lf 7822122132367603810436) (lf 9372026963314640552008) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1630403) (lf 132506789404841) (lf 3227973)) (node (node (lf 122606352326799) (lf 393252) (lf 122606352326799) (lf 122606352326799)) (lf 14966972559) (lf 141303419363561) (lf 3375481)) (node (node (lf 15570763945) (lf 7231817309306648477710) (lf 15570763945) (lf 15570763945)) (lf 14832853203) (lf 8389615675) (lf 900827139132686376)) (node (node (lf 16711688377) (lf 107759387836464) (lf 16711688377) (lf 16711688377)) (lf 15504023779) (lf 141304224751857) (lf 1144024269602144328)))) (node (node (node (node (lf 1597603) (lf 1135030264486920288) (lf 1597603) (lf 1597603)) (node (lf 16980123805) (lf 1071965570347958342) (lf 16980123805) (lf 16980123805)) (lf 127558718603460) (lf 3408153)) (node (node (lf 10805780631) (lf 1112496870032703508) (lf 10805780631) (lf 10805780631)) (lf 44535120453701) (lf 8255283307) (lf 3473751)) (node (node (lf 4362346521) (lf 13288210502) (lf 4362346521) (lf 4362346521)) (lf 16443416773) (lf 8121131109) (lf 107215269134347)) (node (node (lf 7583834161) (lf 7305631310497920057364) (lf 7583834161) (lf 7583834161)) (lf 8265136760400524181660) (lf 2089087) (lf 1135014320159031342))) (node (node (node (lf 1171471) (lf 1144052856904466556) (lf 1171471) (lf 1171471)) (lf 8523341855) (lf 9076870068535266394310) (lf 3408169)) (node (node (lf 18143888236557) (lf 13288128524) (lf 18143888236557) (lf 18143888236557)) (lf 1794253) (lf 110620845065368920025317422) (lf 3514795)) (node (node (lf 8265006124671624773784) (lf 882786895388639244) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 16711868629) (lf 16443547861) (lf 878297595318222876)) (node (node (lf 319511) (lf 9445723839029763080212) (lf 319511) (lf 319511)) (lf 9371954918371161194702) (lf 70927023841401) (lf 963877535123947578))) (node (node (node (lf 5436219425) (lf 9298239969427482083368) (lf 5436219425) (lf 5436219425)) (lf 96718788228421268019740704) (lf 66527500738633) (lf 3359035)) (node (node (lf 14832345243) (lf 108861583835156) (lf 14832345243) (lf 14832345243)) (lf 7315496973) (lf 70926084202577) (lf 3211631)) (node (node (lf 15503581351) (lf 130849266073612) (lf 15503581351) (lf 15503581351)) (lf 16711753881) (lf 13872496543863466164280) (lf 954870333990141982)) (node (node (lf 4362543145) (lf 1044923081460154400) (lf 4362543145) (lf 4362543145)) (lf 123710025212065) (lf 70926621089889) (lf 1135014321366990912))) (node (node (node (lf 7822230220957885309060) (lf 1466380) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 55531042054213) (lf 132506789388489) (lf 3195211)) (node (node (lf 8191210140627843104918) (lf 15570108452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7584096337) (lf 140753663541480) (lf 3473785)) (node (node (lf 26941189316623) (lf 78070694674446) (lf 26941189316623) (lf 26941189316623)) (lf 14967070875) (lf 16980598971) (lf 1026927928699289640)) (node (node (lf 1531963) (lf 120952453726256) (lf 1531963) (lf 1531963)) (lf 59930430972003) (lf 141303956119745) (lf 1035944475614822484))))) (node (node (node (node (node (lf 286731) (lf 1008923977362178134) (lf 286731) (lf 286731)) (node (lf 12953542837) (lf 1071984262045827120) (lf 12953542837) (lf 12953542837)) (lf 55531981545509) (lf 9482770506746634698944)) (node (node (lf 10671562903) (lf 1466416) (lf 10671562903) (lf 10671562903)) (lf 7822338331541218279556) (lf 136905372803273) (lf 3178833)) (node (node (lf 18144022470681) (lf 14898937904) (lf 18144022470681) (lf 18144022470681)) (lf 51132995510293) (lf 111830139851395718072385586) (lf 3375485)) (node (node (lf 131403384938639) (lf 8117450176030667472910) (lf 131403384938639) (lf 131403384938639)) (lf 53332555767837) (lf 70926889558109) (lf 1135014319756378152))) (node (node (node (lf 4630814725) (lf 1135032463510175844) (lf 4630814725) (lf 4630814725)) (node (lf 1135012671697354908) (lf 1153043558988234832) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 57731273482279) (lf 3162395)) (node (node (lf 32437673631771) (lf 135802840023108) (lf 32437673631771) (lf 32437673631771)) (lf 128106595147973) (lf 68726792429645) (lf 3277149)) (node (node (lf 106113677910173) (lf 14898937936) (lf 106113677910173) (lf 106113677910173)) (lf 9003002017000365523092) (lf 8389566517) (lf 900827138058944536)) (node (node (lf 1466531) (lf 990873288056373268) (lf 1466531) (lf 1466531)) (lf 1826911) (lf 115457138711704186634616894) (lf 954870335466537012))) (node (node (node (lf 113261375897743) (lf 9371846795140289593372) (lf 113261375897743) (lf 113261375897743)) (lf 12819325087) (lf 62129454243941) (lf 3391797)) (node (node (lf 18143888187405) (lf 884748) (lf 18143888187405) (lf 18143888187405)) (lf 1925339) (lf 140203773485231) (lf 3408231)) (node (node (lf 6644080675) (lf 882790193923571724) (lf 6644080675) (lf 6644080675)) (lf 16711868617) (lf 1040503) (lf 954870333855924252)) (node (node (lf 1515671) (lf 8117450182627737239578) (lf 1515671) (lf 1515671)) (lf 1843297) (lf 70927023808609) (lf 1116999922454822970))) (node (node (node (lf 29139004497941) (lf 9371846814931498893376) (lf 29139004497941) (lf 29139004497941)) (lf 17248559265) (lf 66527500509225) (lf 3350935)) (node (node (lf 52231030431771) (lf 10335158298) (lf 52231030431771) (lf 52231030431771)) (lf 6375989319) (lf 62129722695729) (lf 3441009)) (node (node (lf 10920940896786378440740) (lf 120952453726220) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 1117015867118911640) (lf 17249018089) (lf 1116999920575774750)) (node (node (lf 8120639513) (lf 7248150564) (lf 8120639513) (lf 8120639513)) (lf 15101304993) (lf 141304359002353) (lf 1026930679290298440)))) (node (node (node (node (lf 1106053) (lf 1117010368419266646) (lf 1106053) (lf 1106053)) (node (lf 1532061) (lf 891820485607211076) (lf 1532061) (lf 1532061)) (lf 59930162274341) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 13288128563) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 56630151028807) (lf 9150666052579048063144) (lf 3375445)) (node (node (lf 53328528793625) (lf 17180917808) (lf 53328528793625) (lf 53328528793625)) (lf 12544308434414017740820) (lf 2007219) (lf 3506557)) (node (node (lf 3288719401) (lf 1071934784022380558) (lf 3288719401) (lf 3288719401)) (lf 105180088500219139439820828) (lf 17249050875) (lf 954870335063883822))) (node (node (node (lf 11208351879) (lf 1135033563021803622) (lf 11208351879) (lf 11208351879)) (lf 4362592287) (lf 108203214782563847118798886) (lf 3490077)) (node (node (lf 837756402579759250) (lf 9529573388) (lf 837756402579759250) (lf 837756402579759250)) (lf 630851) (lf 13429788193594314358860) (lf 3211615)) (node (node (lf 123708011454623) (lf 17180917840) (lf 123708011454623) (lf 123708011454623)) (lf 12618104419007622332438) (lf 16980582645) (lf 1035935126880305176)) (node (node (lf 93091568007182266614972436) (lf 882786898073387028) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 69825364418591) (lf 140204578824415) (lf 1080971125033140276))) (node (node (node (lf 5435940877) (lf 8855337967672552390696) (lf 5435940877) (lf 5435940877)) (lf 17114325151) (lf 66528037642343) (lf 3522869)) (node (node (lf 10477894764999764770828) (lf 9529851918) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 6241787981) (lf 8855513644349823500462) (lf 3211625)) (node (node (lf 1368103) (lf 87966299193356) (lf 1368103) (lf 1368103)) (lf 15101239449) (lf 2089207) (lf 1080971123422527516)) (node (node (lf 2023615) (lf 990879885126139936) (lf 2023615) (lf 2023615)) (lf 70925010329633) (lf 70927023611969) (lf 954870336271843392))) (node (node (node (lf 117110136316053) (lf 9371954905720602493000) (lf 117110136316053) (lf 117110136316053)) (lf 581699) (lf 128108608659657) (lf 3506497)) (node (node (lf 122606352326811) (lf 107762877497376) (lf 122606352326811) (lf 122606352326811)) (lf 16040714439) (lf 70926084153393) (lf 3424627)) (node (node (lf 127555698237606) (lf 130849266565132) (lf 127555698237606) (lf 127555698237606)) (lf 6376087635) (lf 8523849851) (lf 878300894658461736)) (node (node (lf 16711622837) (lf 891820483057057840) (lf 16711622837) (lf 16711622837)) (lf 6913040483) (lf 141304358904033) (lf 1135017070347386952)))) (node (node (node (node (lf 1335431) (lf 1035951072684589152) (lf 1335431) (lf 1335431)) (node (lf 16980123829) (lf 8560289157077627813956) (lf 16980123829) (lf 16980123829)) (lf 134705812644037) (lf 3293453)) (node (node (lf 1261038683667218452) (lf 1466476) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 8486430125394151096454) (lf 1925227) (lf 3359063)) (node (node (lf 53328528777241) (lf 122058944790596) (lf 53328528777241) (lf 53328528777241)) (lf 14832804037) (lf 9224480056518695862450) (lf 3441023)) (node (node (lf 4362477609) (lf 8117261028144852451348) (lf 4362477609) (lf 4362477609)) (lf 139103322218653) (lf 17249050845) (lf 1035935128356700206))) (node (node (node (lf 106507) (lf 1144046259834699888) (lf 106507) (lf 106507)) (lf 8523341883) (lf 131407277777095) (lf 3309861)) (node (node (lf 981886983952621714) (lf 294924) (lf 981886983952621714) (lf 981886983952621714)) (lf 99740291233317385855844362) (lf 69826572574767) (lf 3342687)) (node (node (lf 123708011454617) (lf 693635708220506124) (lf 123708011454617) (lf 123708011454617)) (lf 14430036119) (lf 16980549861) (lf 1144021517937393688)) (node (node (lf 466983) (lf 8191345242015231868948) (lf 466983) (lf 466983)) (lf 123710025162911) (lf 9445881518900173848766) (lf 878307492936286266))) (node (node (node (lf 3288604685) (lf 8855446054063609479208) (lf 3288604685) (lf 3288604685)) (lf 11806492703664705568816) (lf 57731273269289) (lf 3473719)) (node (node (lf 10805813403) (lf 9530343438) (lf 10805813403) (lf 10805813403)) (lf 5167947789) (lf 62129856946281) (lf 3309933)) (node (node (lf 11745435815) (lf 5369102348) (lf 11745435815) (lf 11745435815)) (lf 16711950537) (lf 13872528070710259515496) (lf 878294296917508126)) (node (node (lf 3825639465) (lf 882793495143153696) (lf 3825639465) (lf 3825639465)) (lf 12987084341976450695200) (lf 70926889525345) (lf 1035935129564659776))) (node (node (node (lf 7822230220957885309074) (lf 9372081006510169096264) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1728707) (lf 136904835915945) (lf 3342661)) (node (node (lf 122606218076303) (lf 13153894436) (lf 122606218076303) (lf 122606218076303)) (lf 16040714383) (lf 140753663541480) (lf 3408249)) (node (node (lf 1532079) (lf 8560009904213916385294) (lf 1532079) (lf 1532079)) (lf 16846135515) (lf 8523833403) (lf 954870334661230632)) (node (node (lf 12416524441) (lf 1071964470836232240) (lf 12416524441) (lf 12416524441)) (lf 15504007331) (lf 141304224751809) (lf 963886881576763476)))) (node (node (node (node (lf 873787397950718084) (lf 1144037463741677664) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1482909) (lf 8781650087062056714310) (lf 1482909) (lf 1482909)) (lf 1099005867797004484) (lf 3424537)) (node (node (lf 10805780629) (lf 882803943590625306) (lf 10805780629) (lf 10805780629)) (lf 57729259987013) (lf 1958123) (lf 3490135)) (node (node (lf 6509830169) (lf 120959567364166) (lf 6509830169) (lf 6509830169)) (lf 14295802005) (lf 8121131093) (lf 878287699444989976)) (node (node (lf 434227) (lf 720657309608706068) (lf 434227) (lf 434227)) (lf 9298167940976811344028) (lf 70927023726687) (lf 1144021519413788718))) (node (node (node (lf 3154370575) (lf 8855193843688383250456) (lf 3154370575) (lf 3154370575)) (lf 12953575611) (lf 9076870068535266394278) (lf 3424553)) (node (node (lf 51129505521691) (lf 655372) (lf 51129505521691) (lf 51129505521691)) (lf 1695939) (lf 110621361578709332567638062) (lf 3228003)) (node (node (lf 1008911880453079196) (lf 990873288056143884) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 14430150809) (lf 16443547829) (lf 878300893853155356)) (node (node (lf 93696104730989123072213014) (lf 1044916484659019796) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8265145767599913156766) (lf 70927023841393) (lf 1008913531397734458))) (node (node (node (lf 1812111379) (lf 9150422825756193669166) (lf 1812111379) (lf 1812111379)) (lf 11806492703664302850080) (lf 66527500738601) (lf 3391803)) (node (node (lf 10805813397) (lf 9932767252) (lf 10805813397) (lf 10805813397)) (lf 14832738501) (lf 70926084202545) (lf 3244399)) (node (node (lf 8486285992611741450374) (lf 107757508788236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1117015867253227720) (lf 13872528070710259417144) (lf 1008913529518686238)) (node (node (lf 4362543129) (lf 9445777888822361391136) (lf 4362543129) (lf 4362543129)) (lf 17248821471) (lf 70926621089857) (lf 1144021520621748288))) (node (node (node (lf 1237015) (lf 974860) (lf 1237015) (lf 1237015)) (lf 97926681079912863791333380) (lf 132506789388457) (lf 3244363)) (node (node (lf 8191210140627843104910) (lf 13153894448) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 101553901350691461298487368) (lf 17181843688) (lf 3506553)) (node (node (lf 61026184060967) (lf 1044913185855242254) (lf 61026184060967) (lf 61026184060967)) (lf 16846119067) (lf 17114816699) (lf 1035935127954047016)) (node (node (lf 1414197357364863026) (lf 127550328799280) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 57731139264581) (lf 141303419248833) (lf 1080980471888609364))))) (node (node (node (node (node (lf 286739) (lf 1026938375871692886) (lf 286739) (lf 286739)) (node (lf 1581243) (lf 130849266565168) (lf 1581243) (lf 1581243)) (lf 59930430971973) (lf 9482770504547611443392)) (node (node (lf 10268893319) (lf 974896) (lf 10268893319) (lf 10268893319)) (lf 8412670170696942895236) (lf 136905372803241) (lf 3211601)) (node (node (lf 2214846493) (lf 15570108464) (lf 2214846493) (lf 2214846493)) (lf 64327672045589) (lf 2056437) (lf 3391869)) (node (node (lf 131404458745999) (lf 8560172033800502018062) (lf 131404458745999) (lf 131404458745999)) (lf 68725987057693) (lf 70926889492573) (lf 1144021519011135528))) (node (node (node (lf 13221666949) (lf 1144039662764933220) (lf 13221666949) (lf 13221666949)) (node (lf 1564735) (lf 130849266565200) (lf 1564735) (lf 1564735)) (lf 61029942616135) (lf 3195163)) (node (node (lf 85232590831888008332066826) (lf 1112516664463523908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 15638012103) (lf 13429788193594314408036) (lf 3293533)) (node (node (lf 123705863954589) (lf 15570108496) (lf 123705863954589) (lf 123705863954589)) (lf 1761367) (lf 7852564565) (lf 954870333587488792)) (node (node (lf 1482805) (lf 7305793440084505690132) (lf 1482805) (lf 1482805)) (lf 69825498701911) (lf 141304358985967) (lf 963877534721294388))) (node (node (node (lf 927837191354310790) (lf 8855193846986918133790) (lf 927837191354310790) (lf 927837191354310790)) (lf 17114325179) (lf 66527500755045) (lf 3424565)) (node (node (lf 51129505521685) (lf 15972810764) (lf 51129505521685) (lf 51129505521685)) (lf 1053962173398220994) (lf 140203773452463) (lf 3424615)) (node (node (lf 1859747) (lf 990876586591076364) (lf 1859747) (lf 1859747)) (lf 16711868569) (lf 974951) (lf 1008913529384468508)) (node (node (lf 1466535) (lf 8117459189826991996954) (lf 1466535) (lf 1466535)) (lf 53332690051153) (lf 70927023808577) (lf 1135014320964337722))) (node (node (node (lf 46731190542357) (lf 8855446067257749012544) (lf 46731190542357) (lf 46731190542357)) (lf 141300197695649) (lf 108807456308923179341512744) (lf 3375425)) (node (node (lf 86441664369572614550798358) (lf 10335420442) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7449731143) (lf 70926084186193) (lf 3482023)) (node (node (lf 10920940896786848227366) (lf 7248412684) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 1794139) (lf 17249018041) (lf 1135014319085289502)) (node (node (lf 12953526453) (lf 990899676335603748) (lf 12953526453) (lf 12953526453)) (lf 141302345474209) (lf 141304359002337) (lf 1035937878545055816)))) (node (node (node (node (lf 1204357) (lf 1135024766928781398) (lf 1204357) (lf 1204357)) (node (lf 2072763) (lf 1044942872669454404) (lf 2072763) (lf 2072763)) (lf 107598678076773038304280612) (lf 3383707)) (node (node (lf 10330428900450345598996) (lf 1466448) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 56630687899719) (lf 9150634525732254580904) (lf 3391829)) (node (node (lf 4362346527) (lf 108864805060676) (lf 4362346527) (lf 4362346527)) (lf 14832804051) (lf 2056419) (lf 3539325)) (node (node (lf 62125695688745) (lf 5903651739295679725588) (lf 62125695688745) (lf 62125695688745)) (lf 105181121531399715726917660) (lf 16980599005) (lf 963877534318641198))) (node (node (node (lf 13355835527) (lf 1144040762276560998) (lf 13355835527) (lf 13355835527)) (lf 8523358271) (lf 108203214755541699262988326) (lf 3359007)) (node (node (lf 981871590655615122) (lf 9932275724) (lf 981871590655615122) (lf 981871590655615122)) (lf 876621) (lf 1957999) (lf 3277151)) (node (node (lf 106113677893785) (lf 140752387571806) (lf 106113677893785) (lf 106113677893785)) (lf 12618104422856248573974) (lf 16712114405) (lf 1080971123154092056)) (node (node (lf 16443154581) (lf 8117459186528457113620) (lf 16443154581) (lf 16443154581)) (lf 105784551419033653416149022) (lf 9445881521099734106334) (lf 1116999922052169780))) (node (node (node (lf 3288604687) (lf 9371846801737359360040) (lf 3288604687) (lf 3288604687)) (lf 1581121) (lf 62129454243881) (lf 3359031)) (node (node (lf 10478164982626875818004) (lf 108861181181966) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 7315529805) (lf 9372026984762365821102) (lf 3178861)) (node (node (lf 3154452519) (lf 990879885126008844) (lf 3154452519) (lf 3154452519)) (lf 16711852233) (lf 2023655) (lf 1116999920441557020)) (node (node (lf 9076653869361316282518) (lf 1044923081459892256) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 70925010313297) (lf 70926889590897) (lf 963877535526600768))) (node (node (node (lf 117110136348821) (lf 9371972920119112007752) (lf 117110136348821) (lf 117110136348821)) (lf 811075) (lf 136905372803303) (lf 3522881)) (node (node (lf 88521357582479) (lf 10738073632) (lf 88521357582479) (lf 88521357582479)) (lf 13893165199) (lf 70926083956785) (lf 3539315)) (node (node (lf 15570641062) (lf 7231790287708884205582) (lf 15570641062) (lf 15570641062)) (lf 6376087579) (lf 8389615723) (lf 878304193193394216)) (node (node (lf 12953526441) (lf 107757508788272) (lf 12953526441) (lf 12953526441)) (lf 7181475939) (lf 141304358904001) (lf 1144024264971190283)))) (node (node (node (node (lf 1597575) (lf 1080987068958376032) (lf 1597575) (lf 1597575)) (node (lf 1581213) (lf 1044942872938086468) (lf 1581213) (lf 1581213)) (lf 1099005867797004484) (lf 3326221)) (node (node (lf 1261038684137005078) (lf 135802839924748) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 8486466157489704943750) (lf 7449976939) (lf 3408215)) (node (node (lf 4362346525) (lf 127556503011396) (lf 4362346525) (lf 4362346525)) (lf 16443482325) (lf 2007157) (lf 3539327)) (node (node (lf 62126769446953) (lf 8559982885914686996500) (lf 62126769446953) (lf 62126769446953)) (lf 139103053717661) (lf 16980549853) (lf 1080971124630487086))) (node (node (node (lf 221195) (lf 1135043458626453624) (lf 221195) (lf 221195)) (lf 4228243487) (lf 131407277777063) (lf 3326245)) (node (node (lf 1286173) (lf 393228) (lf 1286173) (lf 1286173)) (lf 1695949) (lf 69826438291503) (lf 3440993)) (node (node (lf 864779649745649816) (lf 720657306387382284) (lf 864779649745649816) (lf 864779649745649816)) (lf 9076798001593970114710) (lf 16980549845) (lf 878288799225069596)) (node (node (lf 466967) (lf 8560280123490093989908) (lf 466967) (lf 466967)) (lf 140202833862815) (lf 9408965512754617893054) (lf 900827140340645946))) (node (node (node (lf 5436088333) (lf 8855464068462118993960) (lf 5436088333) (lf 5436088333)) (lf 11806492703664705568800) (lf 66528037642341) (lf 3506487)) (node (node (lf 121506840682651) (lf 9932505108) (lf 121506840682651) (lf 121506840682651)) (lf 7315628109) (lf 62129856946257) (lf 3342701)) (node (node (lf 15503532199) (lf 120952453464076) (lf 15503532199) (lf 15503532199)) (lf 15101141145) (lf 113643749955258445950943288) (lf 878297595452440606)) (node (node (lf 3825639449) (lf 8117459193125526880288) (lf 3825639449) (lf 3825639449)) (lf 12987084341976450596896) (lf 70926889525313) (lf 1080971125838446656))) (node (node (node (lf 7822230218758660702340) (lf 9150621006130030886998) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1859779) (lf 128108608430249) (lf 3227975)) (node (node (lf 122606218043535) (lf 13288128548) (lf 122606218043535) (lf 122606218043535)) (lf 6510223433) (lf 16175186152) (lf 3424633)) (node (node (lf 128655344124066) (lf 882783596853886990) (lf 128655344124066) (lf 128655344124066)) (lf 14832853147) (lf 17114833147) (lf 963877533915988008)) (node (node (lf 16711622825) (lf 999907975236206640) (lf 16711622825) (lf 16711622825)) (lf 8634112179769926238370) (lf 141303956250849) (lf 1008922877850550356)))) (node (node (node (node (lf 1409392645) (lf 1035953271707844708) (lf 1409392645) (lf 1409392645)) (node (lf 2072757) (lf 999920069864292432) (lf 2072757) (lf 2072757)) (lf 134155788370116) (lf 3473689)) (node (node (lf 12416458905) (lf 107760126033956) (lf 12416458905) (lf 12416458905)) (lf 57729796874311) (lf 1925347) (lf 3539287)) (node (node (lf 53330676293657) (lf 122059079008326) (lf 53330676293657) (lf 53330676293657)) (lf 16443416725) (lf 8121131061) (lf 878294296514854936)) (node (node (lf 483379) (lf 8117288049742616723476) (lf 483379) (lf 483379)) (lf 9298167940976811278492) (lf 70927023726655) (lf 878304193998700596))) (node (node (node (lf 95668115988614) (lf 9371846792941266337816) (lf 95668115988614) (lf 95668115988614)) (lf 12953575599) (lf 9076843046387410583718) (lf 3457321)) (node (node (lf 15944730714125) (lf 14764703756) (lf 15944730714125) (lf 15944730714125)) (lf 1794255) (lf 140203907735783) (lf 3457381)) (node (node (lf 1008911880453079192) (lf 1044916484389896204) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 15101255881) (lf 16443416757) (lf 878304192388087836)) (node (node (lf 1515699) (lf 7305631313796454940698) (lf 1515699) (lf 1515699)) (lf 9371954918371161194654) (lf 70927023841377) (lf 1026927929907249210))) (node (node (node (lf 10403094675) (lf 9371846805035894243374) (lf 10403094675) (lf 10403094675)) (lf 12953575585) (lf 57731139051561) (lf 3440955)) (node (node (lf 121506840682645) (lf 120956211920916) (lf 121506840682645) (lf 121506840682645)) (lf 5436465223) (lf 62129856716849) (lf 3260783)) (node (node (lf 1384489) (lf 990899676335603724) (lf 1384489) (lf 1384489)) (lf 1008923978503880856) (lf 17249018101) (lf 1026927928028200990)) (node (node (lf 8120705081) (lf 1071944679627259936) (lf 8120705081) (lf 8120705081)) (lf 15101321377) (lf 70926620958785) (lf 954873085252239432))) (node (node (node (lf 2080579607) (lf 2023436) (lf 2080579607) (lf 2080579607)) (lf 125907840344261) (lf 136904835899593) (lf 3260747)) (node (node (lf 8191210140627843072142) (lf 13288128560) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 5839167571) (lf 958563) (lf 3539321)) (node (node (lf 11745419407) (lf 78072573722638) (lf 11745419407) (lf 11745419407)) (lf 1810525) (lf 9372081034554964132026) (lf 1080956277062393896)) (node (node (lf 11585104751532957909018) (lf 7248412720) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 57731139264549) (lf 9482770506747171700960) (lf 1117009268907638868))))) (node (node (node (node (node (lf 548883) (lf 1035945575126450262) (lf 548883) (lf 548883)) (node (lf 12953542813) (lf 8117459212916736180292) (lf 12953542813) (lf 12953542813)) (lf 59930430971941) (lf 9482761497348356702400)) (node (node (lf 14429659287) (lf 2023472) (lf 14429659287) (lf 14429659287)) (lf 8412670172895966150788) (lf 132506789159081) (lf 3244369)) (node (node (lf 35736342749213) (lf 884784) (lf 35736342749213) (lf 35736342749213)) (lf 12544308438262509879364) (lf 2007267) (lf 3416479)) (node (node (lf 1071961176664227982) (lf 1044913185855504398) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 68725718556749) (lf 14020102025499227619420) (lf 878307492130979886))) (node (node (node (lf 1105927) (lf 1080990367493259366) (lf 1105927) (lf 1105927)) (lf 4362592315) (lf 61029808365639) (lf 3277083)) (node (node (lf 85232590957988797898440714) (lf 135802840252484) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 15638012101) (lf 13429734148749317144652) (lf 3342685)) (node (node (lf 106113677910169) (lf 884816) (lf 106113677910169) (lf 106113677910169)) (lf 52232641470535) (lf 7852564533) (lf 1008913529116033048)) (node (node (lf 11363716797751741530148) (lf 8117450179329202356244) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 53332690001951) (lf 141304358887647) (lf 1008913530995081268))) (node (node (node (lf 2214715405) (lf 9371846796239801221150) (lf 2214715405) (lf 2214715405)) (lf 12819226783) (lf 57731273498697) (lf 3473717)) (node (node (lf 51129505521677) (lf 17180917772) (lf 51129505521677) (lf 51129505521677)) (lf 1679437) (lf 140203773255855) (lf 3457383)) (node (node (lf 55528894308389) (lf 882793492458504204) (lf 55528894308389) (lf 55528894308389)) (lf 15101239497) (lf 974935) (lf 1026927927893983260)) (node (node (lf 1564839) (lf 882793492458536992) (lf 1564839) (lf 1564839)) (lf 70925010329693) (lf 70927023743073) (lf 1144021520219095098))) (node (node (node (lf 46732801155093) (lf 9371900862525073948744) (lf 46732801155093) (lf 46732801155093)) (lf 1153027620231119008) (lf 132506789404901) (lf 3408193)) (node (node (lf 86441664369572614550765582) (lf 120956614574106) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7449862223) (lf 70926084186161) (lf 3359091)) (node (node (lf 10920940896786848227364) (lf 130849266335756) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 6376104027) (lf 9445854497302812360888) (lf 1144021518340046878)) (node (node (lf 12416622761) (lf 999906875724562468) (lf 12416622761) (lf 12416622761)) (lf 17248821409) (lf 141304358969585) (lf 1080973874818842696)))) (node (node (node (node (lf 1597573) (lf 1144031966183538774) (lf 1597573) (lf 1597573)) (node (lf 1581237) (lf 107759387934788) (lf 1581237) (lf 1581237)) (lf 107598678058756990325784612) (lf 3178765)) (node (node (lf 1261025489527685140) (lf 2023504) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 98530627489893313900199942) (lf 9150666052579047833768) (lf 3490133)) (node (node (lf 53330676293663) (lf 13153992772) (lf 53330676293663) (lf 53330676293663)) (lf 14295916741) (lf 2056403) (lf 3359103)) (node (node (lf 4362477615) (lf 7231817312605183361044) (lf 4362477615) (lf 4362477615)) (lf 139103322218709) (lf 141304224719069) (lf 1008913530592428078))) (node (node (node (lf 13355901063) (lf 1117024662070427760) (lf 13355901063) (lf 13355901063)) (lf 4228341807) (lf 108203214782563847118569510) (lf 3490079)) (node (node (lf 981886983952629915) (lf 10334978060) (lf 981886983952629915) (lf 981886983952629915)) (lf 876623) (lf 69826572574823) (lf 3293535)) (node (node (lf 123705863938201) (lf 882783596853706764) (lf 123705863938201) (lf 123705863938201)) (lf 14967038151) (lf 16712114389) (lf 1116999920173121560)) (node (node (lf 1098979476296319124) (lf 990873288056635412) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 105785658228184424664121374) (lf 9445881521099734106302) (lf 1135014320561684532))) (node (node (node (lf 5436088335) (lf 8855392010868080934952) (lf 5436088335) (lf 5436088335)) (lf 70922862469153) (lf 66527500755017) (lf 3408183)) (node (node (lf 10478164982626875817996) (lf 9530114062) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 5436448781) (lf 9372022478413690945710) (lf 3195245)) (node (node (lf 6912548903) (lf 107756703219724) (lf 6912548903) (lf 6912548903)) (lf 14295834777) (lf 2023639) (lf 1135014318951071772)) (node (node (lf 1515577) (lf 87968178372640) (lf 1515577) (lf 1515577)) (lf 70925010313249) (lf 70926889590881) (lf 1008913531800387648))) (node (node (node (lf 6641530511650192507012) (lf 9371981927318366765128) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1614019) (lf 132506789404873) (lf 3547567)) (node (node (lf 105014166282383) (lf 120957017227296) (lf 105014166282383) (lf 105014166282383)) (lf 16040845519) (lf 111225898279995991730552880) (lf 3252619)) (node (node (lf 127555698237606) (lf 693632411162066958) (lf 127555698237606) (lf 127555698237606)) (lf 14967087323) (lf 8389615707) (lf 878307491728326696)) (node (node (lf 12953526425) (lf 1044942872669356080) (lf 12953526425) (lf 12953526425)) (lf 106993846205060452603936802) (lf 141304358772929) (lf 1144024264971190339)))) (node (node (node (node (lf 1597587) (lf 1117015865977405536) (lf 1597587) (lf 1597587)) (node (lf 2072769) (lf 999907975236288582) (lf 2072769) (lf 2072769)) (lf 134155989721314) (lf 3375385)) (node (node (lf 1261038684137005076) (lf 882803943187972116) (lf 1261038684137005076) (lf 1261038684137005076)) (lf 1646665) (lf 7315742819) (lf 3424599)) (node (node (lf 6509830173) (lf 13154222148) (lf 6509830173) (lf 6509830173)) (lf 14832803989) (lf 8389599349) (lf 3178881)) (node (node (lf 7583703081) (lf 7231844334202947633172) (lf 7583703081) (lf 7583703081)) (lf 9298167940976811344076) (lf 1153060609606975708) (lf 1116999921649516590))) (node (node (node (lf 9887797112474035109892) (lf 1144050657881211000) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 8523341871) (lf 131407143297191) (lf 3375401)) (node (node (lf 18143888236565) (lf 13153894412) (lf 18143888236565) (lf 18143888236565)) (lf 1679555) (lf 110621361578709332567834702) (lf 3490145)) (node (node (lf 1008894837821505688) (lf 81367081844748) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 15101255893) (lf 16980549813) (lf 878294296783290396)) (node (node (lf 516135) (lf 990873289130475540) (lf 516135) (lf 516135)) (lf 140202699579551) (lf 2105473) (lf 954870335869190202))) (node (node (node (lf 5436219405) (lf 8855473075661373751336) (lf 5436219405) (lf 5436219405)) (lf 11806492703664705503264) (lf 62129454227497) (lf 3522871)) (node (node (lf 10537361557) (lf 107762072190996) (lf 10537361557) (lf 10537361557)) (lf 6241755149) (lf 62129856946225) (lf 3162479)) (node (node (lf 15503515811) (lf 7248150540) (lf 15503515811) (lf 15503515811)) (lf 16711950489) (lf 13872528070710259515448) (lf 878307491057238046)) (node (node (lf 8120639541) (lf 990879885126402080) (lf 8120639541) (lf 8120639541)) (lf 12987084341976316379168) (lf 70926889394241) (lf 1116999922857476160))) (node (node (node (lf 7822230220957683957892) (lf 417804) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1613893) (lf 136905372803301) (lf 3162443)) (node (node (lf 8191075032088930599054) (lf 655396) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7583965257) (lf 17181843694) (lf 3449251)) (node (node (lf 1433647) (lf 882783596853985294) (lf 1433647) (lf 1433647)) (lf 16846151899) (lf 16980599003) (lf 1008913530189774888)) (node (node (lf 16711622809) (lf 108858899480624) (lf 16711622809) (lf 16711622809)) (lf 1876069) (lf 141303956250817) (lf 1026937276360065108)))) (node (node (node (node (lf 2483134469) (lf 1080989267981631588) (lf 2483134469) (lf 2483134469)) (node (lf 16980025501) (lf 1153042459476590672) (lf 16980025501) (lf 16980025501)) (lf 134155989721284) (lf 3490073)) (node (node (lf 828750302635278484) (lf 135802839924784) (lf 828750302635278484) (lf 828750302635278484)) (lf 57729796874309) (lf 2056427) (lf 3178845)) (node (node (lf 6510092321) (lf 127556637229126) (lf 6510092321) (lf 6510092321)) (lf 134705007206597) (lf 8389566565) (lf 878300893584719896)) (node (node (lf 1482931) (lf 882786895388770324) (lf 1482931) (lf 1482931)) (lf 9298154428528259072156) (lf 70927023595583) (lf 878307492533633076))) (node (node (node (lf 113260302033030) (lf 8412471988117571960860) (lf 113260302033030) (lf 113260302033030)) (lf 12953575583) (lf 9076870067985174806694) (lf 3522857)) (node (node (lf 51129237069845) (lf 14898937868) (lf 51129237069845) (lf 51129237069845)) (lf 1794243) (lf 132507192058031) (lf 3539301)) (node (node (lf 1008911880453062808) (lf 720660604922314764) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 16711950551) (lf 9298276040562678857908) (lf 878307490923020316)) (node (node (lf 1564857) (lf 8117288053041151606810) (lf 1564857) (lf 1564857)) (lf 9371954918371161129118) (lf 70927023841345) (lf 1035935129162006586))) (node (node (node (lf 10403111059) (lf 9371846808334429126708) (lf 10403111059) (lf 10403111059)) (lf 141300197744801) (lf 66528037642281) (lf 3506491)) (node (node (lf 14832378013) (lf 127553281785876) (lf 14832378013) (lf 14832378013)) (lf 6376005711) (lf 70926084186217) (lf 3285391)) (node (node (lf 57727649128485) (lf 1044942872669356044) (lf 57727649128485) (lf 57727649128485)) (lf 1117010369560772760) (lf 16712114409) (lf 1035935127282958366)) (node (node (lf 3825541145) (lf 107756703318052) (lf 3825541145) (lf 3825541145)) (lf 141302345490593) (lf 70926084087873) (lf 963880284506996808))) (node (node (node (lf 5838675991) (lf 12013797408) (lf 5838675991) (lf 5838675991)) (lf 125908377215173) (lf 136904835899561) (lf 3293515)) (node (node (lf 8191210140077751713934) (lf 655408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1744981) (lf 958547) (lf 3187075)) (node (node (lf 12819226767) (lf 1071934784022118414) (lf 12819226767) (lf 12819226767)) (lf 68725987057755) (lf 2072701) (lf 1080971124227833896)) (node (node (lf 1532059) (lf 130849266335792) (lf 1532059) (lf 1532059)) (lf 59930162520133) (lf 9482770506747171700928) (lf 1135023667417153620))))))
set_option maxRecDepth 524288 in
private def p19438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2862369c0330da5021e2a780868ddb007455146eb8a3a29e21efc2ef07bd1ba62a38a968c3f151451a432f817a187a174c2e9065d1b9e2a28a26885b1514216442f8a8a10ba214c545085110ae2a2842a84f709a413d43298a8e0ca2372c5471461155e2a085568ab715042ad45558a8215522acc5410ab10cae2a3832a8b47150c2d145a18a861682053c035014d029601a80a4834f066c0d341ab833606aa147c26b051d1ae61138a28806f00cc01b467d8cfa285a079c2f101e519f616e86e68cdf0bac55946618cde198231fc66f0c7d188633786208cc71bdc33e46518dee194231ac6630c6918a633186288cf31c0433c469b8d721a6a347c6b90d1d18ae35c862a8d7b1b9435e46d78e0e1ba235dc7070e09196e383865a8c5b1c4431643ef8dde0fba33ac6ef0ce9195637f86548d531bfc36b467f8dfe1aa2281c6ed0a0519f6375850287df1aec1f742b38cfa0aca33dc67b056519e633c82b28cef19fc15946558cee0aca0ddc6550375194e32981ba8ca319440dd4a3d85a228f2548c54d153911c62a68470948f152c5234a8d83ea2a4253ac46914e929ae2a68a6a852b09c414a45b58a9616d22d7c54b0b5d159e2a48566850709bc14145b38a9616ca21ec54d087928ae2a68a2a887f153421f44398a9a10e221dc54d08750a46138829087eb09d41fa428184de0a02143c26f050d0a161378284866b153c19a418385e6060a2f8c5f1151921d62a088748dbf12ec1d786dd0d5b1b7c3564aa3806602f402d8aa3006d1b861f186e094430dcc510432184e20a8419046e185b62afa358c6b10dc1104e20884130a252ac6178836f07b22ac256cc495097528f613d86cb8d96129a327c1bb0a0628f432741838056060c0204a2186e2144a50bca1705c60b945104657837619bc32b4ab78ac60d8a312c7010c49127624e8ab695ab124424783f1087d2b3e0748ace81e70de40798ad495af1f3c3ed85c30fad2b5656880ac937726ec1818a1495a705fc0e64a2d830228b2362c6f70d891ba6374850295a3004401f4a198302126c50c4acf8302010a317c6b90c5d286e50d85128d430e2c3508684959b038402146b58dea1ad234bc6f70d2d286e13a849d058928660ba80130089285e3738a1905ce285a373c2e105be286a346c6e70d192b2e00b82c495930de40574ab7828a05d21efc3df156d290616d8a40958f09d42894ac589360b12561c3c707192b0612f813c8c2b198c30a4abf86260e6255ec18100811a8638086a095770dbc1df4ab9893605d2313c6df0c4d2ade2d383be8b17162c2c88512956b026c18d80708d4b0f04352425f84be09940e64ab388660a8c1494ab181e20eea190c02505b60c8414140ed81da03bc0e64a35829e289a369c2d9003a00dc51a84a687831ac436943bd87820af41de4a678a96091453345b18a9616c2340c68105652abe2978aad890a2a9a555c2410bda099a0fec19d014607f2554c19d03f91c3e388870e954f15240fa8566954b07241334aa3814a2a86311860e8c8b1bdc3224a9f80ce06a232cc7110cb1263e060898e930b26140258a0c88e311c454ec15508792a6e33382509533265c49c80b9131d2a5e04082fd06552a5652c81a89527152c1d885b103920cd2538ca7103512a462a4847f0acd2a3e27684e709b6289252fc54914bd0c36186851294f315040eb8a78951b15240fa852b090a159a545c48514e52a2612484ca950b150428d8a310ab21a4e54286928c9708a4128460b8c16192a0d4c19b035116b62a585750b59252e383868c929325244a3829912952a1e53f80928c9b06ec2ac864d150b1c443784a7d83c2150453e463d8dca18f2541c6690deb1bdc37a4a81812a29fe30486fa94fb05942ac8a7b8c7a1b9437c4a798ab2069c52cc6430de503ee02a8a5881ef03dc0e480fa927f02fc49f466d8c1619b2530ca610129186e37b861a94ef1a64363c6e50d8d29d62a4852d14d607042b34a738a9214c40f5856694e329b404846e78e0e1862306c60d0dce140a537ca490c2d29b6321861894d70fc421e4a6988a60a3448f441f8376107c12846438e0e190a533c57b0b61237e306864d037518ee37b863a8d831c4436048d791be235c532c29b11b1298e0488a37837628dc30b4a618c361bdc3344a5f8a56159a4c6c0c7131929760ef8165012a18f4372861c94b715d42894a5980962322332c66504a1295e47f88fd053223ea045c08b0399187e06080b913391826304861e94ab06842a5857b0a2506be0cf81ae94a708bc528c57103f5293e02588b4949b0a344864a4b9176012447f4a498e221a4a523c5750b5d291645d88b7053222e2521c3750159107e51b866488331064283841e9483037419083988d9f14e420a432f865e0a42365c6d10ce31bbc338432d8a8e0cb2149c271052505c636787010d9505b60b681c102e11a8e27182d1080a129a308c38d0c221b7c3514a3f84d20b44205802304f518ce3588632947b1c1c3744a3b89ae129a51cc1bb0c8228de388864c945f092c2ba8a2e8c471bfc3114a358da61ac430946318dde18c2519c407094d1ade35c86b683f706740fd4a3185fa0ca2517c54b076a17942d84a2d85e60112262c54b098a28ae0ac843e810f0cd4043836290eb15142a3887490b7089c114885a945307441294a2787d610aa2a9c5410aa5) (ReplayFast.packedGroup 6 0x2d7e2aa8a7b02c527d616e82df13e92d4e04181cc9653138426a8a028c030edc300429585da0a524c6c98d117521fe441805910fd127e134849e8d070f7c3414631806a2ca2001c63100060522594c36d0ced2b462b18600865f0f8419749bf806a2b424c6c8b500b222c248fc18115b5153e2a78925053624622a7c29f0532247a197c39d16520e6a07ac32f01ea030c06489be81eb0cbc4c68992805300a407a42958a9a153c0168294815f03a4057492d878a0f344964ad186da1952521c0d501d22b445214b5185e203c40214a2781da289a5a3c54f0112073258bc1d5162d2c862948b5294c3042453044a985b212a202dc0bd00b50f7e1668b2085df0bbc1ef44c383ae130a598c5cd168d2b9e28c8b30828b0f940a243ef85a22b9a136c26d07dd1bae0cd86ea9677110c5a84b1d84662cea565c44915952c361f28b1c95eb009457a4aeb83ae2c320c2c2f30309285e0128aea8e0b0b5c38246cb817e285a30fc4490c3d09ee16886cb04f52a362968a8c96bb08f40c343ad86ce0eb233fc60f0cfe0eba5adc53b08290ba613882e895132a24264437981d60de406980ac96b31bd432e4b4385ce19da219c02d08651c0e30687030b0d2bc60168af0958f09cc5634715805a1c52576c26b06ce0b8c32a4ad3876a16c252cc37501aa1b8251ec2db15d919861b38ad28b4309a451e44c7846615cc0fd86610b41130e5a18a5915e50b1626184c705892d5e2b8858696ab149c0d44097874e025a5a9c06907062cba5a8c15109621b9a5a7c51908b62ce60f08554960f08cc59c4a6180fa076c5308b06969b0d440374b4b80fe02425a4c6590c812d1e28b845f0aa92d1629181a8968714740d34b418ae22aa259fc2490b65168e2b585a28aaf145c2ab4b3d8b260e7259dc5730b452ce62b983a90b45165616c803681b3165428940d786ea036459c405d81ae017221bc333086e073259cc1ff015d2cde176802d0dfe0a4407083250759274e02c89d287430b2c1d046818d020bea36fc03f008203840bb86de966b067411886569597053c1bdc3eb085908061bd820115952c96153831316492cce51c8a46960b03c437f471584e20a8417441b583aa2c1204bc0810dc9023e04b81b5011d00c62b18714805f00bc018435b8dfa1562043c08706b52cc622c8558965f0bf41844b2d95fa06aa327c3eb0c9d2cae01682ed05212b2e56580b0964b0b6c1404aa18b2a1052527c38f0a6a165a4b2c3b5049616ca255c54103c601f4328405b80b600740538aa1006d05162c98144894b0e9c57141a1810603fa0a2cb1d094a068452782c304c6181c30084f10a9612f418a8a2108320512252c31316390ab646d8927164a23920d1c4a5055a12aa0d0c50b0342068c0c08964949f293c1a88b1c96472c8c4874b1d81be164c1cd485582be2152527c0df1639292e1688405053e09ea4adc95b00a224ba4c4cb1112fb293c525496590f22c4402488828347068c16182bd0a9a152c267493192fa255c498805112c925f64c489fd009625f24c4c057009226222c7ca210b1e0c541cd4b29862a2882593c60b0a052c9616c86ec96470a7c14e890c949f0144527498180922602579c51d15e512762a6854b0991068e55c849d03462882590c49505c21952254c4d709510e861b382df0cf10e6e1cd82b907412c7e06a8a42952f0da454b4b1d84c604fa353c38d0c521a9a58dc60f006d017602e8b1983fe02c258bc1ab14da024a30cc14f0892058a2a9c5190aa510ee25f8159087513fe2318a7c865301fc0ea80910c2e18645248643065213fc0d44b1580fa042c04a4237846e1682589c4450dcd2c4645588cb00ae233a0c2c18501de010a587c26f05b60b122f2c5750bca165a586c51d0ab12b6e0168ada961715ac2d04a478a42076c54f45e38bc609242608a46961312f42d94b0784560952582c0670121155e2e881dd0aae2a0c12a4b038aea16c2561c36715852c061e282fa95ff0e641d083650afe195436684a895fb18f43234afb81aa0dd41cc4af9813a02640e64af785e203c401f46818caa1a0a31ac6350da9126e02d868080f3126c03c46778d6219da57ac31b054e0a0a24fc49507822b9a07ac0f5007d0dde1bb849f05890f061e0867695d70c6c5754af383ae155251ec405147910ce152843295e309c415282e895df15ec12285ae95bb189456e4aed86262bae150828295d30b9c25c4ae7881628ee24a8a3a95a70b9c32a417d82fa2b4a052c36d01492b961f0839695c70bf4194830912961a52570c8df0c6e0592018c031039905160a283f488670bac21946ab80de14f40384079830205d2039c6790d55003603c800d00e52b7e04e813e94f302f453c4ab5804a2ad256ec6ab07592b6e1768040957b0bcc55e4abf8ac60f9c3034ab78c0e18142dac5750b692ace122857b0b69289e01f802903991a061b686810c52029218cc30f0632144a1efc4f107be169c5134aa381362a761f38ab6952f016c05f80a494f3016c0524a3587ce04da518c2d50b0a139c2544a29854a0a4a513c2c309911c561f383608cc3198438a47058192007401b4287804a0a1a068c0d10e0911a6296846907e2105a50cc66d0a051ac635884b8942f0da4388c05b014d1c1e1b686ec8e0b0174038443388660a4a380c02d0cdd1bfe176802d007d1bde0fc86ef85e6)) (q (ReplayFast.packedGroup 6 0x17ec27d43d7947a1bc2061c3d7134e030c4e843d7818e03244cb4055958601544e542e98aa61ad41eb429f8d5e0ba447f40fb81f60a7a44ac8a300ae2252561c8ef00a622f2560c93b135e015c4d1405580aa27e2015c02b007d29ee09985fb04cd07f611881fc84730ea411c85a293b31d1c00d49cd8e82006a4c3c8b105d21abc4e4497b94f625ce0f0814d02c50136010897b12e6013402889d892e7261c02c897292f727344bd804f13f52346468805112410efe15a82b9077d1b16362842a915722ac45d804f11612a56137841494ef0fdc54a8a7695370b0400c8174952b116c22a877e94ef1e044178457104126061c483850fe924562a7891492b729dc4ad8057130129de4a889ed009625da525ca1113e613544f64a1189d2135c5084a3f85aa0b644ae4a3d8cb215ca341c2cd0d0528d62c28ac29463146422a85549453018c5aa49f582a6061a4e2c1e316951436282850d083926fe04183b501f126f62398a9093331174496c14711f11b8e0e381bf02d110de54b8437075919c636286e28b6b05340c5816484b7054c3384257849216d20d8c25b0362095a476c5e70cfd228628e8a9515e521fe1298a8315e509961f38264866309ac19842e980ae0ba2357c0570d5d1b7e2748b288da70b2c580466183e21982314c5290c5115ce11985728d6700b451446b183c22cc2352c2e70dbd0346012809b06360342351c2f303060614513426584ca2b7a157c4d5055d14461358b66878312541e08a3a882f144420b461181921844382468789d627c2342c04912d919fe26082490b5d19de0b982228ce7074c3184671848e2d1a1f9c00b1479055e0ab83f308790d6e03e8b3506b519862fb84770acd18d622f8af28c63069c57e81628c53075403381aa8c0b15141f58b60810b020c042803e8ae715cc0fd45a990fe22822d3c02d05da0a4a2d0c52316ad163605c89c48acb03144ae44d395fa069a25dc02506360a9c14243a185960e843428b00897318d425344a986da2b7453c44378c521aca1cdc407073510ce28b8a7c80530bc4014439b892a134c36940d98b1a03621bac375018602e44c84375937a02f44cc4365843601d2186c62101210bae53b809685a715342a4848e853f233c02388ec8523190c54d413781ba04da13dc3e30d4909a62a4854b0c09035609f859301a903ae07580d303fe2b22017c2eb0c0e180c2b285a9005e0a4421b829281ab0e6c1a8860680bf0c541864023817a12e458d402184f623fc13d802305a600cc134802105d22c1437f8adb124e248c074817711ca0db402f849509ae0b9c25c86790d9a1b6406a425f84be2ada104c56307ce181206ac6a3005a24945148af108422ba4491405f805a2af4494402184f6008c1698021006609a414f820905d22464494849509ae017c366860f095200dc2bf80b501aa236c04d81371242030451888e5125603a451a413787c60c5c1cd40d5816a1c1405e892111ca0f8c52183750b4d017e1728495111a223c3548b6706ca10cc49186610972248447283e301d22c7c02f80d5002204dc35e803c88670bc407883dd09762d42156c0dd07350826011827b05e610cc0c28183111e223457c8181157a0ab4008800b00262ae406d820900dd0ab65a880431246038407482ad06da2392219c02304f60ba2198c2e3137d0ba602988ec853f249c13dc02305a609a413d8297053e0a6433b88fd120e241401682ed05260ba421984211206242426a84950c621aba177c53308390abe170833084f7008c33b86b1120e09ec44184e1120a221c26a890909a2139448582ef120610cc4fa856307ce0bcc169802105f206140c18af9144e070c1328277027e181407080e9016a1664471803706da19fa13dc0230cee1ac4483827b055e242424a802d05a6008413485a1120a2bc45148903084218c637f8adb01d205dc31888e2855f10cc4828021149619c434386730c2a0b4c2d082af15820bea13dc67700461ac448388fd125a242424a802104f6102c478492d830a220c17988870306289c57c82dd05a600844968a3f11e124b633986710c2a1a1c01b82fb016a2cdc1e18137027e2404078826512592cde05a83e30ded2b06441888705e606140c18af9144e0f0c01b80b50def098409f46b18cee008c357c05511d11a9606f839a8b4313842d0467780ae008a318c03506da2d0a2d3c2b5073912e617389be8047008c45d40af83fe02ba21ac4950ced0cc624a84b883471a940d142c981c21bda13bc3e71581008e4c682770046230c21a82df116a13a4198829704ee10d42d3802d05da0a4c21082c9117a23141e28367092a2b6c59b81770d621aba164c2ed005a0a4c21084e9059209a4462849515b6290c0bb8631115d169e13b8a44886b0a5c522802d05d222fa198c277123e2912177c56307ce03c42d382ef077a181421a83308d7b02740be4023804622d206bc0e901ad103635e840c86630cc412f4a2985da28a2011c8c309d221e443e82c9131a22cc51f80230ce20abc24984950d0e231417d818503062af40c083c315f2004c0ba8205041604fa5b4c47905512c0616f8b00963f03a458f4b67892a0b9432a4b65892a0b9433c4b63848216ca25dc4bb077d0f7e01a83de897716640bb84ba96c31b5c361861e87bf0da41ef46838d060bea24dc0350935008e011840b04f5) (ReplayFast.packedGroup 6 0x81c546847310e2099c436886f040a083c11f854502a22cec430885f108e1b240ea8a7e8247086404b883d03aa1c22087c1d500c6148c538400d821e048c42f800d0202025c41e821110d60e1409b421183aa0d2419f886710d214a404f8a6d166d048e006821310e608444218385071221ac1a48866801b025c41e807304c62c04220800d10e22ab42368661109a21bc43681df029e048c38682188247025c41e80610246210c0318ac910bd048e0ef8131042221ac42f8a83028e187431e8618801b098c04b883d001a04c4091886b108e0be4129821110be019c433833910d20ef41d38a1d14460e542e9887284a70034098886b05f2094c06d89ae84a7037c006c00d05f221ac1a48867067e21a44218097107a01941298137842e21ca006c843012e20f409b886b06920cfc1f1886710d201944d7800d04a6084c43942538202025c41e8521165e07de3488621011d04de4218263012e20f409b821710e6174c4d88063043104de131821710e604dc499409783ee049c423812d10860d5c435834506a221a4433820f012e217c34a894b164107de0fb8219841e217a0fbc253109a074c0fb835710d60d441a2886710d214a40d486490d1e2c84597884307020864439425384a601cc103887106ae21ac0f88b0106a22a34239834510ce21b4437886904ce08f411f885d108e0bac59d425383ee17cc43985230b6e0d5c435834506a221a443382fd07020c24347870b0b42081443041f786a207da103c5f7155907de4338069021f0854421410b8baa0654129409f80fe06d2039c52f10ce14ac2ae809f00e6042c43140738a62217c04f883d03aa14bc43380670aba157c0cd852d10da14ac4398329148e1904324860b14921a3c039833f10d60e042eb8500813f15742af853110be14bc4338357068a21ac434809f108e025c34e866d040e218c0e8822b03ee043c12a42078a5e219c298885f013e211c29588730aba157c1ab886b07020d14434851508ae12940348843012e1a5432d843b040e217204fc55d0ac2027c431823f024e099a04fc52f10ce027c1a2886905fa151c29588730aba157c1ab886b070214c442f819b0a5a21b428a81d103ee2ba459b8843041604844308571023e1c0c1fe89da813f020c1a288690a5621cc1ab886b07021584298885f0a2a19243478b21165e210c0308121013d081e1038a528217157c21d885d0a62217c0cd852d10da21cc290883d00ce07540d486410c92182c52486090d1e042c039833f10d60e0428085d309f621c2039c83d0a420bfc3f687ef10d20d742a382fd00fe1b941958b2f07860fb41718367075e0e1c039410b949214c442f81d50abe066c2838af9021621bc435833f10d2151c37489cb0512052c21e432994e6217c22b810914be219c1a4833910d621a41d3832910e6175c53043298652018c110884294bf29cc42f81d50a522c7c0da445780fa020441e834510d110ee53981f11602141c296843b109a054c0b5443b90da217c0a388f908ae1124438843b10dd07de0fb835714be21ac2eb8872962b089c528468385c21a0a54cc07f15bd294e52988609507048c58a88468e1316dc2fc85f310d621cc2918215040a210c430838516ae1c243228b45166e018c41e835110cd19c6114825284b3077412c8a83146113be2588b3b0ce213ba066cb41019a18ac32f491b851a246a4c9c54703761a6c1964945932602f44a240cf819a02f406740e581460392540ca810ab1251e0ea8b44928701a4032871e8e8f1cdc39d81470e8d02de54c80bd016e251a318c527028e18c205bc0b712852be62a28af8967b018c5a24af982a2272a53fc07d1669286e5758a7f01210dde26481590999055e1bb8a1a8037055c21e827500352abe114814d03b22b821b0c35d155e0d8255dc15315e1289e04d831b157509ee189827a817b02f437bc6f711c9239e1f28b3c8def015c4714431819202f447343f5944e2be437b42c385b60dc41b9841305020c7c15e82c3144210c41fa801305252cde03481a8815306fc0e18125015203e21b2c36500e12cc611e81749143075c4504b2d86a61f22354c6a915b118be0a884b50dcd03961188aa901ca15b6317865e87db147c2b683ed0a05068e16a8585034628d2594c57103f92c8e0f6816982a605a2350c29f11690bee16586a105f5090e1218083076a04a4559818301f92c7e5368a9e960307c42b34afd8a360bf436b4af1848e2d4a574c523034d2b7e3148a6d03692b7603f8094959314c40f581ae958714642ac410b80fa042c0da409380fe024a537c07f05fa019c1958a6f01251c362938147165a058a280c52103521924305868f0e1a0c24280858695770a9c54e4a1f825600fa1ecc2f107b203c455d492d889224b24eac33b050527461c285868a1f220c446805710f10ede1db824b011216c42878334939708d403e88de80ab0154561895492c32d642ac495d920222d406488d4929b09cc13782b7073a0c8a49fc57d158d24e623d8267038e05aa49ac23d04cd22ae0f084630ab117a60a781648b1b27542c689608acb09042d840fb81f622aa07ac2410bd2099a061c0c3128e159449c40bb81ea02ec4a2893b016e2532499c5d3143d24564a1895d017e24e2451c02113111ad602b88c6818b24542a78b22817702ec49f89348177031405d89328d5f))) (q (q (ReplayFast.packedGroup 6 0x140411087d8933f27943b74473890a11cc24487d50fa61f242e9899e93cb051c10d879e86cb14041b249ab84de09c45058585140d2446146833f100914061378395122e161428043658e6a0d9448885e4935325943b24911872a20d42e288391222206405b8431002a0aec1dd8983049213040a98965134b00fc0c3498385820064105817492e3020c1da80fc8b43005415d803f008213044b243bb8f0609bc0c988fa86cb179439a821b072a09bc007801704e21ebc1dd85a1154e2ab42398489106220ac3f585df10320d5c1a4833f0e620d943ff880d0e1b019c14689a48b4324bc411826f001e005c29787ff0b421cc4386836500ce26ac203855f1351168613a826f04e2157c1ac834515221fac406882b088e16821ddc7af125e208c293826f0f06051c4f28971072a0afc13782bb06ae20641a283c7079e279c4e38121077525c613782730e621c3419c852f06462034030807f162d1c36398826f001e005c3ff83650e1924be13a826f0a5a107239ac2210bcb02dc1ca873f14e21cd43a685e50bae172c3a787510a5615d42cb45e58bca1cec39a874d0e8a1ce61ab8017001e0d240388ac88bcb1d1439a874d14e202dc39f826f001e09cc00b81a503a21ce438d806f125e1d3c29583230b2e17943a185790ea214a454f873d147a1902497c1a50e6a1d3453880b70e7e0e5413a826f04e615fc2df87510446245c52a85850a5e269c03387428e731cd41ab874c8e6b29c405b873f072a0afc137800f002a0aec00b85d10bba17142ed874f0e8a1d443a585e50bc628bc48b85350a6e011439c80ad0e6a01dc497496d821a00ec464492f84de28fc01d892f12e2260c4b683690c2129c605b873f072a09d41398a71154a1d342e287511577152c53b4aa5816e1cfc5388a8384ea09cc2a48a778a1e03622d4c5a901b129c61ca82bf056e0e743a7839f0ba20d243a64a23905e20cc2dc8830943701f4506c067143502de05b8a23072a0afc00b8a71041e08541028217016229b4506494d857e14bc4a64a0d84de283415f82b704de0e74175874f0ba61d1244bc89701b129c605b8a23057e005c1078215040a085c0588a6d0e960afc15b826f05d628341ce4a6d872a003c00b806f00ee04cc1a884a4816f288c1ca82bf04de003c00b8215041e081410b80b114da099c0f881ef09b201bc05b4a6d858200645984a5f8146040c4704a53898213da514c2051535288e10282c1003205d413784f70302256a50fc4c102e928763a7874d0b9e1d1250ac3b514cd283625f895a93b709bc343885d85d60f8c05b4687801e005c037834b00ed139613a827110b9137e34384df09ca2832343c687142924563c187eb104626643d743a794ee0e9a330c27504e207040f6843d0cc10bae175891493a327444ed881b0b7220624edc5c30b9e20e24e8c835106e16f440b44bf802a0aec50f41b38a6a0c8a0b3c27504e212fc515416182ce06cc0b049b98fb20e5413884310faa29d42e987d3133f1f3c146833f0f99263e13788fa88fb263c218847d0fcd263e23c84770ac124ce49588390b962062495c5d70b7e206a488c5d70bba20d2433c867106a177440c489f83c62b0a44ac28d0f9921ce41b85bf106921c61ca88670ba216fc4b2883690df0e543ec87d70b72173c3ed89650f9d21b63c381990f2921ae44a889e90bf21a442f878290d31dfc0f687d490cf17442eb881690c71cbc2e8872090c303143e4485f8b9a1e0242ec4bd0871213613a82710fa62a443b7465b85521faa22ac82908aa2072144c2c104ea0aec1388288875f0ebc32d882e908f152c2ba8ac6908709bc13882a8907b1f5c22287d08fdf074457447ed8fba111c3fb40738f521fdc394880503aa01ca386c067133d01ce033807288a3114422987e88e171fa43f585b90fe104de09b87868e1317cc3c147038a5a106a346c2a90ee1198641788270cb711443bf46198f2a1e5c2e687988acf06f428585668bb3176441545f38ede17443c045d9905217443e945a1851a28222b0c7c90fd217443f54507857e0adc1a88357072d10c62188831105e17443ea450184de2442252c4a5102e20642e6881489b31d3c3a585cd0e99129625288310bb220d2252c5d30b9e20ba21dc43b0b92176c41b445788ae17242ea883888af20cc2df883088771f6c2e087d6886310c43ec85cd0fad10c62ed85d510690ff61fe85cd0baa1d3409887d687fb1d3c41a81310bb61f621f6c1ed12690ca615f8328875f112c226878082ab055421f43a7903e1de422f8820872b242c1c3c8c700ae24aa1aeca511692251a18fc1c315490c4627284d91409055e1b7826f063e0c440ab4329802e02b410580b2861726e41e489b285d710c44c789a685230ddc53584c88513071c21e8a8884a707cc55d42198a2e15ac4e8421380ce251a108c1ed155506ae59b8107052104de3cc85d10f2d048e0f18a87012d02360ea8527028e11740d5870d0c9206e4304808c812f146c2ac409380fa08ac46f407385fa024c346830a801b07c4006812300e624d442e407380e6048c5808441001a025c41e81f1026e21340ef821110e21984236886d10de099c10a8205041e08fc421886110be211c0ce8a2915f21902108c14d031a077c10b8215041e21cc421885f00c6251c323863d02c904de03981231602003404b883d03e2) (ReplayFast.packedGroup 6 0x2d415f820d0162091405b839504ea09bc13887d70f6615040ce81b308621f6448b84e50a2e16042c285cf0bb21f3c44e875710de092c1db83b5095a13043e685b1026e14140a884150fa220f41f586e71412284c36183270dad06ce05b87d701b2091428788470a6614dc3e881b308b61114426431780e602d40078017043a0c5a06cc01700e602d415f820d016202dc1ca826f01b21f5c3ed85b90fb216bc2d484df05d516a605b80d90b5e1e7c3eb83950fb616e43ec83f900e602d40078017071e01dc2d445af872a02dc06c87d70fb616e410e87d881b30e5412287ef0b5e1714287868704ea09bc13980d9154215344528825088a20b2343c21d09be17ca2d7c3950fde02dc1fc8073041a143c29f821d08e702d4137827308e614d434383228a7f01cc05a827504de003c1398017043a0e3c06c87ad00ee1ff4034889887f30fe456b420d841a091405b839509f610c2122c0b7072a09bc00a853f10e61f5c3ec85b90b9e1f6c3e7894f048a15ec50a85af145a256a4a7c073016a02dc43983950a7e1f643eb85cf0f9e16e43ed885d04de10c448b85850b020b0400c889d0eae287c437489d8f6602d415f82b704de028c0fe89c30cbe0e7c31580cf0206225e1a5872090e701cc05a83950a7e219c3f7885d13b601cc05a83950a7e219c3f7885d016e10c452987ef10ce1c3454d81ad84ea09cc0d68a5490bb0afc00b80b1142a02b23f7c8730ba2171441c453f888214fc10e81b28e1b09bc42e41b380e602d4007801703660c5e03b831709bd170e2a585750a1e2b1a26fc073016a003c00b80770a6a02dc1ca85970d0e15d41fc84df0f9d06ce03980b704de09cc2f9879f03ae14742d48aeb0de6190c59b81b30f9516a61ca80b700e6143c38687db0b861f3c1c787cb00d216a2386c54b060d17ce1ca827504de09cc2e285f30a6a0c8c1c783f90a9615d4287805e8be717cc386473580e602d415f80170d1602c41bc8a668e1b01cc13782eb00e602d435fc2bf002e2c62345c26f05d517ce039827504e616a455d85e5900201a43d845a984ea09bc13985a88a7f01cc05a80b7072a09d4137800f04e6005c3eb84010a7e0e3c3fe821d0f5a01dc03485a99132225a29fc39500e602dc3eb8401016a09bc139853f0a6a0c8c10e86868a7f01cc29f8579043a11ce05a800f002e01dc239453f80e602d400780170b2e14dc03b820d08e709bc05a82bf002e02c41754401816a0afc15b826f001e005c1fc88170a9615d42878ac70a6a14dc1cc80770ffa1eb41c183bb80d2269a1c9c27504de2d6a1b2c27504de14b423b8414849f10042ef85c9103501ce039821b0bc901ce23983650bca02dc1ca827504e601cc1fb824f072610c443383910a7e0eec41a87ad10e629542d0826f01be141c2f98147138e253c02389748a0f0b0400c85068777093c03983f7072617941b2839508e6219c1c8853f016e10c41608275003209cc2e885c5107229544f383ba8a0f27940ba45018bbe17744174393872a11cc12785e506ca0e4c1fc854b04ea09cc53b440f848a05d21fcc3f91036171440b43f98bba172c41b424f87f2093a200c8330b9620521fcc54906ca179413a826f04e6037c2d4430784ea09cc06c424f80e60fdc239824f0f5e074429383f90fd60c1c3c18915028e1174200846d10560fac20786bf034f182c0d3440184de1e0c0a38831032a277a183c52708e607441b2837d0bca10041c887ff067e203417e83070d22182c2838a9f0e6110061ca82bf056e20641cb85df0a5e2ab441843f986ca0afc15b834d06a60e5a127c07308e60d942f28395057e0adc2eb840107f2140449583970f4e093c220844908ba13941a687e48a0309bc03983530a021e840a388f28a030e5403984730b7e0d942f2845d049e267c3d8424f84de051c3f780df0c8e271c31e824e87f3147c2eb85d504de1eac40a833f0336051c1c8880913d222743f787fb05fa160406f86410c8e18344e3863d07f2093e1278160880301cc28f8473072a175c2ea836506fa179420087ab102a0cfc1c888090ff60bf418386910c16291c1ab872c880301cc28f8473072a175c1b2837d0bca09bc48b85810a021dac3bb819b07220cfc3b987750a8e0bf4183868b0d22183430584010fdd01ce23983650bca02dc1ca827504de003c00b82710e6a01cc505892f10461ea43bc85d50bae207c408847107220d4c19f881d06ae1fdc3f188050e5201d43864a0b84de10c43848a0b104617444104a0b88f6106239ac27504de0e4c54182ef10221774410407388e60d942f283950e6a208c3d485d10bae148c410881107220cfc1ab80728e6b11cc1b285e5016e0e5415f82b704ea09bc20e892f0a7210c41cb873510e6267e2d080df01f51cd61ca847302ba17441dd4473816e0e5413a826f08e610742868419125e14cc29d84410fae1f64218879f0b7211ec0eb8aeb0fb61dbc37c867f0c7a16d43c34473816e1f4423987350fb1137e2e187da88e711cc1b285e5016e0e544cf87d70b72173c3ed87cf1416137c3b74a0b8bca0b0400c820b13cf05d42d089e5849213044fa499f816e11cc1b285e509be1dbc280c48509f5137e13780df13ca271c4a7805313bd11ce2f280b7072a09bc13887d504421f6421884a1141627a44cf80b7072a1f54137847309bd0d962f28365016e)) (q (ReplayFast.packedGroup 6 0x32c100843110ce1fbc035806f0e5e01c40d681db02221f0c0ce822701221d8c1258871066e0ed458484c11016176443a813700fe0544531409180fa2ca432e861b012101ae05a83950bae032c10088670fde2174126843100c217440d98763020e0834115806b06761eb40f4880b033607445a287c30a8e020432086430af6299c46f862d0cce19fc1d180e704a205e409b420d820e018405a800f002e01dc3fe81ad07121f0c11380a301990806100835106ae0d641dd87e08403018405a839504ea003c13980170d5601c41a4834d067224cc0d0872706c2200c52a846d03b604443bb854700fe1eec409814f012206741138a36819702d40078017019608045398b4c8403032c03083950ba2093413a82730862219c3f784e50bb2151418e834b066e2954397880b0f86076c088807f033a089c04886170cb2237c59481510ec604dc260887083d3018405a800f002e1eb403781d1168a190432c8b290ec606ce1258129137d03fe1258ad2819702d41ca85d1049a0afc15b800f002e0e7c03b807114e610c443387ef0ffa217427283890bb209c41aa834101361584405828d0b1901ee065807b036602d41ca88670fde21742e8824d00e609c40f480ff07c60d2c1a383750e5e15840888299133507a610683370f5a0d2c405872f022201fc08741b3816a0e542e882bf056e0e7c3fe838913420e542e889b7072a1fbc126843100e609bc20589a31042282c0c4850d0cfe04da03dc0cb03d208042208ac9016a06cc03d83950baa1004236848508ee24ec2c2858307121e8c3fc87730fee07445a283eb028e103432344018ff60e2446e43bb80e60e540d087f508ee09e4408434580e62a342428317903e09e43fd420183d2032c56480b500f601cc138820106a60c5c532893c84032b2405a81b300f60e542eb824d130226d41a2822283d3032c56480b5036601ec1ca85d7049a01cc13881e9040226b44da822305360c5c1a9834580e60e5413a8273126629542968811064f10144db4317872a175c3f087a10fba0d5c0e88b45067e1c8c32487df0222182404f4201816a01cc138898107120304400835310ba1f744c8829b132907a606580b500f60e542ea827103d226041c480c10ff62004236848310ba0cfc3fc87dd13220a343f941e9816a06cc46e40cb816a0b0415b82bb0196067c0f48549036601ec2988ac7040202f418b898111790c5e15b80b505820aec2a4819f0a622b1c10080bd04de09c41ab8353062e019452287dc862f09bc1388a450e4507a605a83950ba2093403988670fde217405e80ff041a1ff4032886303d214ec410827906aa15820f4c1e9035d083613782730a7a0c8a07fc0b5072a219c12682bf056e09bc138839f07c60d2c1a3872f0ac204444a440cb816a0e542eb80cb00f6030c1ab80d98f4e01a43fa40cb8ba2093443387ad00c601a4431834b0ff9030e4a187a300c61c9205bc7fb00d21eaa03dc349129901ce1ca826f016e01cc05a807b0186036407f820d03660bac48b80cb107216144d383490bc9032e03d83950186083418b845706ca09bc03980b501fe06cc06c82bf002e16fc11687af1046074419387310222018c4cb8b550c92190c31586670d16094405080ad01d21a14065432780f60e54061820d016e0d5c175431780e602d403d820d01fe06cc06c80b7072a09bc3ec879f122e16144d3806300d21c841a887ca85d724cc3ed87d90b7a1f3a106c07b0a9209d41398a770419093e12787db0b8e1f52106c07b0a5603fc03980b505820adc13782bb0b2e080417540ff81b201ec03980b5001e005c12240d9843a03641ca80c301fe01ec22b8a7308da120c137827110721fac41585cb10320cfc526880c81b30e5406180ff01b224aa07fc0c3016e0e543ed87d90b7a03643e740c380f601cc05a80b7072a0afc15b827504de09cc00b827101fe030c3ec820d0a6229cc52a80b10f6603643e7839d0ba60e144d589c30faa028c241846d0eae1f243e983b71129083603d8073016a003c00b820d048b2d3403b420d816e03fc061879f0fb201ec03980b504ea09bc13981b30446295429787cb07120eea07fc07b0a56170a061c07b00e602d415f82b7001e005c07f820d06a20e7c03b80c2841b01cc05a807b01fe003c00b806f018606ce15f82b7073a0d241cf40c380e609bc39a80c281ff01ec03980b5072a0afc15b827504de003c139801704e214c45398a55016203641ce81a108da120c0d982eb00e20ce407f880d0fd6293441541b380e602d415f82b7073a01ec1ca826f04e20d441a280ff101a1ffc3f5881910560a341c18a068343068441885df103106862ea85d7102903fe2eb89ab10061f84146881281b301ec03980b50e7101ee03980b5016e0e5415f826f002e091410680b101b206cc18b87c3033a089c193843110ce20d448b84e50b0a17642a2870d00c2168408a80cd01461d8c1258965076a068407f84c110c601ec09b81db02a2063c20f4327836601cc10683170f86036400b80b5057e02c41ca826f080228bc3b180a31136211c29f853708e50c5e0d980d9064e0c5c2f9819f072714dc423432783660e542e880d9002e01cc05a82bf041a02c412280b70862219c27285d9064e1114411839313b50c9e0d98245072a02dc218886701b209bc4af85a1130906ce06c801700e6) (q (ReplayFast.packedGroup 6 0x1ac41c807b086220d402288230122110422284e50bb102460358839072a01ec126883503ba01144118519020e024436086f10ab1041e0358839072a01ec433824d106a07740228823020e158419e880d0a3215044b28aef0eca1f14115819d010219341ca843102121c2424384f8820f20d4039839508b209e43ff8ae70de21bf43608a49012225943b28aef0f8a041c19b880c820f15040408b35012f0e5413a8271029610fc2ec8151051a04dc19683a3167d024621884ad098212f409b85d902a21b9a022c045072a093403d806b107210c408e85d910ce20d40ee8107012e1c2408485610492130433f85b312ca15ec1d183b10eca1f14406822b033a0a340408992808b0e54126807b00d620e4218811d0bb2219c41a81dd020e025c38481090ac2118c00a82bb026e06240b28179095a25943b28045012105e631f86fd0c6e1b0421584fd0ab10246039827100760244466411d88ce1392084c431029e05342ec8167026d025e1ca843104ea09c423d84710bb2025c0a88137098213ca04bc835072a1584218827504e211c42ec8097023a04243ff411d889e146c2ac86f10d8229241a0880d051a10bc37484ad1351025e41a83950ac210c413a827108e2176422785410e6204243ff80970dfa0d7c13883b1076e299c3b28a7f0f89042623d827504de1b3a083c07b072a0934218826f04e22da203dc06b10720e5413a827304e201ec546852d14ea0d943c18a551056068441881d9032a053c3e28545089a0cfc1ab819d044e2034398807f15c101ee0358073072a208c03d8107034101ee035882300e601ec40c810786a61fac13c83490ffd01ee0358839012620ac411807304ea09cc083848509061e0c3f582790ffe0d44297873114aa047403d87c4820f01ac41c80931056151453987af0336074406587eb069a1ffc07b8aad06860d64282880d0e6223b403f811d0f3206d41148151146d03de3d78823125a1e0a065ca73104601cc14b82790ffe14bc5568914812711b4272407b829e1514113819d06a21cc40ed8339101a01fc51b8adc80db14bc036406b872a09d413885d700d601ec04980cb0e8a24cc0d084c50cfe0d94409850510222ab43bb810703b2053c22484830fc20eec31887a700db07ac03681ae8197024c035807b00e60d2407b810906a6059c088833f0492130433f89650b6614142b4857b07460d5c5568179019608ac0fd87730ff21c943f981e90f6d07ee13c8779103a1ca440287bd03d307640a7807f051a06744c941798ee21f743f187230fbe1ed43f281d9029e148403f854705fa0674113864e821303dc1ca85d500e603f618b80fc81ef0e542ea824d04ea09cc1388a8d0a5a29d41ab836508ae1fec3bf872d104e0cfc52a852103b215140a788090f820bf403f819d044e237c0dd86410d362a7c19587ab051a11f4539409380d601ec1ca85d500e6024c07b834902f2042422b8353035b0d940884109872a175403982c1057609c419f8a1512ca03fc2b4835706a6042453a83650995042625681090fce1dc43ee87e30fbe1ed425e852105fa067430287e482130c5c25e81ad04f21e443bc881d0e5220143de81890a8a114c08441ad8f161dcc3fc87250fda1fcc3db81890a8a042603f810882f301cc5468353022203fc2828aad154e0d143f341118fe2209413c880081ef0e542eb807304ea09c449981a10f1e0edc11488030a8e03dc5468a8b090a2a9c23888110f4e14bc409819b03a21fd40a882790fc20d64393807f166503de1ca81a112661ddc08381d9029a0624220846d08ee120c40988110fc20a341bd86c90c7e0592049c06b00f60e542eb8093126606843c7875b01ee1ddc0888107820e0d94408411183120e540d0893304ea09cc220846d0906204c3f0854507760d44297872714aa01f43dd8109833a2aba083c77714e613943d3892d102503de11483950bae01cc13a8271151a2a2c2428aa708e220443d3852f1026066c0e887f50a8a054413c87e106b2041c393409380d603dc0494107948e01f451c409380f60e542ea827504e6115c3ca876106920cfc11487fb1012151c083881f151a14b43bf835714aa07640a681890e5a1f04084819d01261992083c3950baa01cc13c80fd86a61f9a07bc06b00f601cc00c800f002a005c1a989830e820d944ec827906921d0a065c75d04f21d62048c299119d01ee1ca85d10e9a01ec10587c280f701ec1ca824d0ba215c404888630196074410d87ac81970e5407e8867033a09343f780cb0ec608ac00a82bb01ee092459f83b1101602040fd865d0ca2052c4d240f790ce04bc3b1824d002a0aec07b40fd90ce04bc3b187ef049a10c400a82bb098203de09b804512d902462b8819d049a0e542e888670fde032c03d8763045610c40ed810900fa024432880e7807212f426085d902a204da01cc14b072a09d4138843f0bb2054409b8249167e0e8c0c3803901ce15b40fd40cb872a10c413a82710a8a151c2ec880b097a10fc1d881c70b6502461ca85d100f61d8c115865d14a101ee1ca87ef10ce093421885d104e2092c0928871142a0ed41db8b0909821f0c40585d910ea04dc42d819d02a201ec39781db00fe194432e8b410142020e2d080f680f70e54126843110ce1fbc1da824b0106168407e406b872a175c2e8824d001e005c05a807b00c2) (ReplayFast.packedGroup 6 0x15c41ca85cf0f9e1cfc0fe80a30cba197c31580cf07121f2c44b8231033a024402287db072a10c403e80e70955030e1ca80ad0b9e030c0d382150e89030e1028395015a173c06181a70f75030e00b80b5057e02c41ca82c1003205d410780c313a2294c25240c3816a0e5405685cd02020244137800f04e6005c095813300de032c07280a31652033432e865f0e5a1c7c322862b0cfe075c5a280cf0a0a030c1be832281cb04ac3b084c107ba2d8a066c57104de09cc0518b2900fa197c072862b0746033c5b1856506fa0e24260850506461fea065c7b10ece1ccc031823106b902b602287d7041e01143eb87ad021e032c056872f128e018c10a874c815b205c02287d702020afc15b8017024e04b43b180ad0e9a0e741c282050f8608c4051894500c20332065c0450fae190432c80cb0e5e049c09687630e9a2ca410287c28197024441b8271019601f403f8763076e202a065c6490c121eb40ea81010129024602283950b3202444e880cb144603dc2dc87d702b61eb407c810f820204ac09981310ec61cbc3a6807d021d03e610283950b721eb42b5854305820afc00c80170f8608cc10a874d016203e43c081ed126a05d207cc31f0a46066c0e9816f0f2e053407c8267047e1d8c0fe80a30cba2384322865102062cdc040872f0ffa0cec40540f9833606fc0f7872f00c62d1432089cb01f2237a0b7c1d3033608f40b38935105207bc0a7872f00c62d14320865911be07f407cc07f0ec6202c1d980f882b70244022839501ee16e43eb859913a20b0400c81e502b624d4101817482b70e542dc82bf002e0404095813302621d8c056872f0e9a01f40ad82030f85056e2b581fd0146039432f83ab0c56202c0678389066e1ff2083c2c1057e072c11d893e81ef01143ec820f012220d402287d9072a16640658a2313a209d413887af03ae14740ad81ed08e220ac07b844108f6121c411870b15ce1bc437986c10c8618bc3cc823d126a29ec09887310352018c3a740f7812220d41ca85990196288c13a827102b611c441589d101ee1ffc1a3870b089e01143ec81ed0f5e14740eb819b020e052c0b7415b81ee1ffc04888350f5e14740eb83950b32032c51189d104e21e0c0ad83470e16118c19b8559101a1be4534863d1056059c2da879882b71e0c07b87ff01221ebc1ca85990196288c4e8815b068e1e0c4118441106a075c385848d15ce059c37c87990c7a16d20adc44101ee1ffc04888350f5e14740eb819b072a16640658a2313a2119c23c882b0e16053c083c54306960cdc2ac8731101a1bc403f828d0d82237c2ce842e81ef02443d783950b32032c51189d102f203dc0ad878303d211e408341e98f0620d40eb851d088215643798643104612340a383550c521cc20adc395012216640658a2300e611ec243882304f21c2a07bc179008a1f641ca80910b32032c51189d101ee056c0f440f782f220ac137841901ed07a602287d9036b07b40b5415b85820aec0ad8153099e13e20adc1c1003200540ad8935034f12fc4c44179812220d43d7851d072a16640658a2300e609d4137827108e2059c0bc87830f32119c0a6818b09fe196a0bcc27504e211c43c187af104609e422d81470fd611bc47c41078e16024441a851d11561bcc32181d7035201143ec8069042a1d3a065c5c10b7620d2048c599072a02440658107069205e40d081a70f5e01cc138833f06a60d5c40687eb0e6209e40ea882314ea06bc41541a1833e06820d3c3950b76032c083834902f201cc13887ab067e0d4c1ab88090fce1cb418b81d514ea06bc41341798ffe16ec3fd4107820e16ec2de8814820f20c42e38818819716641ca82bf056e003c15d8017020e032c1ac835309060d343988343103229cc3ff8397101a0ee43d78075074a01fc03381d50dca26cc34e83cf0619032e1b281071046166403982bf057609c43f5827901961ffc0d3846d06722064415880d07720e94146891c820f0d9428780910b320e542de8107102206841ab83650f520d4c3f183490fee003c00b82710e5201d4033817908da207448888d882f30d243fb872900ce05e43f141af851a29ba0bcc26f04e2235a083c56b072a16f42a18073057e0adc137800f002e147c0bc835906a6120c1a68727068629cc3fa839710061e9c03a82fd00ce041c4da8585137505e61ca85bd012216642a182bf057609c40bc8189034e1fd41a8852f06721c9c580820710060ee4236877700fe204c0ef828d029e2b2c445891d0d92167c32b41a78a1e02442cc81a106921e8c0d381470ee612140b641a786920cfc3f9827504e2069c3b9848508e21fe422388f8834f1e8c13888f513320a3423687f883131f841a487dc82f315ac1ca85bd0a1e02442cc854300e609e43f0817908da12143f2877103421e840c4833f0fbd06260a381d300e609e428f856b05fa069c0c441a18a920b0415f8531032b2b1c101857c83130fac2a18503033606743d082030f6905e6039827905fe147c137800f002e0d5c539833f0e461e8403a87df0336019c17e810702f21a442818b2f07fe26ea0bcc60b0425041e0cd840907f62c9c31440918b32011403983950fb20bac2dd83490faa1f2c03dc36506a61f44035c2790f9101160398395049a01142cc85bf05d61fbc22b835306920d943f587ff04f2208a022c24d072a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac01c8091072a0afc15b800f0576005c03d8083034a023440d800d06b20d343998343072e200403a806707720e044ce83cb136502360f88aaa810701ac0f8808301221ec4046848314e501ee03581f100720a5c03d8aab011b0d94287854900d6024403982c1057e04443d8852f0329020e0358039155501ee14b806b03e200e41b2809100e601ec1a8808280f701ac0f880390122023403d8aab0e65023614b836503e201cc29780839556044203dc06b03e200e449a836501222c04103844108da020c03d8aab1049020e555878480f70754318806d829a053c3c9406b8122011403983950fb601ac3cf806d00f61f3c2e987d506ca024c06187d10fa61c840ea808304f2111c3e5852f155a1dbc0a7863081070114036839500f61f3c2e987d501861c8403582bf056e1f241a683970236023203dc06d008a01ac3cf8b2d008a01c419f87cd06921f2c03982790fa22a344dc876f06ae074c537872080e30d243e5807b00e501b6022806b0f3e148c0cd80910fb60e54139827108621f5c2e781d70f9e01b403887cd076e0cd41a08757066e072439087cb0b662c2454f84c10bb2190457c813680e30e54022803901221f6c035879f0a4610c43eb81d70b9e1f3c0368a670f6601c42b085710106025c43781b3098212f405081370bb208bc22789611551025e04180450fae0e5401c80910fb601ac3cf85230862075c2e787cf00da01c42b080730eae0d2c3e582790fa204742ec828d089e1ba4349855881070e54022803901221f6c035879f0a461f5c0eb85cf0f9e01b4533807101061f2c1f483910445020e19282ff06bd01c619e83e90f9a0df41aa83470e421f2c0338a9f165e1a3c324406d808a0e543eb85cf0f9e01ac3cf81d70a46066c04887db07460ec41da87cd0eae020403887b30ae201b439080830ac202b43728096815b01143eb81d70d2a190c54f8097868e1f2a041c0450fae066c0eb80710f6602042a0839501061a7434d8b350df604245758441089e2132041c0450fae02042a08395086202443ed8073065a0a3414d87d306b612f404b4071810201143eb8541072a10c404887db04ea09cc2bd8a5515de19fc25684bd026e176411a81510ca606ec363869b16261b943e885390f9501b602280910fb60e543eb85cf0f9e0ec43e683b50eae02041d1806b0f3e075c2a0843103360d2c3e586e5150a1a5434e844115fa2cd427284230bb101ae04880450fb6152c1ca827504e6067c03587d70b9e1f3c10d873f00da2b1c52a85690f6601c43e6808307460ed43ab80b303fa0204081865d0e421a5c1a586e50f95020e02280910fb600e403587d7072a173c3e7821b10ba10c405680830ead02b61398275012201143ed806d14aa01ac3eb821b0e7e038408280b280e309cc13a8091008a1f6c0368a5500d61f5c1ca85cf0f9e086c39f8271076e0d043ab80b302061c82036c045007201ac3eb8517072a173c3e7821b0e7e02443ed8073057e0adc282853d0a7603fc3e5839f0fa21d5c1c482790ac20cf41f487cd07460d540408ae300ca1c82035c04500e60e541388a73088201c403587d50ba61f3c1a4833f06ae0d4c3e587cd0e421f2413c82fd00fe1f445468a7513721dbc3e9832b03be053c34c86c70c7a10bc26d816480d729cc0398365090601b403587d080e309cc13a8091008a1f6c2988a5514e600e41ca82bf002e1cfc05880710f9e174c3ea8483015a1f22038c2bf056e003c00b834906ae01c41cf80ba815b011439f803900e60afc15b836501861f4439082790f960d243e7839d070a044c4774039812201141ca82bf056e09c40808039015a1f6c05b87cf0ba61f5404987d30186032c39f8139073a0e141db808d0f9a29cc241891b0f91032e02280ad00720e5405b87cf0ba61f541b287d100e6032c539806d090601ae03587ca8197011401c80ad072a02dc3e785d30faa030c08080df0119030e1b287d100e60d443e5827906b21f22046c79f072a174c3ea83650fa201cc00780170e4202343e58075070209e403387c909060d0c4da87cd08122a62046c3650fa209bc139852f069a0c8c55687c900c202343b740b7808a02b401c833f0f9a02dc1a487cb025e1c84290810104361e7c0ea8b1f013d02de056804500720d243e58521067e1f34080873f07120d5c39f87cb05fa1c8403281f7061102b60d3825d0a1e00e40078017015a08541078245042a00e44a6820506ca0244160801902ea02dc0398a53022102de24184fa815b00e415f82b7042a083c1ce8a6d129a02b40398395160214b406185d30e9602dc40f8981064e26d2061c8150e8a03644088981094226da056c039042a083c536894d057e0adc1ce8395012201f42a480ad0abe2b1c2d580c3102a1d2c05b8981061626ba061c5d30e8a03644c089af09da268a056c395012201f400a85b315ee262203ec8330ba6206a01cc395015a173c048804501861f6c3e7803907ba299a01cc395015a173c02280c30f9e02443ed84310a82040413887b3033a00e443783b70252130425e87cd0e4204dc2ec807f03c608bc0a881bb0c12025201cc04501861ecc1ca80ad0b9e1f3c0808757016604bc390807d03c615c42a080390c2e025201cc07d0462067404880450fb60e5421888df0072130425e813715f21762059c017057e02cc02287570f66) (ReplayFast.packedGroup 6 0x10403e88310f3200ec02280b3026201143cc883103220b0415d83e70c0e00e426580a3105504c617c83e7103102ce3ec807d106206444b6876511d2046408f873112e2206201dc79900fa20c40c882bb002a010401d85ef10320be44bc82631392011e0238952807707b43cc807d1062064415d801500820b041ca8267007620d401c84cb105602cc051c4b113fd00ee1ca8799106206442a884a5026204ac1fe885d0eca081401d87c5014625ba097c27304e2022419a411b83c6076c3eb41178a46145c3d6407d80fa05b2081c4b5046d0246048811902361f3a048c721023e1c9a03ec07d040a024207fc8a300e5024607f84f100e6003404880210a0e20e207fc07d03da11ec242844104ea09c4238850f09ee16dc2fd85ed020603fc415883510461f1440c85530de21b04387862f163a2c1c3cc83a50eca096c40640ff80fa13dc1318441090e121423d807d0bf617b408185b7057e0adc00b820f042a0e74058813701fe04a408b87c30f3a04bc39e41298032003c00a801710421ea409789d881ff005c15f80b10032003c00a80ff0252273209bc8170f4e1d14097c8a10253018405d4117890a0bd4094874d022e0e144eb412988820f5c2a941038b6e20e441b87c7104a206c28b85530de61aec10a8b57070a1d4203ec0450b6e1214243827504e211c400a82bb025201f44c48021008200fc0b98137020620ac3f5812f1019040e0108441020604e40ee85550de2196458a87bf0f6a04bc3dc4139804220a43f4880b025f0a34097412793da102c4fe407d808a13c423d8485090e09d413884710fa21f4c3e4807d027205bc0ad81270f0d05be137827113d6102c4fb415b84de0a343e681370eae00ec4bb829912f104de022827304e204da09cc26f004223ea03ec4870f9209d413884710fa601142428273002a0aec03e8021007e04bc14687cd026f022419a83db0c0104be1378271121901f623d87d104ea09c423887d307d6121c3e484850fae011427885b7088201f43e6828d0aa61bc43608a49085210b40bd814b03721e1c19689e5030e091c3ed83ab0ead01f624387c904ea09c423887d3090a1f5c38c847b0fa21f6402284f10b6e110413786e3025e1c8444f86f10d8227d43c381510c5e0dec3ed828b0bd61f3c17a811b05d20dfc487892700fa24a2097c7d9057e0adc19d8341072e1f2c3e7838111a104a64c4826f004223ca093c1530dc6061a022c045001a1f6208ec00d012220e2089c2710a9d043e17c8812821319c43c44107895a2c2a082c1df037205343c7879702362a02081c27504de145428f8517083a208207fc00d0b6e1fa445087a081f7046403f8a5c81f3046439640f583b203dc33480f5036e089c21987c281ef1bd431d86b102ca053c41440f583b2042a04ac07f02320252073c563001903962508a2481b309bc13880c50d19033e13a826f0e050336220816081970f0c12740b78bd61682059c4ed062102b606f88e68143146c59740978a522cda049c2d51469023622c889e810716f411c400d8afe0032017c269005d008e00e802280fb0b4424f407b85a62b52037c2d70c2101ae1358b64807309d413889bc801b01ac1ca800d00f627442528039057e0adc0078017042a083c5558a1d073a07bc102806f016202ea03dc08306aa01ac01c809100f601f439980e1042a0814194875114be1f1a03dc08d007201ec041808d001a01ac01c8091106e1d9c11f826703da07943c287b10d5e110423c86eb028e209203ec07d011b024c1ca85cd00d60244006808d048200e413381cf03de079439687ab012e2bac37982150c862cf426c409788821982049c06b072a0244006808d048200e404b861904ce07040f6809304ea09c422083af087a20a204bc00d00d60e54048808d048200e413381e50f5a09c413a84c5105201140f6885f029e07bc39783af039e20bc10a874d00c6251c323863d032e0592041c00d00d600e40488045072a09d413782710106023412080970fd220bc13381ed10be118404980a10f2d024e006806b072a024404682410072099c0f287ad03de1cbc02281ed10be073c417818d029a059431c82150c86024c3a640a1898a123c062409781060e542e687e7072a17340358091001a02341208039008a099c0f781e510d21cb43d5846315d61bcc10a864309b2024e0318946811b20dc2e68832810700340358039012201cc1ca827504e2143c04181ed042211c449a8267106e1c2c416879b047e08ec08385410a2e113c0a887670f8e0234088853d0f62075c1ad8092811b07b449c4083807201ec041800d00d600e40488395106e1c2c3c2851703c2118c04687b1012e1e6c49a81ef0e6615643798643042a251c0318750812f02441ca800d0e1620dc28b8785029a062c27f408d8a1e01ac01c81e50a76025a041c50f001a01ac01c809100e60e5403e8837022220943858785010624d43cd808d0f6214f404bc10704cd02360a3808d01270d2c399408d88b225ec44f4083904a20dc22c878503de079439987b1113e26640a386f9091a18f40b389730f3501f601c807b8b4203ea03ac3530221003603a835300ea0d24035809100e609c403d81a1001a044440087b1151a29d419f83570f0a20b4407873303a606ba03dc03900d607c407a4075807201ac0f88395012201d407a807c80eb)) (q (ReplayFast.packedGroup 6 0x1bcc03086bb01760df41ce858716ae17bc2b587c68033006402380390f06003413186a0808f02cc2208039009e00643c0877f0f0617343b581d7022e155437e866d001a220c04585ff0c0e1dbc43f81b10ce21ae4115811502321da43b687530e6e1c7412183b501522bc200cc01901661104027804700c620bc41a87ad0fd2074c235806d0fae00342db80f701ea19a410581b1022a1d32036c04f00c602cc00c80470fd211ac414882f05820aec0368837099212bc484406d809e018c41a800d105e17bc056881680c7011c00c80b30882013c13a827103c2018c1ca807d022e2ce437886f90dfa1964387863d0cda02140b281b7029a053c05c806d0bde041447f84c5014501b60a780190166013c01c807b08d601b441681730ae61efa05cc27504e217fc07c846b098a1e22042c0b30882013c00c804700c601f408b8b390dfa19b40f08039010a02e407680ce81f31f4c085882681db02cc22081e1009e0064023806300fa045c59c86f90c7a059405c80850de21c3c1ca80390bde0d5403dc1b7029609c43f8810700f5033e1ca827504e217fc1aa848f0f92131408440b9816611040278019008e018c03e811716721be431e81e10e4611ac2f4872a810b02cc0278019008e018c03e8117072a181c2fe854b048202143968727015b0be447f408588822ce437c863d03c2220c15d81ef02ca052c0e68085131101f60598019008e018c0f0844110621ebc3f5863508d61be4415863d0bd1018e22085b7001a1ebc3f5851d08d620ac0a78a7c808f09bc1388a568033011c01c804f0166122c00c82c104ea09c410a820b008a01f42ff40478072013c059848b0922110400c82c104ea09c403186bf008e1e0c3d78835028e130c2db8431023a081403ec4c502e9011e00685b7015a01f42508046815b255c4f189c10e8e0afc15b80c10172280405689ce80c700640078015002e207c41188210f5227642e688a100d2018c3fb834f0e5102ce01c80b3019d039e01c8783032e20c2072c737032e1d2a067c04f0072033c0668904819f09d4138843d0872060c4c440cd875e1dec413845f1051012e02588fe816709bc138884301b203140cb87e680fb01f40a387ab09421eba03ec78309421dfa028c92700a2234a00dc2c1001e005415d801704e20ddc00d84c880a7014c3bf81930fa9014e0cb81990edd013e01c826f04e224bc02782a9018a036448a80530fcd013e49780e7009d014e3f187a1032e051c25089e2809f00e43c188310f5e208c0cb81d30a4e051c26980cc809b2a4402640478f56130c417403980722c8c023800d0072054c02781f50ac605aa027c047001a01f430383e700a607cc01c807d009e09bc4c480210302292c4c380f90fa9014e0b48038809f02cc02981e7007219dc03e8047001a07d4303826f002a0aec498803f0042049402740538072054c02940b3964600e2029c26f00a624c2045c5490a9617fa029c021114e224c1378015057600fc01080ed009f27c44e98a0e80930124417804d8092209c222881e80931154221844b1041011e01c807d10620124023807d106200e40a982c105760134264808b009d013603e8831009a013e02787ea809b09c413a8039098a20ac137888300fa0aec1608047093a12b4418804d09021224411883500a616dc05987d90bde206417c812713c102ce0ee8a310de21b0458981b704b20464086873104a61d92029c249072a129419e8052809b09c413a8039098a20ac03e82bb0582011c24e883102a601340da8044809b09bc441827504e61694289855d106a112c4f789fb05f220641f3804c811709d413880b280a7054c00a8017008a0fb40f681330256022a023c07d106200e413a826f04e228ac4158047095e20e412489f500a6008452589f080a720c413784dd09ae0084507404f85ee23fa024c19916461f62023c07d106200e40a9890903321f640b981ed16ba1f14023811d107216dc26340478576005401f826f0a96011c0108a10808f22a44b580ed00a6277201cc07d05820aec01c84cd008e04742db8155019e012441887991056208c41c81910966110c2778a0305ee12243f54049858201f40aa80cf057600e42668047009200ec0278833105a1e6c09c8824809f01f401c82bb058213340238155019e012401d811d0b6e09bc2b5804f01ca209c40f8151096a040c1f589f3140a1c4c20286c481cb01f415d82c1007213340238155019e012401d804f0966281425089ff05ee1b7c24487e2809f1e543c98791095e04c2024c2c1023a0aec26685f9009e01243ca878f0f261e4425782f901c9012615d80150082043c41384b50091013e15d82c1099a20cc40d804f0f35055601c811d00fa28a42ff4139896204c62508a04819f11fc067403980720064160840e8097012c40a82f50fcd012e17b82f90fc100e651480388093012c4ff898b0092259a025c04b12fe016413188c880970144025410f857600540208191009e204c25889ff12fe012e0258958809f064415f82b705f227fc2588215073a1d241c289f8808f09d41388154807301f401d803911d20aec00a8041009e011c4bc404f85760054020804f119502ce23a843c807721b40c781910fa900e603e803b0071028e0878826807700341608275003209cc01d86070aba29540ba403b87ce003201cc2bb002a) (ReplayFast.packedGroup 6 0x232025c03900921f24025801b00a2003c038815d002e1232025c0390036014400780710fae09d4138816708e2119c3c3876f0fa2062c0a6851909fd012601c8062808b006c01c8051001e01c4006827504de110402584410fae20f43e8845b109900ee13a8a94803700e402487d5001a00ec00d8049105e01142208051072a00e42e28833108e06f40e2888302d6014a022c44104ea09c42858533009a0112024c01b0076110402883950072003413a827109d610ec4418847008a14cc5488048803700ec220805100e6003c006852b06a6159c55388470226036400d87e7089a1f9201dc05100e6003c01c807700ea1f4401d83490f9609e4596403b8072015403a879f033601dc3e8803b00a201cc1ca800f001a0b0415d843b0fae15d4517854103ae01ec3ab87cb04f21f2419e87cd01022a141d18aeb0b5a16c4378822504920a2454488df0f0e11d40a6876e80eb01dc01d805500a20e54007800d0bb6066444180750aea28bc423807b0a2a14ac3fe87ad0ec6074411581ab04421d3203ac051072a1724039800f007210ec1a4807480ef003429980168077003413a826f05de00e43ea800d001e01441ca8077105e17144198a2f0ec208ac086857500aa1eac0e8807300f61fec18b87e7067a20240408a8515d60e8c37e85b10cda092401d825080f701440078a4f001901de0288073001e0d2407e800d00a214ac2a4803904ea09bc1398a8d00a6220c286851280ab01440398395001e00e40068271033e14dc42380550faa20cc2e2882f06920d5c19f8a7306a61cb440487e7062e0d1453a877f104e053c02980fa80ab003429b819f108e01440398395001e00e4138843b06920cfc1a980550b92044440787f114ea0bdc416828d123101560078051069201cc01c82710f961f343e482f704f224643e8828d14ea1f4a025c5330835003e287800d001e00e40258055060d012e007800d0b260e5200bc27504de1072007c00f04420032007c039001e04fc0488986801f00e4006800f002e012c29a85910a5614dc1ca83f900ee01ec03e873f0f961e7c1c18069158101f6007801700ee14042ee85e30ffa1d343d68797070601a40c789a280f700e41fc800d0f9e1d143fa88170f4e04540ee85db012e205432185e30cce1e3c0c7864a809700e402587cf0e8a045407f80390f9e003413a826f04e616dc287858b108e15342a4881b1026205c11681dd04aa19a437a807b10221054220855a80f7146422285548097003413a827300fa012c01c800d072a01ec1ca8039001a030c2e180ca80fb00e40068051072a01cc2e5807d06a20d642878847035a032a03ec039001a01ee2e183f880ab15242a583f880a3003413a82730097143c2c5826f114621aa023c27504de1eb40a382ef1041011613a8273019a0e9c2a6801b0a66296a00dc27504e2006c21c4039842e003200cc07306ca0d4c3bc82790ee1003600c8039008a011c006811d0f06062c5298798808f011400c803904de09c4023844101b20aa4062819303161f243c485f702ce11443f2404793120aec00a803f0072006402280470f06012c13780d9004213c42b180510ede17b43c2807b12262bdc02a890e80f70e8c1d2812f0ee901463c185b7023e014408f878304de1e0428b81dd0aaa1bec35b83d500db015c45b4051874604bc3ba83a50f0a179c55987810eda089c2ab404b8b6e1ddc2fa85fb0f021dbc28b818f03ba15543b486f10cb205cc58a876c808f011400c81930316012c023805102ce1f4c2fd881280a31e3c2fd8786808f0064022818b009601440c985b700da1e1c2f685f7008e1e6c3cb81e10a2e2ce437886f90e1e18f4041875500f60e8c1d2812f0f1901ee2db85a3036e058a036c5b70032059c3e985ed0bee20b4414851716721bc438780830ebe01b458e81730f7d01b61d183a5025e201a028c79902ce20aa025c04b003201140c987d90bda20e42fd881900da17dc41a81e10b6e156c378870f00a101b61d183a9074a1d94097880c80a31f6458e82050f89012e02281930b6e006402885eb0bda179c3e787d703c2145c59c86f10df21bec31e86b70d82062c0c9878709821c642cc854509a209bc025806300da1f2423c87d107d6128c565861f05ca2b6436c806b0ade0dfc0b987b3033a18341b583d100b20f4a036c14f031609bc13882f502c6243c48c892907de0a2c35486cc80a301140c9805100c62b44022819300a2018c3ed856b0a8a16dc00c826f0bea1f5c28b8b390de601b423c8347067a1f441aa83e10f961f341f5872100fe2bf4091888906062242036c051008a064c13782710f920f9c14f8a4480c709bc13882a910c101460a780190bee011c107811700a1015602c88ea80a300642fb85b70ce61eb40f08b5e8097245c0108050808f083c2db80190bf617dc02380190bee17ec2db82bf056e09d4137801704c6081410a839d016201540948137070a0e0420e85390e85011e0a3820f0f621e9c3d68b4f0de61aec10a82190e750116451898e80330064022804700c6181c2b188430095018e00c8045008e0f9c350404f8e4a04643e54019841e0062023c0190072083c02940198072006407380b30882013c031811700a6011c3b581970f55011e102800d04c6085402380e480c71e040cb882e808f005c15f80b1001a16dc15b8af31142))) (q (q (ReplayFast.packedGroup 6 0x21941d082fb0362126424b830506022862038c8a311f5013e00188fe808b183c2ca403d8136036c09f4019852e1b4a001c0190006015c45188b68033000c451890e8007000c00c803b80ae230a018c15f080e052200cc053070e000c03a83e7006200642b189890a1e015403b82630276099407786a3156d00661f384e902da015c4c488b900c2013c459829d10a6006401e884b078a01c413e88bd05e6006a01cc0db156900c603a8003006201cc1f384e900ae05b40278853078a22f2017c3e501be098c06a40038006249a00bc297051d000e00b800309c62492001c003002e01340b68053005e0c4c1908a5901be2c344d88841017a25a2017c01700a6000c1c3804d02da0a8449283e704c60114490807f109e0c6c45d888d11ee236c064839b108224a4110802e8007014c0018313161a0e1a001c3871176005c0b6804d00a6098c42483e7008a01ec03a89250efa000c03e885112320f9c1318269111a23dc490803d00fe213c01c827f07e200ec425407f87060e04420822110b101f60b6804d124a23dc01e807d066a0264044883b14c22112001c67d11ee24844948407003e0d9c001407d8a12105a03dc2d905aa258a01cc30f0632098c2c58038808b05b40268852807b101c42a403b851a215a00bc0170063014c4c4850f070e015456d83e700621acc380856302b205fc12f401780a6005c5138386802f0a9c02980751312143c1c380550ac60f9c02282db06262c9401d8283153a1044005809d1442005c3518ae5024204b401e8257041101161c380550a1e262446d82a700fa0c3c03d81c3013a011203ec0550a1e262454e809d00f71a8c03d400394760f0400186d080f722ec48c892112520d9c16a80330a22183c382407580ea240a018c2a501320ccc018407580ea248a03bc26304422afa03ac057117d01ce2c9827a8037051400d405f80be22e2038c90900ae2312034c2db02ad019e26a868280cb0a8c161406381d2014a030c8c100ae241202fc05711f90156447888700ae21f2027c04f1181014e14f898c80a3235402b88ac809f057c459404d924a23fc0af88f6809700440554049838e29ac544404781821bda022c335006101061f183f48077142418a808680731694301400d801a0b1200dc00d1589006624a84e9053a109400c840702be05c42324019859a13845194017865e163c2c4805f0731002600482b10972052200ac0d3015d003e00e80bd006d0036022801b00a20e540078039001a006400a8353068e0d543fe85c5100228bc2f180b70eb21e2c4b682210269005600c80450036003c1e18039001a09bc138801506920d5c2f88365067e062402787250ee61fdc3f980c50326117403f846d14ba053c3fc40158032011400d8051072a003c00a87fd0b8a011c4004015808a143c007800d04de09cc1388535071e0cdc1a588470646018401d81190092023c31086090dfa19ac06280170a1e003442380450232076c2208015106e227c412401584de09c4522804500a20e542e2822d1016005448c805704a100560288395008a171400d801505760a34414816700822622024c04500a2012c1ca403b808a0144024839480330bfc022805100e60e54007803b00320d5c03b804d022217143f4827910410136007801b008f02dc4c440198076003c00c833f009a01dc02340498e5e1714399404785fe01140288073072a011c024811104f217143f4404d80a2003c006827304e215d4549404b8fd217143f84049808a076c17f850f00a201cc1ca800f001a09bc13888210fc604642e280c50222110451788470eba286c024401980760bfc022801b0a1e0144039800f001a09d4137827304e20d7c2a4852b0be20d942898847003215a42bc811103b2064c2a180470232012c3f18805018a110423680fb029e2072025c2790a4a1ed43ef819d05fa2b7430b861d0c1a18f41fd840302c1011e39182790e5100ee022800f06a60cf41aa803b03b60774397403b808a006c0288395001e0034023803b0a6601244108729100a066c08c85c500fe027c4128a0d0c2e28bc2f184410eba1e442728af9103900ee022801b00a20e5413a826f007617144108479082900ee00d850f001a211c01d84791049012629985370f5100ee287800d108e00ec412404784de09c402384410551011e0068047009201a403382210e3501260238525001a01243d6872f00ca087c3a64049808a143c0288395001a17142ac86fb0c120124025880f07261e92025c09500890126287800d0e3e0e4c39940478a4a0114287800d008e01242ac86fb0c12013442385370f4a012c38f404d80a20e5402285c5101e1ccc025c11913890126006821d0f59011e022801b00a200340d2804910161cbc08c807f15be011c3c0848709f5012629285590de6190c5aa404580360144039800f0072003403887d7008a012428a85350a6614dc3e587d10f3e09e40eb87c9067a0d542ac87cd0e421bcc03f806712962a1450680a1074604041be83e8809300e400d8051001e01c43eb8049009611e43e88519090e1dbc0f0846f0fa6143c00688470fb601141ca8347067a0d542ac87cb0f9a1c84378807f0d822a142cd861e8097012401c801b00a2003c03887d700e6003413782730f92012c3b7847b0fa209e43e5838f06460cdc1a580610f9a1c8403f811b150e) (ReplayFast.packedGroup 6 0x2200ec01d000100564c480010042005200ec01307c6261a00ac3130071001602980051311004e0808052800325f45888001004200e2002c0f107ba0154287802916a205f404e82610279000e0708044800300ec000802d002a00d4005801d01920b5403a83670006009c58d897d00662c443118a790e2203840fc86ff0dde005c288802a800725f400a80350002002c01982d5005a01d41b38b1103fe000c00b87050c1e14440158abd002601e2001c97d1622018c37f4001806a00540058001000a000c01d82d5007a12ec00186130c6625f400c801100762c44006816d000e101c00f8031107e05041058078800b25f40018011000200ec02182d500ea0d9c58883f7034600bc1ca84f1003200f4309860f0c66188c006801f006200140a0807903f207fc05380268007031c02380d1130d0006008831b004a01d401580490542285c14282c7057200ec001800b07ee125401f84a700021b5430a803700ba011a024c07500560b9c0088367002e09ac01d800305aa125401f83f70976002c024801900660f1c2cd8585009500fe16a82e700220d9c0058033078100d600a804d005600fc01d897d16221c5400b82d5009e009c01a83690a22183c0058047007b00f4006404f81a2014a01fc97d1622013438a801700560054016800b0076014c16b803307461c14307803f0a2101364be8b110302002c5a8829e8097195433c87170db212dc22285e0809313d4017403f86d200fa022c6ff002d010627d8040801f0b64007404389a2139c017404185220124581400389a22a3c001400985560004004403f80ea03ac0134007800e013201dc007124d00e6003890e805b001c46d402b800e24a2013c00711c900660038924802f001c48c4015800e2482008c00711fd003600388f6801722ec003c8a3000e01b400c40079146006402b88a30032262400588bd00b2261c00382f30306061443c80550081001e462800b117a001c451801900b2261c06f803b092a0b6c45c82dd04d6262427482cd01ae22bc01a831307c62bfa005c879114600644c4805500b2261c00688c50d460bcc00588bf06ce0f1401d82cd03022af40218011002603a455c88af03f2082c01c826500a21ad405f86cb0b0a1a9a006c8a30032262402c8987001a22bc00a80e901a607fc15e804b007d003600388a3003201644c388b9001622fc01d849506ce0f1416e826b131213a4166803507be1a0434f829d00c2003415a8017017e22b401c8a27002201bc35a401780760b341e288a3003213a41b380350d020a5c43c805513120e2c04982ff118e2a8c54e80510132027424d817d159900364518019000e22e401d82cd001622fc1e2849504d613a41b382dd006a1a0414e80610566189c14b83df0d3e19ec43b887b15ea014405f849b0d960e2c1c680e314a215c417f830506021974140866307ee22cc0a1842704d9002e00388b905ba21e4451801900aa262402c8987007613a457b8b5105e2002c0138177005622f416d83d9156200342cc8325118a2b6436d80690cea005c141402b9146006402c898713120bc4078802b16a200a443c8055005a0f3403988c6805b228c00c8059130e262457b801105e203c40158b51005221e402a804f06f222bc01a8369005a0604462402d800e228c00c8059130e26245a8817715ee002c07888b905ba09ac01d84e9059a019c03582970db22b641ee8599027a0efc02f40079312247c03d88bf0dfe228c00c805301d222bc1b682ed005a00ec27488c5092a001c27a8045005d001e03d88bf0dfe228c00c805301d222bc1b6803505be21e456d817701c20a5401d84e9059a0a8c59585a7064a108415784350db21b7400386250d5a029403880b5117a0194370407b9146006402c8b05116100ee451803b0033014c4c48019120201ec17981850306221c441804080f7241c48482e100a6262445a82cf006623ec00c890105b6135424a807b11fa09ac18983e301be2bfa03dc2ed0dfe2c1452180e11206238c383832111a900361b78b51001a0f6203bc3f30cdd01161e4806e8083037c020401991f60064029898905e622d402288e306d20b2c55e81810022010c07086ed00722352022c98905e62b3c0294019921223ec45a8989120e01dc471805300322c140224019921222d44c4890700ee238c02984d5120601ec0288019008901ee4818909120e01ec022c8fd04d60114478407b878a0da426a8495005a0bb4352859b121600bc51384f480ef2624484805301d21bfc47e80771206034c079407780a6125445a803305962bb430780d10e0a0142039c6bd04ed006616f8018808b007c060804480e30b7c1e283ac80330f1437f80e1152e10dc31383250d120064595406f8b361a9202fc9d5077901161ef8044809f098412e81cc807b007c01b402f8006241c029803d00ea013c16f800312160f9c017805f12aa0f144518951054201bc49b89890dfe2cac07080e9064a10dc4a0405f8006242c1f3803d00ea013c16f805f054201bc02889890dfe2cac48080e101d20c941e284a911c501be15080db142e009404d831b156a0ad41428363002211a4149405f800601c201ec003116a01d40278003121601c403980331216098c08083e700be00f44808885110225740288367078a01dc0308abf0afe01ba03bc3c506ce09ac16f84e1053a)) (q (ReplayFast.packedGroup 3 0xdb438382c900b5002616d82ad050e104c0204007802a00044c4802100720b6c009898715f6009c005801100760b640198005008601d4003801704d60b8c1988aff0c1e0374007802c800f00540008989004200e416d8013130e2bec001802b001600ec03b8019000e1b5430a800f142e00b2003c00b002200ec16c80050086129c203800c800700044c4802100720b6c005803b05b2004c4c3800500ea005424a801d15f6009c003802d00461c1c1358002800f0074002807505ce00ec24a80011312008401c82db0016004416c8013130e00cc021850f00aa0054156828701ba29042bb83f715fe00341b88413000e) (q (ReplayFast.packedGroup 1 0x2624001802b05e60004010803905b6002c01d82d90026261c00280750a1e015400a8afb004e001c2498b0f06e20dcc0c0801b001a00b456d8008801b) (ReplayFast.packedGroup 0 0x4009898707c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19438 : (runProg 6 (evenMask 217) (s19438,get4 s19438 0) p19438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h68 h85 h86 h94 h104 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u94 (R u86 (R u85 Z1123 85) 86) 94)
  have u82 := (R u94 (R u86 (R u85 Z1126 85) 86) 94)
  have u70 := (R u94 (R u86 (R u85 Z1129 85) 86) 94)
  have u118 := (R u94 (R u86 (R u85 Z1130 85) 86) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s19438 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u94 Z1483 94),(R (R Z7675 u88 88) u118 118),(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2548,Z3313⟩,⟨⟨(R u27 Z531 27),(R (R (R Z5981 u4 4) u68 68) u88 88),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1759,Z2689,Z3670⟩,⟨⟨Z777,(R (R (R Z6823 u4 4) u68 68) u88 88),Z777,Z777⟩,Z2124,(R u57 Z2924 57),Z3868⟩,⟨⟨(R u85 Z1190 85),(R Z7129 u104 104),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2341,Z3160,Z4304⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z7810 u104 104),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,Z2594,Z3439⟩,⟨⟨Z618,(R Z6538 u104 104),Z618,Z618⟩,(R u108 Z1846 108),Z2764,Z3743⟩,⟨⟨Z804,(R (R (R Z6857 u4 4) u68 68) u104 104),Z804,Z804⟩,Z2161,(R u57 Z2952 57),Z4080⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7209 u82 82),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2381,Z3233,Z4432⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z5084,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,(R u91 Z1586 91),Z2647,Z3563⟩,⟨⟨Z680,(R (R (R Z6727 u4 4) u68 68) u70 70),Z680,Z680⟩,(R u101 Z1899 101),Z2841,Z3784⟩,⟨⟨Z830,(R (R Z6920 u70 70) u88 88),Z830,Z830⟩,(R u108 Z2256 108),(R u57 (R u27 Z3003 27) 57),Z4152⟩,⟨⟨(R u91 Z1380 91),(R (R Z7340 u88 88) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2433,Z3269,Z4500⟩⟩,⟨⟨⟨Z459,Z5671,Z459,Z459⟩,(R u94 Z1644 94),Z2666,Z3596⟩,⟨⟨Z724,(R (R Z6764 u4 4) u68 68),Z724,Z724⟩,(R u37 Z1961 37),Z2871,Z3824⟩,⟨⟨(R Z1012 u4 4),(R Z7003 u70 70),(R Z1012 u4 4),(R Z1012 u4 4)⟩,(R u108 Z2274 108),(R u108 Z3094 108),Z4240⟩,⟨⟨(R u27 Z1403 27),(R (R (R Z7504 u82 82) u88 88) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u108 Z2473 108),Z3285,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4636,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z7737,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,Z2557,Z3337⟩,⟨⟨(R u91 Z557 91),(R (R Z5989 u4 4) u68 68),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1765,Z2693,Z3692⟩,⟨⟨Z783,(R (R (R Z6827 u4 4) u68 68) u88 88),Z783,Z783⟩,(R Z2140 u44 44),(R u121 Z2933 121),Z3876⟩,⟨⟨Z1206,(R (R Z7149 u104 104) u118 118),Z1206,Z1206⟩,Z2348,Z3187,Z4384⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4700,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u27 Z1558 27),Z2615,Z3449⟩,⟨⟨Z647,(R Z6702 u118 118),Z647,Z647⟩,(R (R Z1867 u68 68) u104 104),(R Z2777 u22 22),Z3750⟩,⟨⟨Z810,(R (R (R Z6861 u4 4) u68 68) u104 104),Z810,Z810⟩,(R Z2193 u44 44),(R u57 Z2956 57),Z4100⟩,⟨⟨(R Z1330 u30 30),Z7253,(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2392,Z3246,Z4448⟩⟩,⟨⟨⟨(R u8 Z356 8),Z5369,(R u8 Z356 8),(R u8 Z356 8)⟩,(R u91 Z1597 91),Z2651,Z3569⟩,⟨⟨Z689,(R (R Z6733 u4 4) u68 68),Z689,Z689⟩,(R u37 Z1906 37),Z2853,Z3792⟩,⟨⟨(R Z906 u22 22),(R Z6937 u70 70),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u108 Z2261 108),(R u121 (R u91 Z3029 91) 121),Z4172⟩,⟨⟨(R u91 Z1388 91),(R (R Z7426 u88 88) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2443,Z3273,Z4516⟩⟩,⟨⟨⟨Z478,Z5767,Z478,Z478⟩,(R u37 (R u1 Z1666 1) 37),Z2675,Z3616⟩,⟨⟨Z752,(R (R (R Z6781 u4 4) u68 68) u88 88),Z752,Z752⟩,(R u101 Z1995 101),Z2875,Z3835⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u88 88),(R (R Z7015 u70 70) u104 104),(R (R (R Z1036 u68 68) u82 82) u88 88),(R (R (R Z1036 u68 68) u82 82) u88 88)⟩,(R u37 Z2285 37),Z3105,Z4260⟩,⟨⟨(R u91 Z1423 91),(R (R Z7528 u82 82) u118 118),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2485 u104 104),Z3297,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1538 94),(R Z7746 u104 104),(R u94 Z1538 94),(R u94 Z1538 94)⟩,Z2570,Z3376⟩,⟨⟨(R Z588 u44 44),(R (R Z6005 u4 4) u68 68),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1813,Z2699,Z3715⟩,⟨⟨Z789,(R (R Z6842 u4 4) u68 68),Z789,Z789⟩,Z2148,(R u121 Z2942 121),Z3881⟩,⟨⟨(R u8 Z1211 8),Z7179,(R u8 Z1211 8),(R u8 Z1211 8)⟩,Z2368,(R u94 Z3197 94),Z4400⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4716,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1565 27),Z2623,Z3491⟩,⟨⟨(R Z669 u69 69),(R (R (R Z6716 u4 4) u68 68) u70 70),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 Z1883 37),Z2813,Z3756⟩,⟨⟨Z819,(R (R Z6898 u70 70) u118 118),Z819,Z819⟩,(R u108 Z2203 108),(R u121 Z2976 121),Z4116⟩,⟨⟨(R u27 Z1363 27),(R Z7271 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2414,Z3260,Z4468⟩⟩,⟨⟨⟨(R u8 Z363 8),Z5393,(R u8 Z363 8),(R u8 Z363 8)⟩,(R Z1627 u30 30),Z2656,Z3575⟩,⟨⟨Z698,(R (R Z6742 u4 4) u68 68),Z698,Z698⟩,(R u37 Z1911 37),Z2859,Z3813⟩,⟨⟨(R u27 Z954 27),(R (R Z6972 u70 70) u88 88),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2265 108),Z3052,Z4188⟩,⟨⟨(R u27 Z1395 27),Z7447,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2456 u44 44),Z3277,Z4532⟩⟩,⟨⟨⟨Z507,Z5785,Z507,Z507⟩,(R u101 (R u65 Z1698 65) 101),Z2680,Z3635⟩,⟨⟨Z759,(R (R (R (R Z6794 u4 4) u68 68) u82 82) u88 88),Z759,Z759⟩,(R u101 Z1999 101),Z2890,Z3858⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u88 88),Z7058,(R (R (R Z1041 u68 68) u82 82) u88 88),(R (R (R Z1041 u68 68) u82 82) u88 88)⟩,(R u101 Z2307 101),(R u57 Z3112 57),Z4276⟩,⟨⟨(R u91 Z1427 91),(R (R Z7649 u88 88) u118 118),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2516 121),Z3301,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4668,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1542 94),(R Z7774 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R (R Z2590 u82 82) u118 118),Z3433⟩,⟨⟨(R u108 Z598 108),Z6196,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1819,(R u37 Z2708 37),Z3721⟩,⟨⟨(R u8 Z794 8),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u8 Z794 8),(R u8 Z794 8)⟩,(R u108 Z2157 108),(R u57 Z2948 57),Z3930⟩,⟨⟨(R u8 Z1221 8),Z7193,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2377,Z3211,Z4416⟩⟩,⟨⟨⟨Z300,Z4732,Z300,Z300⟩,(R u27 Z1572 27),Z2641,Z3509⟩,⟨⟨Z673,(R (R (R Z6722 u4 4) u68 68) u70 70),Z673,Z673⟩,(R u101 Z1891 101),Z2829,Z3763⟩,⟨⟨Z826,(R Z6907 u70 70),Z826,Z826⟩,(R u108 Z2252 108),(R u121 Z2980 121),Z4136⟩,⟨⟨(R u27 Z1374 27),Z7282,(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2429,Z3265,Z4484⟩⟩,⟨⟨⟨(R u8 Z373 8),Z5413,(R u8 Z373 8),(R u8 Z373 8)⟩,Z1631,Z2661,Z3589⟩,⟨⟨(R u94 Z707 94),(R (R Z6755 u4 4) u68 68),(R u94 Z707 94),(R u94 Z707 94)⟩,(R u37 Z1915 37),Z2867,Z3820⟩,⟨⟨(R u91 Z980 91),(R (R Z6980 u70 70) u88 88),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2269 108),(R Z3076 u44 44),Z4220⟩,⟨⟨(R u27 Z1399 27),(R Z7464 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2465,Z3281,Z4548⟩⟩,⟨⟨⟨Z511,(R (R (R Z5954 u4 4) u68 68) u70 70),Z511,Z511⟩,Z1726,Z2685,Z3663⟩,⟨⟨Z773,(R (R (R Z6802 u4 4) u68 68) u82 82),Z773,Z773⟩,(R u8 Z2031 8),(R (R Z2910 u88 88) u104 104),Z3862⟩,⟨⟨Z1154,(R (R Z7110 u88 88) u104 104),Z1154,Z1154⟩,(R u101 Z2317 101),(R u121 Z3138 121),Z4292⟩,⟨⟨Z1447,(R (R Z7661 u88 88) u104 104),Z1447,Z1447⟩,Z2542,Z3309,Z4604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4624,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u94 Z1527 94),(R Z7683 u88 88),(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2551,Z3314⟩,⟨⟨(R u91 Z544 91),(R (R (R Z5982 u4 4) u68 68) u88 88),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1760,Z2690,Z3689⟩,⟨⟨Z778,(R (R (R Z6824 u4 4) u68 68) u88 88),Z778,Z778⟩,Z2135,(R u57 Z2929 57),Z3873⟩,⟨⟨Z1193,Z7131,Z1193,Z1193⟩,Z2342,Z3170,Z4308⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4688,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1549 94),(R Z7811 u104 104),(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2598,Z3441⟩,⟨⟨Z621,(R Z6540 u104 104),Z621,Z621⟩,Z1847,Z2770,Z3746⟩,⟨⟨Z806,(R (R (R Z6858 u4 4) u68 68) u104 104),Z806,Z806⟩,Z2168,(R u57 Z2953 57),Z4084⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7232 u88 88),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2382,Z3234,Z4436⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z5156,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,(R u91 Z1591 91),Z2648,Z3564⟩,⟨⟨Z682,(R (R (R (R Z6728 u4 4) u68 68) u70 70) u118 118),Z682,Z682⟩,(R u101 Z1901 101),Z2847,Z3786⟩,⟨⟨(R u1 Z840 1),(R Z6922 u70 70),(R u1 Z840 1),(R u1 Z840 1)⟩,(R u108 Z2257 108),(R u57 (R u27 Z3012 27) 57),Z4156⟩,⟨⟨(R u91 Z1381 91),Z7356,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2435,Z3270,Z4504⟩⟩,⟨⟨⟨Z471,Z5716,Z471,Z471⟩,(R u94 Z1648 94),Z2667,Z3613⟩,⟨⟨Z740,(R (R (R Z6767 u4 4) u68 68) u88 88),Z740,Z740⟩,(R u37 Z1969 37),Z2872,Z3828⟩,⟨⟨(R Z1013 u4 4),(R (R Z7010 u70 70) u104 104),(R Z1013 u4 4),(R Z1013 u4 4)⟩,(R u108 Z2275 108),(R u108 Z3095 108),Z4244⟩,⟨⟨(R u27 Z1404 27),(R (R (R Z7509 u82 82) u88 88) u118 118),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u108 Z2474 108),Z3292,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4640,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z7738 u118 118),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,Z2560,Z3339⟩,⟨⟨Z560,(R (R Z5993 u4 4) u68 68),Z560,Z560⟩,Z1771,Z2695,Z3707⟩,⟨⟨Z784,(R (R (R Z6828 u4 4) u68 68) u88 88),Z784,Z784⟩,(R Z2141 u44 44),(R u121 Z2934 121),Z3878⟩,⟨⟨(R u8 Z1207 8),(R Z7150 u104 104),(R u8 Z1207 8),(R u8 Z1207 8)⟩,Z2351,(R u94 Z3188 94),Z4388⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4704,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1559 27),Z2616,Z3456⟩,⟨⟨(R Z665 u69 69),(R (R (R Z6713 u4 4) u68 68) u70 70),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 Z1874 37),(R Z2779 u22 22),Z3752⟩,⟨⟨Z813,(R (R (R Z6862 u4 4) u68 68) u104 104),Z813,Z813⟩,(R Z2194 u44 44),(R u121 Z2973 121),Z4104⟩,⟨⟨Z1331,(R Z7254 u118 118),Z1331,Z1331⟩,Z2401,Z3251,Z4456⟩⟩,⟨⟨⟨(R u8 Z357 8),Z5378,(R u8 Z357 8),(R u8 Z357 8)⟩,(R u91 Z1598 91),Z2652,Z3570⟩,⟨⟨(R Z692 u30 30),(R (R (R Z6736 u4 4) u68 68) u88 88),(R Z692 u30 30),(R Z692 u30 30)⟩,(R u37 Z1907 37),Z2855,Z3794⟩,⟨⟨Z936,(R (R Z6938 u70 70) u104 104),Z936,Z936⟩,(R u108 Z2262 108),(R u121 (R u91 Z3038 91) 121),Z4176⟩,⟨⟨(R u91 Z1389 91),(R Z7428 u88 88),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2445,Z3274,Z4520⟩⟩,⟨⟨⟨Z501,Z5773,Z501,Z501⟩,(R u37 (R u1 Z1672 1) 37),Z2676,Z3618⟩,⟨⟨Z754,(R (R Z6783 u4 4) u68 68),Z754,Z754⟩,(R u101 Z1996 101),Z2877,Z3837⟩,⟨⟨(R (R Z1037 u82 82) u88 88),(R (R Z7034 u70 70) u118 118),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,(R u37 Z2287 37),(R u57 Z3106 57),Z4264⟩,⟨⟨(R u91 Z1424 91),(R Z7643 u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u57 Z2490 57),Z3298,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 Z1539 94),Z7759,(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2581,Z3378⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R (R Z6018 u4 4) u68 68) u118 118),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,Z1814,Z2700,Z3716⟩,⟨⟨Z790,(R (R Z6843 u4 4) u68 68),Z790,Z790⟩,(R u108 Z2154 108),(R u121 Z2945 121),Z3883⟩,⟨⟨(R u8 Z1218 8),Z7182,(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2371,(R u94 Z3200 94),Z4404⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4720,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u27 Z1566 27),Z2626,Z3495⟩,⟨⟨(R Z670 u69 69),(R (R (R (R Z6717 u4 4) u68 68) u70 70) u82 82),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 Z1888 37),Z2815,Z3757⟩,⟨⟨Z822,(R Z6901 u70 70),Z822,Z822⟩,(R u108 Z2205 108),(R u121 Z2977 121),Z4120⟩,⟨⟨(R u27 Z1364 27),Z7278,(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2415,Z3262,Z4472⟩⟩,⟨⟨⟨(R u8 Z367 8),Z5399,(R u8 Z367 8),(R u8 Z367 8)⟩,(R Z1628 u30 30),Z2657,Z3577⟩,⟨⟨(R u94 Z700 94),(R (R (R Z6745 u4 4) u68 68) u118 118),(R u94 Z700 94),(R u94 Z700 94)⟩,(R u37 Z1912 37),Z2860,Z3816⟩,⟨⟨(R u91 Z967 91),(R (R (R Z6974 u70 70) u88 88) u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2266 108),(R Z3073 u44 44),Z4192⟩,⟨⟨(R u27 Z1396 27),(R Z7450 u118 118),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2458 u44 44),Z3278,Z4536⟩⟩,⟨⟨⟨Z508,Z5788,Z508,Z508⟩,(R u101 (R u65 Z1703 65) 101),Z2682,Z3641⟩,⟨⟨Z765,(R (R (R Z6796 u4 4) u68 68) u82 82),Z765,Z765⟩,(R u101 Z2000 101),(R (R Z2907 u88 88) u118 118),Z3859⟩,⟨⟨(R u86 (R u85 Z1070 85) 86),Z7078,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,(R u101 Z2310 101),(R u57 Z3118 57),Z4280⟩,⟨⟨(R u91 Z1428 91),(R Z7650 u88 88),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2529 121),Z3303,Z4592⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4672,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z7789,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,(R Z2591 u82 82),Z3434⟩,⟨⟨(R u108 Z604 108),Z6254,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1821,(R u101 (R u85 Z2742 85) 101),Z3722⟩,⟨⟨(R u8 Z795 8),(R (R Z6850 u4 4) u68 68),(R u8 Z795 8),(R u8 Z795 8)⟩,(R u108 Z2158 108),(R u57 Z2949 57),Z4052⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7194 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2378,Z3219,Z4420⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4948,(R u8 Z308 8),(R u8 Z308 8)⟩,(R u91 Z1580 91),Z2642,Z3510⟩,⟨⟨Z675,(R (R (R (R Z6723 u4 4) u68 68) u70 70) u104 104),Z675,Z675⟩,(R u101 Z1894 101),Z2830,Z3769⟩,⟨⟨(R Z827 u72 72),(R Z6911 u70 70),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u108 Z2253 108),(R u121 Z2981 121),Z4140⟩,⟨⟨(R u27 Z1377 27),(R Z7287 u118 118),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2430,Z3266,Z4488⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5529,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1632 u30 30),Z2662,Z3591⟩,⟨⟨(R u94 Z709 94),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u94 Z709 94),(R u94 Z709 94)⟩,(R u101 Z1936 101),Z2868,Z3821⟩,⟨⟨Z985,(R (R Z6993 u70 70) u104 104),Z985,Z985⟩,(R u108 Z2270 108),(R Z3077 u44 44),Z4228⟩,⟨⟨(R u27 Z1400 27),Z7485,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u108 Z2467 108),Z3282,Z4552⟩⟩,⟨⟨⟨Z512,(R (R (R Z5955 u4 4) u68 68) u70 70),Z512,Z512⟩,Z1735,Z2686,Z3665⟩,⟨⟨Z774,(R (R (R Z6819 u4 4) u68 68) u88 88),Z774,Z774⟩,Z2032,(R (R (R Z2911 u88 88) u104 104) u118 118),Z3863⟩,⟨⟨Z1155,(R Z7114 u88 88),Z1155,Z1155⟩,(R u101 Z2322 101),(R u121 Z3144 121),Z4296⟩,⟨⟨(R (R Z1469 u21 21) u30 30),(R (R Z7663 u88 88) u104 104),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,Z2544,Z3310,Z4608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4628,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z7685 u88 88) u118 118),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,Z2553,Z3315⟩,⟨⟨(R u91 Z546 91),(R (R (R Z5983 u4 4) u68 68) u88 88),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1762,Z2691,Z3690⟩,⟨⟨(R u8 Z779 8),(R (R (R Z6825 u4 4) u68 68) u88 88),(R u8 Z779 8),(R u8 Z779 8)⟩,Z2136,(R u121 Z2931 121),Z3874⟩,⟨⟨Z1194,Z7133,Z1194,Z1194⟩,Z2345,Z3172,Z4312⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4692,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1553,(R (R Z7815 u104 104) u118 118),Z1553,Z1553⟩,Z2600,Z3443⟩,⟨⟨Z640,Z6556,Z640,Z640⟩,(R u108 Z1852 108),(R Z2775 u22 22),Z3747⟩,⟨⟨Z807,(R (R (R Z6859 u4 4) u68 68) u104 104),Z807,Z807⟩,Z2170,(R u57 Z2954 57),Z4088⟩,⟨⟨Z1307,Z7248,Z1307,Z1307⟩,Z2388,Z3239,Z4440⟩⟩,⟨⟨⟨(R Z352 u69 69),Z5204,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u91 Z1592 91),Z2649,Z3566⟩,⟨⟨Z684,(R (R (R Z6729 u4 4) u68 68) u70 70),Z684,Z684⟩,(R u101 (R Z1904 u69 69) 101),Z2850,Z3787⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z6926 u70 70),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u108 Z2259 108),(R u57 (R u27 Z3014 27) 57),Z4164⟩,⟨⟨(R u91 Z1384 91),Z7364,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2437,Z3271,Z4508⟩⟩,⟨⟨⟨Z472,Z5734,Z472,Z472⟩,Z1651,Z2670,Z3614⟩,⟨⟨Z747,(R (R (R Z6771 u4 4) u68 68) u104 104),Z747,Z747⟩,(R u37 Z1970 37),Z2873,Z3830⟩,⟨⟨(R Z1014 u4 4),(R (R (R Z7013 u70 70) u104 104) u118 118),(R Z1014 u4 4),(R Z1014 u4 4)⟩,Z2276,(R u108 Z3097 108),Z4248⟩,⟨⟨(R u91 Z1421 91),(R Z7525 u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2477,Z3293,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z7744 u104 104),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,Z2563,Z3341⟩,⟨⟨(R Z586 u4 4),(R (R (R Z5998 u4 4) u68 68) u104 104),(R Z586 u4 4),(R Z586 u4 4)⟩,Z1773,Z2697,Z3708⟩,⟨⟨(R u8 Z785 8),(R (R Z6839 u4 4) u68 68),(R u8 Z785 8),(R u8 Z785 8)⟩,(R u108 Z2144 108),(R u121 Z2939 121),Z3879⟩,⟨⟨Z1208,Z7173,Z1208,Z1208⟩,Z2353,(R u94 Z3194 94),Z4392⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4708,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z1560 27),Z2618,Z3460⟩,⟨⟨(R Z666 u69 69),(R (R (R Z6714 u4 4) u68 68) u70 70),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u37 Z1876 37),Z2806,Z3754⟩,⟨⟨Z815,(R (R Z6877 u4 4) u68 68),Z815,Z815⟩,(R Z2195 u44 44),(R u121 Z2974 121),Z4108⟩,⟨⟨(R u94 Z1352 94),Z7259,(R u94 Z1352 94),(R u94 Z1352 94)⟩,Z2404,Z3258,Z4460⟩⟩,⟨⟨⟨(R u8 Z361 8),Z5381,(R u8 Z361 8),(R u8 Z361 8)⟩,Z1606,Z2654,Z3572⟩,⟨⟨(R Z694 u30 30),(R (R Z6739 u4 4) u68 68),(R Z694 u30 30),(R Z694 u30 30)⟩,(R u37 Z1908 37),Z2856,Z3810⟩,⟨⟨(R u27 Z941 27),(R Z6940 u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2263 108),(R u121 (R u91 Z3040 91) 121),Z4180⟩,⟨⟨(R u91 Z1393 91),(R Z7430 u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2449,Z3275,Z4524⟩⟩,⟨⟨⟨Z504,Z5778,Z504,Z504⟩,(R u37 (R u1 Z1678 1) 37),Z2678,Z3619⟩,⟨⟨Z755,(R (R (R Z6785 u4 4) u68 68) u104 104),Z755,Z755⟩,(R u101 Z1997 101),Z2879,Z3841⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u88 88),Z7043,(R (R (R Z1038 u68 68) u82 82) u88 88),(R (R (R Z1038 u68 68) u82 82) u88 88)⟩,(R u37 Z2291 37),(R u57 Z3110 57),Z4268⟩,⟨⟨(R u91 Z1425 91),(R (R Z7644 u88 88) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u57 Z2493 57),Z3299,Z4585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4660,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z7763 u118 118),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,(R Z2588 u118 118),Z3380⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z6064 u70 70),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,Z1817,(R u37 Z2703 37),Z3718⟩,⟨⟨(R u8 Z791 8),(R (R Z6844 u4 4) u68 68),(R u8 Z791 8),(R u8 Z791 8)⟩,(R u108 Z2155 108),Z2946,Z3886⟩,⟨⟨Z1219,Z7184,Z1219,Z1219⟩,Z2374,(R u94 Z3203 94),Z4408⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4724,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u27 Z1570 27),Z2627,Z3496⟩,⟨⟨Z671,(R (R (R (R Z6719 u4 4) u68 68) u70 70) u88 88),Z671,Z671⟩,(R u101 Z1889 101),Z2824,Z3760⟩,⟨⟨(R Z824 u72 72),(R Z6902 u70 70),(R Z824 u72 72),(R Z824 u72 72)⟩,Z2222,(R u121 Z2978 121),Z4124⟩,⟨⟨(R u27 Z1365 27),Z7279,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2418,Z3263,Z4476⟩⟩,⟨⟨⟨(R u8 Z368 8),Z5404,(R u8 Z368 8),(R u8 Z368 8)⟩,(R Z1629 u30 30),Z2658,Z3578⟩,⟨⟨Z701,(R (R (R Z6752 u4 4) u68 68) u88 88),Z701,Z701⟩,(R u37 Z1913 37),Z2862,Z3817⟩,⟨⟨(R u91 Z971 91),(R (R Z6976 u70 70) u88 88),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2267 108),Z3074,Z4200⟩,⟨⟨(R u27 Z1397 27),Z7455,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2460 u44 44),Z3279,Z4540⟩⟩,⟨⟨⟨Z509,Z5829,Z509,Z509⟩,(R u101 (R u65 Z1704 65) 101),Z2683,Z3645⟩,⟨⟨Z768,(R (R (R Z6797 u4 4) u68 68) u82 82),Z768,Z768⟩,(R u8 Z2029 8),(R (R (R Z2908 u88 88) u104 104) u118 118),Z3860⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z7085 u82 82),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u101 Z2311 101),(R u121 Z3132 121),Z4284⟩,⟨⟨(R u91 Z1429 91),(R Z7655 u88 88),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2537,Z3307,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4676,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z7803 u104 104),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,(R (R Z2592 u82 82) u118 118),Z3436⟩,⟨⟨(R u108 Z610 108),(R Z6363 u82 82),(R u108 Z610 108),(R u108 Z610 108)⟩,Z1824,(R u101 (R u85 Z2745 85) 101),Z3724⟩,⟨⟨Z796,(R (R Z6851 u4 4) u68 68),Z796,Z796⟩,(R u108 Z2159 108),(R u57 Z2950 57),Z4060⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7196,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2379,Z3220,Z4424⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5020,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R u91 Z1584 91),Z2644,Z3512⟩,⟨⟨Z676,(R (R (R Z6725 u4 4) u68 68) u70 70),Z676,Z676⟩,(R u101 Z1895 101),Z2837,Z3780⟩,⟨⟨(R Z828 u72 72),(R Z6913 u70 70),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u108 Z2254 108),(R u121 Z2982 121),Z4144⟩,⟨⟨(R u91 Z1378 91),Z7298,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2431,Z3267,Z4492⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5550,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 Z1635 94),Z2663,Z3593⟩,⟨⟨Z710,(R (R Z6758 u4 4) u68 68),Z710,Z710⟩,(R u37 Z1959 37),Z2869,Z3822⟩,⟨⟨Z989,(R Z6995 u70 70),Z989,Z989⟩,(R u108 Z2271 108),(R u108 Z3090 108),Z4232⟩,⟨⟨(R u27 Z1401 27),(R Z7486 u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u108 Z2468 108),Z3283,Z4556⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R (R Z5956 u4 4) u68 68) u70 70),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1750,Z2687,Z3666⟩,⟨⟨Z775,(R (R (R Z6820 u4 4) u68 68) u88 88),Z775,Z775⟩,(R u57 Z2067 57),(R u57 Z2916 57),Z3864⟩,⟨⟨(R u85 Z1186 85),(R (R Z7115 u88 88) u118 118),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2329,Z3155,Z4299⟩,⟨⟨(R Z1470 u30 30),(R (R (R Z7664 u88 88) u104 104) u118 118),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2545,Z3311,Z4612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u94 Z1529 94),Z7735,(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2554,Z3316⟩,⟨⟨(R u91 Z548 91),(R (R (R Z5984 u4 4) u68 68) u88 88),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1763,Z2692,Z3691⟩,⟨⟨Z780,(R (R (R (R Z6826 u4 4) u68 68) u88 88) u118 118),Z780,Z780⟩,(R Z2138 u44 44),(R u121 Z2932 121),Z3875⟩,⟨⟨(R Z1199 u88 88),(R Z7148 u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2346,(R Z3181 u30 30),Z4380⟩⟩,⟨⟨⟨Z88,Z4696,Z88,Z88⟩,(R u27 Z1554 27),Z2606,Z3446⟩,⟨⟨Z643,(R Z6560 u118 118),Z643,Z643⟩,(R u108 Z1858 108),(R Z2776 u22 22),Z3749⟩,⟨⟨Z809,(R (R (R (R Z6860 u4 4) u68 68) u104 104) u118 118),Z809,Z809⟩,Z2181,(R u57 Z2955 57),Z4096⟩,⟨⟨(R Z1329 u30 30),Z7251,(R Z1329 u30 30),(R Z1329 u30 30)⟩,Z2389,Z3245,Z4444⟩⟩,⟨⟨⟨(R u8 Z355 8),Z5276,(R u8 Z355 8),(R u8 Z355 8)⟩,(R u91 Z1596 91),Z2650,Z3568⟩,⟨⟨Z686,(R (R (R Z6730 u4 4) u68 68) u70 70),Z686,Z686⟩,Z1905,Z2852,Z3789⟩,⟨⟨Z898,(R Z6936 u70 70),Z898,Z898⟩,(R u108 Z2260 108),(R u57 (R u27 Z3015 27) 57),Z4168⟩,⟨⟨(R u91 Z1387 91),(R Z7401 u82 82),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2438,Z3272,Z4512⟩⟩,⟨⟨⟨Z475,Z5760,Z475,Z475⟩,(R Z1657 u88 88),Z2674,Z3615⟩,⟨⟨Z749,(R (R Z6773 u4 4) u68 68),Z749,Z749⟩,(R u37 Z1972 37),Z2874,Z3833⟩,⟨⟨(R Z1015 u4 4),(R (R Z7014 u70 70) u104 104),(R Z1015 u4 4),(R Z1015 u4 4)⟩,(R u37 Z2278 37),Z3100,Z4252⟩,⟨⟨(R u91 Z1422 91),(R Z7526 u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u108 Z2480 108),Z3295,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4648,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z7745 u104 104) u118 118),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,Z2565,Z3372⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R (R Z6000 u4 4) u68 68) u104 104),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,Z1787,Z2698,Z3713⟩,⟨⟨Z787,(R (R (R Z6840 u4 4) u68 68) u104 104),Z787,Z787⟩,(R u108 Z2145 108),(R u121 Z2940 121),Z3880⟩,⟨⟨(R u8 Z1209 8),Z7178,(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2367,Z3196,Z4396⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4712,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u27 Z1564 27),Z2619,Z3465⟩,⟨⟨(R Z668 u69 69),(R (R (R Z6715 u4 4) u68 68) u70 70),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u37 Z1880 37),Z2811,Z3755⟩,⟨⟨Z816,(R Z6891 u70 70),Z816,Z816⟩,(R u108 Z2201 108),(R u121 Z2975 121),Z4112⟩,⟨⟨(R Z1357 u82 82),(R Z7266 u104 104),(R Z1357 u82 82),(R Z1357 u82 82)⟩,Z2406,Z3259,Z4464⟩⟩,⟨⟨⟨(R u8 Z362 8),Z5386,(R u8 Z362 8),(R u8 Z362 8)⟩,Z1626,Z2655,Z3574⟩,⟨⟨(R Z695 u30 30),(R (R (R Z6740 u4 4) u68 68) u104 104),(R Z695 u30 30),(R Z695 u30 30)⟩,(R u37 Z1909 37),Z2858,Z3811⟩,⟨⟨(R u27 Z945 27),(R (R Z6949 u70 70) u82 82),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2264 108),(R u121 (R u91 Z3041 91) 121),Z4184⟩,⟨⟨Z1394,(R (R Z7431 u88 88) u118 118),Z1394,Z1394⟩,Z2451,Z3276,Z4528⟩⟩,⟨⟨⟨Z506,Z5782,Z506,Z506⟩,(R u101 (R u65 Z1692 65) 101),Z2679,Z3620⟩,⟨⟨Z758,(R (R Z6787 u4 4) u68 68),Z758,Z758⟩,(R u101 Z1998 101),Z2884,Z3854⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z7056 u88 88),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,(R u101 Z2304 101),(R u57 Z3111 57),Z4272⟩,⟨⟨(R u91 Z1426 91),(R Z7648 u88 88),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2511,Z3300,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4664,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z7771 u104 104),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,(R (R Z2589 u82 82) u118 118),Z3432⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z6194,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,Z1818,(R u37 Z2706 37),Z3719⟩,⟨⟨(R u8 Z792 8),(R (R (R Z6845 u4 4) u68 68) u118 118),(R u8 Z792 8),(R u8 Z792 8)⟩,(R u108 Z2156 108),(R u57 Z2947 57),Z3887⟩,⟨⟨(R u8 Z1220 8),Z7192,(R u8 Z1220 8),(R u8 Z1220 8)⟩,Z2376,(R Z3205 u118 118),Z4412⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4728,(R Z272 u22 22),(R Z272 u22 22)⟩,(R u27 Z1571 27),Z2639,Z3508⟩,⟨⟨Z672,(R (R (R Z6721 u4 4) u68 68) u70 70),Z672,Z672⟩,(R u101 Z1890 101),Z2827,Z3762⟩,⟨⟨(R Z825 u72 72),(R (R Z6905 u70 70) u88 88),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u108 Z2250 108),(R u121 Z2979 121),Z4128⟩,⟨⟨(R u27 Z1371 27),(R Z7280 u118 118),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2427,Z3264,Z4480⟩⟩,⟨⟨⟨(R u8 Z369 8),Z5408,(R u8 Z369 8),(R u8 Z369 8)⟩,(R Z1630 u30 30),Z2660,Z3579⟩,⟨⟨(R u94 Z703 94),(R (R Z6754 u4 4) u68 68),(R u94 Z703 94),(R u94 Z703 94)⟩,(R u37 Z1914 37),Z2863,Z3818⟩,⟨⟨(R u91 Z977 91),(R (R (R Z6979 u70 70) u88 88) u118 118),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u108 Z2268 108),(R Z3075 u44 44),Z4212⟩,⟨⟨(R u27 Z1398 27),(R Z7462 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2461 u44 44),Z3280,Z4544⟩⟩,⟨⟨⟨Z510,(R (R (R Z5953 u4 4) u68 68) u70 70),Z510,Z510⟩,Z1712,Z2684,Z3661⟩,⟨⟨Z772,(R (R (R (R Z6798 u4 4) u68 68) u82 82) u104 104),Z772,Z772⟩,(R u8 Z2030 8),(R (R (R Z2909 u88 88) u104 104) u118 118),Z3861⟩,⟨⟨Z1148,(R Z7108 u88 88),Z1148,Z1148⟩,(R u101 Z2316 101),(R u121 Z3137 121),Z4288⟩,⟨⟨(R u91 Z1430 91),(R (R Z7657 u88 88) u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2541,Z3308,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 Z1545 94),(R Z7807 u104 104),(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R (R Z2593 u82 82) u118 118),Z3437⟩,⟨⟨(R Z612 u68 68),(R Z6456 u88 88),(R Z612 u68 68),(R Z612 u68 68)⟩,Z1830,(R u101 (R u85 Z2746 85) 101),Z3742⟩,⟨⟨(R u8 Z797 8),(R (R Z6852 u4 4) u68 68),(R u8 Z797 8),(R u8 Z797 8)⟩,Z2160,(R u57 Z2951 57),Z4072⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7205 u82 82),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2380,Z3221,Z4428⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z5082,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,(R u91 Z1585 91),Z2646,Z3515⟩,⟨⟨Z678,(R (R (R Z6726 u4 4) u68 68) u70 70),Z678,Z678⟩,(R u101 Z1898 101),Z2839,Z3783⟩,⟨⟨(R Z829 u72 72),(R Z6917 u70 70),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u108 Z2255 108),Z2998,Z4148⟩,⟨⟨(R u91 Z1379 91),Z7301,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2432,Z3268,Z4496⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5616,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1642,Z2665,Z3595⟩,⟨⟨(R u94 Z713 94),(R (R Z6760 u4 4) u68 68),(R u94 Z713 94),(R u94 Z713 94)⟩,(R u37 Z1960 37),Z2870,Z3823⟩,⟨⟨Z1002,(R Z6997 u70 70),Z1002,Z1002⟩,(R u108 Z2273 108),(R u108 Z3092 108),Z4236⟩,⟨⟨(R u27 Z1402 27),(R (R Z7502 u82 82) u88 88),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2471,Z3284,Z4560⟩⟩,⟨⟨⟨(R u27 Z522 27),(R (R Z5970 u4 4) u68 68),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1752,Z2688,Z3668⟩,⟨⟨Z776,(R (R (R (R Z6821 u4 4) u68 68) u88 88) u104 104),Z776,Z776⟩,Z2117,(R u57 Z2917 57),Z3866⟩,⟨⟨(R u85 Z1188 85),(R Z7116 u88 88),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2332,Z3158,Z4300⟩,⟨⟨(R u94 (R u85 Z1481 85) 94),(R (R Z7665 u88 88) u104 104),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,Z2547,Z3312,Z4616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19438 ok19438)
