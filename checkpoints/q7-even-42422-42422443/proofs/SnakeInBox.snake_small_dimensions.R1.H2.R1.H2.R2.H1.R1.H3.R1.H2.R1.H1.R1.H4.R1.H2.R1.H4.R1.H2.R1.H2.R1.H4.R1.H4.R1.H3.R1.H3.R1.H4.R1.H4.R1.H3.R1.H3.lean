import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s40749 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 132507192074417) (lf 1022431474957811738) (lf 548869)) (node (lf 88521357615247) (lf 3473779) (lf 8191210137324945391642) (lf 88521357615247)) (node (lf 68723570860077) (lf 1026938369496236037) (lf 68723570860077) (lf 68723570860077)) (node (lf 64327672078421) (lf 9372026953419035902006) (lf 64327672078421) (lf 64327672078421))) (node (node (lf 7379454317793767374980) (lf 1007675) (lf 1022431477776384068) (lf 7379454317793767374980)) (node (lf 12282306727) (lf 1080950781048127518) (lf 7674701321951836094524) (lf 12282306727)) (node (lf 4362543137) (lf 8412490003615593103390) (lf 4362543137) (lf 4362543137)) (node (lf 51133398294605) (lf 7896134310629814681664) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1543675923) (lf 3162391) (lf 8117261024846317568014) (lf 1543675923)) (node (lf 6936768500368374268044) (lf 1144014369836744758) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 9298185920734395400222) (lf 1646665) (lf 1646665)) (node (lf 14899970208) (lf 7896161339924160348238) (lf 14899970208) (lf 14899970208))) (node (node (lf 10404369013426501148690) (lf 3457357) (lf 6936669408524805292054) (lf 10404369013426501148690)) (node (lf 103366039732372) (lf 927853682484691020) (lf 103366039732372) (lf 103366039732372)) (node (lf 52232104534087) (lf 9298140892434703007788) (lf 52232104534087) (lf 52232104534087)) (node (lf 811051) (lf 1022399588180606988) (lf 811051) (lf 811051)))) (node (node (node (lf 1335435) (lf 974947) (lf 990879885596262432) (lf 1335435)) (node (lf 8191075032088930599054) (lf 3441023) (lf 7010591498306157215776) (lf 8191075032088930599054)) (node (lf 1548461) (lf 1035947770123173978) (lf 1548461) (lf 1548461)) (node (lf 1761367) (lf 8412634134196832010298) (lf 1761367) (lf 1761367))) (node (node (lf 42334217674763) (lf 8523800639) (lf 124809334456408) (lf 42334217674763)) (node (lf 7046897705) (lf 918828890909671468) (lf 8191237178713918963774) (lf 7046897705)) (node (lf 869298094524989600) (lf 8043618172535514284062) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16980353243) (lf 8486466149786613104704) (lf 16980353243) (lf 16980353243))) (node (node (lf 1220755) (lf 3293473) (lf 8117414147233648443406) (lf 1220755)) (node (lf 16040583311) (lf 1026922976333217797) (lf 16040583311) (lf 16040583311)) (node (lf 15638077641) (lf 8486322023603420708908) (lf 15638077641) (lf 15638077641)) (node (lf 107598382910851810972958756) (lf 9298194954321929224270) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 14832378011) (lf 3490133) (lf 8560009908611962896406) (lf 14832378011)) (node (lf 105015642841239) (lf 1135019265209892940) (lf 105015642841239) (lf 105015642841239)) (node (lf 8781650092566125297862) (lf 8412553067204515938358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056363) (lf 1044959917515800588) (lf 2056363) (lf 2056363)))) (node (node (node (lf 188423) (lf 1728691) (lf 1022420481317765168) (lf 188423)) (node (lf 10805829785) (lf 125353251864583) (lf 999887084515426336) (lf 10805829785)) (node (lf 106115691405471) (lf 1135032459483644004) (lf 106115691405471) (lf 106115691405471)) (node (lf 122609976533143) (lf 8855392020763685584954) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 81605370651179753903570950) (lf 211114554949696) (lf 7231916387398939181068) (lf 81605370651179753903570950)) (node (lf 11611234467) (lf 1135001672419213317) (lf 8117504250012521594950) (lf 11611234467)) (node (lf 125908377182403) (lf 7600977379558972555294) (lf 125908377182403) (lf 125908377182403)) (node (lf 52232909873183) (lf 9298239982621621616704) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 118208171548823) (lf 3522861) (lf 8191029990041315360788) (lf 118208171548823)) (node (lf 16174686381) (lf 927847081589604357) (lf 16174686381) (lf 16174686381)) (node (lf 1679437) (lf 7896071249239915102252) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 9298239993616737894484) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14832607373) (lf 3277149) (lf 7305766419586253045782) (lf 14832607373)) (node (lf 12416639145) (lf 1035941173053407310) (lf 12416639145) (lf 12416639145)) (node (lf 132505178595533) (lf 7896125297933001785398) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177933) (lf 1022407285298987028) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 79791760605869320014184452) (lf 17114783975) (lf 1022431477239513148) (lf 79791760605869320014184452)) (node (lf 12013854883) (lf 927828389891653637) (lf 8117396151526836600880) (lf 12013854883)) (node (lf 17114325151) (lf 1144046255204073477) (lf 17114325151) (lf 17114325151)) (node (lf 52233044189211) (lf 8855473085556978401338) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 5435957261) (lf 3178765) (lf 5682272792713718054926) (lf 5435957261)) (node (lf 90673421238059478307651620) (lf 963870384741597238) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98530627489893313900199942) (lf 8043735266125826129950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 122610245099727) (lf 8486466156383682871372) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5972893717) (lf 3195197) (lf 8117414150532183326740) (lf 5972893717)) (node (lf 1466515) (lf 1035933476337795136) (lf 1466515) (lf 1466515)) (node (lf 121510062301381) (lf 8855364991469339918380) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789388489) (lf 8855473103149164445786) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 52229017165839) (lf 3309929) (lf 6789122479731647971354) (lf 52229017165839)) (node (lf 94905178124558541550665770) (lf 1026937272199315540) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107619411) (lf 9371900852629469298742) (lf 6107619411) (lf 6107619411)) (node (lf 17114734831) (lf 1130506870629826582) (lf 17114734831) (lf 17114734831))))) (node (node (node (node (lf 548883) (lf 132507057660081) (lf 1044959918455324698) (lf 548883)) (node (lf 105014166282383) (lf 3187075) (lf 8560226083593100328986) (lf 105014166282383)) (node (lf 106115557187757) (lf 1035945571099918422) (lf 106115557187757) (lf 106115557187757)) (node (lf 51132995510293) (lf 7822284280641524072506) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 1812062219) (lf 2056379) (lf 1044959921273897028) (lf 1812062219)) (node (lf 15503646887) (lf 1144001175226662917) (lf 8117450201319434911804) (lf 15503646887)) (node (lf 106115691421873) (lf 6863008537417445982238) (lf 106115691421873) (lf 106115691421873)) (node (lf 1567303803656110156) (lf 8855365002464456196160) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 10134659219) (lf 3326231) (lf 6936696425724523053070) (lf 10134659219)) (node (lf 8707709974640019669132) (lf 864793392096739386) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028807) (lf 9371981904228622581790) (lf 7047028807) (lf 7047028807)) (node (lf 827491) (lf 9298113889528636407886) (lf 827491) (lf 827491))) (node (node (lf 12550660251) (lf 3408207) (lf 7674539171474529533974) (lf 12550660251)) (node (lf 34638307581975) (lf 963882476215304197) (lf 34638307581975) (lf 34638307581975)) (node (lf 100949364644900102929432590) (lf 9371972904725949218860) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958125) (lf 1022408384273760268) (lf 1958125) (lf 1958125)))) (node (node (node (lf 7158066364012550996100) (lf 811059) (lf 1022408385884373028) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 3244417) (lf 7305766425083811184672) (lf 8191210140077751713934)) (node (lf 35738356244535) (lf 1135026961187028997) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232775720983) (lf 9371864826031473524794) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 9731940491) (lf 140203773386943) (lf 1022439175968505948) (lf 9731940491)) (node (lf 15637749927) (lf 963864887183458348) (lf 8117504245614475083838) (lf 15637749927)) (node (lf 13624713411) (lf 9297996769550045495326) (lf 13624713411) (lf 13624713411)) (node (lf 16980353229) (lf 8412697187890150195264) (lf 16980353229) (lf 16980353229))) (node (node (lf 14295441557) (lf 3260709) (lf 8117423154432903200782) (lf 14295441557)) (node (lf 1071961176731369614) (lf 1080966172666970117) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6107537483) (lf 7084387488397454164012) (lf 6107537483) (lf 6107537483)) (node (lf 128108474179749) (lf 8043744303011894837332) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12684845197) (lf 3178841) (lf 8191102048734865047574) (lf 12684845197)) (node (lf 9076653869361651925158) (lf 1144026464598868044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8781650092566125265038) (lf 9371783759039157452854) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194661) (lf 1022405085873045518) (lf 7584194661) (lf 7584194661)))) (node (node (node (lf 1237127) (lf 7852564565) (lf 1022425978875985968) (lf 1237127)) (node (lf 1319065) (lf 139647037456389) (lf 8117396144929766834212) (lf 1319065)) (node (lf 140200686117047) (lf 1080990361923141637) (lf 140200686117047) (lf 140200686117047)) (node (lf 999917328870719638) (lf 8412679170193105797178) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 13892722831) (lf 3260675) (lf 8117414146134136815628) (lf 13892722831)) (node (lf 1532075) (lf 1144008872278605868) (lf 999920069864292440) (lf 1532075)) (node (lf 125908377247941) (lf 8412634118803669221406) (lf 125908377247941) (lf 125908377247941)) (node (lf 69825364418591) (lf 7896134317226884448332) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 6715326495144419672198) (lf 3309873) (lf 7674566191972782178324) (lf 6715326495144419672198)) (node (lf 16174817457) (lf 954868683044978752) (lf 16174817457) (lf 16174817457)) (node (lf 51132727140365) (lf 9298023798844391161900) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454243941) (lf 9298140915524447191126) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 990895282853200012) (lf 3375461) (lf 8191210135125922136086) (lf 990895282853200012)) (node (lf 1581241) (lf 1135020364117164037) (lf 1581241) (lf 1581241)) (node (lf 14027448465) (lf 9298077847537477845046) (lf 14027448465) (lf 14027448465)) (node (lf 15906676909) (lf 1022421578950361108) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1384583) (lf 16577781943) (lf 1022438074309378108) (lf 1384583)) (node (lf 10773348921001831055364) (lf 954849991481524254) (lf 8117450194722365145136) (lf 10773348921001831055364)) (node (lf 4362592317) (lf 1144052852273938437) (lf 4362592317) (lf 4362592317)) (node (lf 104576584816600607743361050) (lf 9372026955618059157562) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 9731956877) (lf 3293453) (lf 7010438366023221690382) (lf 9731956877)) (node (lf 90673421238059478307602444) (lf 981884783385329718) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 118211393167559) (lf 9371900839435329765406) (lf 118211393167559) (lf 118211393167559)) (node (lf 122610245034143) (lf 8855419052257054507084) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 10268893333) (lf 3522881) (lf 7674701299961603538964) (lf 10268893333)) (node (lf 12550824099) (lf 1080969472611582016) (lf 12550824099) (lf 12550824099)) (node (lf 121509793800333) (lf 8043735273822407524396) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145161) (lf 9372081016405773746266) (lf 16175145161) (lf 16175145161))) (node (node (lf 52228882915351) (lf 3441003) (lf 8191075029336124031002) (lf 52228882915351)) (node (lf 94905178124557991190806554) (lf 1080980466318344197) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14295916739) (lf 9298122883533751631926) (lf 14295916739) (lf 14295916739)) (node (lf 16040911055) (lf 1022431474689376278) (lf 16040911055) (lf 16040911055))))) (node (node (node (node (lf 1204357) (lf 8892402629997261095088) (lf 1022418281220735008) (lf 1204357)) (node (lf 105014032031887) (lf 3416479) (lf 7010501426313609642016) (lf 105014032031887)) (node (lf 1548475) (lf 1135024762768031830) (lf 1548475) (lf 1548475)) (node (lf 102762974726246480931749908) (lf 8486367067296275890234) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 11476770955) (lf 8389501021) (lf 138001997561926) (lf 11476770955)) (node (lf 3288670247) (lf 837764092583575557) (lf 8191246184813662093372) (lf 3288670247)) (node (lf 106115557171377) (lf 8412535039611866890270) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832853197) (lf 8043735284817523802176) (lf 14832853197) (lf 14832853197))) (node (node (lf 14161207443) (lf 3408159) (lf 720654011610693646) (lf 14161207443)) (node (lf 12819243175) (lf 927843786880041018) (lf 12819243175) (lf 12819243175)) (node (lf 5973352521) (lf 6863008545114027376684) (lf 5973352521) (lf 5973352521)) (node (lf 1876195) (lf 8486466157483194499150) (lf 1876195) (lf 1876195))) (node (node (lf 12550627467) (lf 3178833) (lf 6789122477532624715798) (lf 12550627467)) (node (lf 93696104730988573316399126) (lf 981896878013235276) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 114912858300559) (lf 9298239971626505338924) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941675) (lf 1022421578413490188) (lf 1941675) (lf 1941675)))) (node (node (node (lf 303109) (lf 2023651) (lf 124805576327204) (lf 303109)) (node (lf 1297054836638023696) (lf 94567060045829) (lf 8191210140623480274976) (lf 1297054836638023696)) (node (lf 69823350956087) (lf 1144034161046044762) (lf 69823350956087) (lf 69823350956087)) (node (lf 65426780905495) (lf 8412643141396086767674) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 13758505101) (lf 1148555359906676926) (lf 7674512144379207122956) (lf 13758505101)) (node (lf 12416589993) (lf 981879285827190828) (lf 8191345265104976052286) (lf 12416589993)) (node (lf 14161633475) (lf 7822284265248361283614) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 9371927879724791709760) (lf 14832804045) (lf 14832804045))) (node (node (lf 47830836387863) (lf 3227943) (lf 8191246159524894654478) (lf 47830836387863)) (node (lf 62126769446957) (lf 1135009369605242938) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698520779) (lf 8043618180232095678508) (lf 14698520779) (lf 14698520779)) (node (lf 1044961022799544484) (lf 8412697198885266473044) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 12684894357) (lf 3342681) (lf 8191147084731138834454) (lf 12684894357)) (node (lf 9076653868811560468630) (lf 963883575726948357) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62127843434573) (lf 7896071254737473241142) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501029) (lf 1022424877082640398) (lf 8389501029) (lf 8389501029)))) (node (node (node (lf 139269) (lf 8523800631) (lf 1022438073504071728) (lf 139269)) (node (lf 12953329817) (lf 819742002660163614) (lf 990882084149723172) (lf 12953329817)) (node (lf 12819325111) (lf 1135033558256893959) (lf 12819325111) (lf 12819325111)) (node (lf 9076798001593970114710) (lf 8486484160886587736122) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7600770206283894702214) (lf 3514795) (lf 7305793435686459179020) (lf 7600770206283894702214)) (node (lf 1417261) (lf 864791192939266102) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 7896134291938117009438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587355) (lf 7896161338824648720460) (lf 17114587355) (lf 17114587355))) (node (node (lf 7896026205551422750854) (lf 3473719) (lf 8117360107336654782484) (lf 7896026205551422750854)) (node (lf 132504104607913) (lf 963875882433953856) (lf 132504104607913) (lf 132504104607913)) (node (lf 100344237589254090412032012) (lf 7896125292435443646508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129454243881) (lf 9371972927815693402198) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 18144022454295) (lf 3506533) (lf 8191246163922941165590) (lf 18144022454295)) (node (lf 12953526425) (lf 1144027564110495822) (lf 12953526425) (lf 12953526425)) (node (lf 14027432081) (lf 8043708257722201391158) (lf 14027432081) (lf 14027432081)) (node (lf 1957999) (lf 124804502585364) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1384581) (lf 16510681272) (lf 1022431477373730878) (lf 1384581)) (node (lf 125905692598437) (lf 981871589111578654) (lf 8191345257408394657840) (lf 125905692598437)) (node (lf 4362592289) (lf 6715389548831227346974) (lf 4362592289) (lf 4362592289)) (node (lf 122610245066907) (lf 7896125303430559924288) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 10805715085) (lf 3244303) (lf 8117243010447808053262) (lf 10805715085)) (node (lf 103915460059277) (lf 1080963973643681797) (lf 103915460059277) (lf 103915460059277)) (node (lf 127007486173379) (lf 9298122870339612098590) (lf 127007486173379) (lf 127007486173379)) (node (lf 140202699514015) (lf 8855464088253328293964) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 12416458905) (lf 3162439) (lf 7674728321559367811092) (lf 12416458905)) (node (lf 12685041813) (lf 1135012667535654919) (lf 12685041813) (lf 12685041813)) (node (lf 8707800064226900869260) (lf 9371900847131911159852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 9372081021903331885156) (lf 893027) (lf 893027))) (node (node (lf 34636696838159) (lf 3375473) (lf 8117360110635189665818) (lf 34636696838159)) (node (lf 9224227824150620029098) (lf 1135023663256404052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14430134419) (lf 9371927874227233570870) (lf 14430134419) (lf 14430134419)) (node (lf 1958095) (lf 1022405086678351898) (lf 1958095) (lf 1958095))))) (node (node (node (node (lf 1204359) (lf 974965) (lf 1022424878290599968) (lf 1204359)) (node (lf 122606218043535) (lf 3539325) (lf 7674638256163890004000) (lf 122606218043535)) (node (lf 12953559213) (lf 1026940568519524357) (lf 12953559213) (lf 12953559213)) (node (lf 120960574963860) (lf 7600977394952135344186) (lf 120960574963860) (lf 120960574963860))) (node (node (lf 11476885643) (lf 139105000063164) (lf 124808529117264) (lf 11476885643)) (node (lf 3825541157) (lf 864785695381127212) (lf 8560280145480326545468) (lf 3825541157)) (node (lf 869299194305118384) (lf 7084387480700872769566) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 139103053766869) (lf 9298113881832055013440) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1220629) (lf 3178785) (lf 8117360104038119899150) (lf 1220629)) (node (lf 16040468623) (lf 963872583899070522) (lf 16040468623) (lf 16040468623)) (node (lf 14027399367) (lf 7822239236948668891180) (lf 14027399367) (lf 14027399367)) (node (lf 1876069) (lf 8855419053356566134862) (lf 1876069) (lf 1876069))) (node (node (lf 8043618172539877081226) (lf 3375445) (lf 7674566193072293806102) (lf 8043618172539877081226)) (node (lf 105015777091735) (lf 1035940073407561804) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609573945487) (lf 7600896327959819272246) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958059) (lf 1022431474018287628) (lf 1958059) (lf 1958059)))) (node (node (node (lf 1351813) (lf 2056403) (lf 1022424878693253158) (lf 1351813)) (node (lf 10805829785) (lf 116557292929029) (lf 8191237162221244547104) (lf 10805829785)) (node (lf 69823216705567) (lf 1035953267681312868) (lf 69823216705567) (lf 69823216705567)) (node (lf 122609976631495) (lf 9371873833230728282170) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 1171471) (lf 8523751489) (lf 8117261023746805940236) (lf 1171471)) (node (lf 3959791659) (lf 1035922479140667397) (lf 8191246189211708604484) (lf 3959791659)) (node (lf 55531042086981) (lf 8486367051903113101342) (lf 55531042086981) (lf 55531042086981)) (node (lf 52232909938767) (lf 9371972915721065496640) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 84022336846697872777953286) (lf 3391789) (lf 5682272796012252938260) (lf 84022336846697872777953286)) (node (lf 91882494649641645356941328) (lf 1144016568994218042) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 13893197963) (lf 9371783753541599313964) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563847118798886) (lf 9371927890719907987540) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14832607393) (lf 3473755) (lf 7305757412386998288406) (lf 14832607393)) (node (lf 12416639145) (lf 1026933971449659397) (lf 12416639145) (lf 12416639145)) (node (lf 101553901283135817486237712) (lf 8855301946572114755638) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389500973) (lf 1022438071222370318) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 204817) (lf 2089207) (lf 1022424880169648188) (lf 204817)) (node (lf 2886000675) (lf 864777998799732766) (lf 8117459196424061763622) (lf 2886000675)) (node (lf 140200551866527) (lf 1144040758250029158) (lf 140200551866527) (lf 140200551866527)) (node (lf 12691760790363645214744) (lf 8486529196882861523002) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 3288473615) (lf 3211529) (lf 8191246158425383026700) (lf 3288473615)) (node (lf 26941055082509) (lf 927841584031383557) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687899719) (lf 8855364983772758523934) (lf 56630687899719) (lf 56630687899719)) (node (lf 14967038111) (lf 8855392030659290234956) (lf 14967038111) (lf 14967038111))) (node (node (lf 3825410071) (lf 3440955) (lf 7010609506107596963860) (lf 3825410071)) (node (lf 3959873587) (lf 1026926274868150277) (lf 3959873587) (lf 3959873587)) (node (lf 100344827939109294114897932) (lf 7822347323339725979692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145191) (lf 9372081014206750490710) (lf 16175145191) (lf 16175145191))) (node (node (lf 18144022421519) (lf 3424615) (lf 8191345243114743496726) (lf 18144022421519)) (node (lf 33539064422427) (lf 981901273039798277) (lf 33539064422427) (lf 33539064422427)) (node (lf 8855378520966094717072) (lf 8043735279319965663286) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523735143) (lf 1022405086409916438) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1646737) (lf 2056315) (lf 1130524465500487742) (lf 1646737)) (node (lf 1368103) (lf 1026907585519583262) (lf 8117450199120411656248) (lf 1368103)) (node (lf 4362575921) (lf 7600833264370896437278) (lf 4362575921) (lf 4362575921)) (node (lf 9224371956933029609626) (lf 8855355995265201438784) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 14027071633) (lf 3227925) (lf 6493947546356924235790) (lf 14027071633)) (node (lf 103915728511117) (lf 1135007169977434117) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486430125394151096454) (lf 9298140884738121613342) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14966988961) (lf 9298194953222417596492) (lf 14966988961) (lf 14966988961))) (node (node (lf 50031738740763) (lf 3342663) (lf 8117504222524730900500) (lf 50031738740763)) (node (lf 12684927125) (lf 1144019866924613639) (lf 12684927125) (lf 12684927125)) (node (lf 1695823) (lf 9298122878036193493036) (lf 1695823) (lf 1695823)) (node (lf 1007727) (lf 9372081028500401651824) (lf 1007727) (lf 1007727))) (node (node (lf 86441664369572614550798358) (lf 3506545) (lf 8191201130125690634266) (lf 86441664369572614550798358)) (node (lf 9224227823600260169882) (lf 1144030862645379156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1744981) (lf 9371972910223507357750) (lf 1744981) (lf 1744981)) (node (lf 7584161841) (lf 1022421579353014298) (lf 7584161841) (lf 7584161841)))))) (node (node (node (node (node (lf 155659) (lf 132507191877809) (lf 124804905238554) (lf 155659)) (node (lf 105014166282395) (lf 3506547) (lf 8191237158922709663770) (lf 105014166282395)) (node (lf 68723839311917) (lf 1026938371710943318) (lf 68723839311917) (lf 68723839311917)) (node (lf 51133264076821) (lf 9372080996614564446262) (lf 51133264076821) (lf 51133264076821))) (node (node (lf 1138699) (lf 2072827) (lf 124807723810884) (lf 1138699)) (node (lf 15503532199) (lf 1134993975837704197) (lf 855787289199493180) (lf 15503532199)) (node (lf 4362477601) (lf 8855211861385427648542) (lf 4362477601) (lf 4362477601)) (node (lf 68725718605909) (lf 8043708263219759530048) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1812111379) (lf 3211543) (lf 8191048001141289992206) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 1144014369970962486) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4899528773) (lf 9371972897029367824414) (lf 4899528773) (lf 4899528773)) (node (lf 122060556337312) (lf 8043735292514105196622) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 10404369013426501148682) (lf 3490125) (lf 7010456384819777716246) (lf 10404369013426501148682)) (node (lf 103366442385556) (lf 954875276826345477) (lf 103366442385556) (lf 103366442385556)) (node (lf 52232104501263) (lf 9371927868729675431980) (lf 52232104501263) (lf 52232104501263)) (node (lf 1007659) (lf 1022401787203895308) (lf 1007659) (lf 1007659)))) (node (node (node (lf 1597579) (lf 974931) (lf 1022438072430329888) (lf 1597579)) (node (lf 8191210140627843104918) (lf 3473791) (lf 8117396142730743578656) (lf 8191210140627843104918)) (node (lf 2072765) (lf 1080983764853276677) (lf 2072765) (lf 2072765)) (node (lf 48934106587207) (lf 8486421110491804434490) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 9887652990688889487364) (lf 8523604031) (lf 124809468690520) (lf 9887652990688889487364)) (node (lf 11342766245) (lf 927836086473162757) (lf 8117459209618201296958) (lf 11342766245)) (node (lf 1597507) (lf 8412553054010376405022) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 8855401031261475225664) (lf 14832804045) (lf 14832804045))) (node (node (lf 14295408787) (lf 3178789) (lf 8191201123528620867598) (lf 14295408787)) (node (lf 855780697633505422) (lf 1026922978548154426) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1044949476249747652) (lf 8855256905078282829868) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 107598678058756990325784612) (lf 9298239990318203011150) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403094669) (lf 3424599) (lf 8117306065240637866006) (lf 10403094669)) (node (lf 105015642742935) (lf 1135019265344110668) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191291231262545068174) (lf 8486340043499488362550) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1663147) (lf 1022398488803180558) (lf 1663147) (lf 1663147)))) (node (node (node (lf 319495) (lf 1126035161941164210) (lf 1022421580829409328) (lf 319495)) (node (lf 10805829777) (lf 126452897726469) (lf 8191345248612301635616) (lf 10805829777)) (node (lf 140200686117051) (lf 1144039658134208517) (lf 140200686117051) (lf 140200686117051)) (node (lf 135804653068439) (lf 9298113878533520130106) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 9961593089371192508422) (lf 3162371) (lf 7674638245168773726220) (lf 9961593089371192508422)) (node (lf 12550774955) (lf 1135001673023848492) (lf 990900775847395398) (lf 12550774955)) (node (lf 117111747322053) (lf 7822338308443889827870) (lf 117111747322053) (lf 117111747322053)) (node (lf 69825364451359) (lf 9372026958916594040896) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 100615985488019) (lf 3211569) (lf 6493947549655459119124) (lf 100615985488019)) (node (lf 12953460905) (lf 927847085280706624) (lf 12953460905) (lf 12953460905)) (node (lf 51132458688525) (lf 8043645201829859950636) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076843046387410583718) (lf 9372026969911710318676) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 846764701211852940) (lf 3342685) (lf 7674701301061115166742) (lf 846764701211852940)) (node (lf 12416639129) (lf 1080977167783411717) (lf 12416639129) (lf 12416639129)) (node (lf 14027448521) (lf 8043699250522946633782) (lf 14027448521) (lf 14027448521)) (node (lf 16175177901) (lf 1022413882368851988) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1106053) (lf 17114783959) (lf 1130517868296405052) (lf 1106053)) (node (lf 8338730055520019054755) (lf 927828393717252126) (lf 7231970450385677025328) (lf 8338730055520019054755)) (node (lf 9371810785588751548574) (lf 1144046255673950320) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 104576584825608357357961290) (lf 9298194943326812946490) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 3288604689) (lf 3195149) (lf 5903633721598635327502) (lf 3288604689)) (node (lf 90673421184014633310388236) (lf 963870384875814966) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98531217785703672605851654) (lf 8412670147600688250910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140202699612375) (lf 8855401037858544992332) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 3825475609) (lf 3350935) (lf 8191201126827155750932) (lf 3825475609)) (node (lf 12550856883) (lf 1035933474257108999) (lf 12550856883) (lf 12550856883)) (node (lf 130306155323589) (lf 9298086849239174463532) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388457) (lf 9298194960918998990938) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 52231030448159) (lf 3342697) (lf 7010483408616565243930) (lf 52231030448159)) (node (lf 94905178124558541550665754) (lf 1035944469373550597) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107586579) (lf 8412679167994082541622) (lf 6107586579) (lf 6107586579)) (node (lf 16175194319) (lf 855766399216762902) (lf 16175194319) (lf 16175194319))))) (node (node (node (node (lf 548899) (lf 132506789224625) (lf 1022407286104293408) (lf 548899)) (node (lf 122606352326799) (lf 3219847) (lf 999883785980543002) (lf 122606352326799)) (node (lf 12953559227) (lf 1080981565829988357) (lf 12953559227) (lf 12953559227)) (node (lf 64327135043605) (lf 7896071256936496496698) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 2885804043) (lf 2072701) (lf 1022431477910601798) (lf 2885804043)) (node (lf 8486322021408760414342) (lf 1144001175697211422) (lf 8191237177614407335996) (lf 8486322021408760414342)) (node (lf 106115691389105) (lf 7084369466302363254814) (lf 106115691389105) (lf 106115691389105)) (node (lf 1567320846287716428) (lf 9298086860234290741312) (lf 1567320846287716428) (lf 1567320846287716428))) (node (node (lf 10403094675) (lf 3162395) (lf 7010483402019495477262) (lf 10403094675)) (node (lf 8707709976289488437388) (lf 918836583665713157) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416069) (lf 9298239963929923944478) (lf 5436416069) (lf 5436416069)) (node (lf 843875) (lf 9371900865823608832078) (lf 843875) (lf 843875))) (node (node (lf 14698143899) (lf 3440975) (lf 8117261029244364079126) (lf 14698143899)) (node (lf 93696104730989123407855654) (lf 963882479503720524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 100949364644899552838074382) (lf 8855473077860397006892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941731) (lf 1022413881831981068) (lf 1941731) (lf 1941731)))) (node (node (node (lf 1089541) (lf 679987) (lf 1022413883442593828) (lf 1089541)) (node (lf 1318945) (lf 3309953) (lf 7674701306558673305632) (lf 1318945)) (node (lf 35738356244511) (lf 1135026961791287386) (lf 35738356244511) (lf 35738356244511)) (node (lf 48934106488855) (lf 7822347331036307374138) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 11610988683) (lf 1148555360443678942) (lf 7231763265011608305676) (lf 11610988683)) (node (lf 11879653541) (lf 963864887317676076) (lf 8191291221909447508030) (lf 11879653541)) (node (lf 14161584323) (lf 9371783745845017919518) (lf 14161584323) (lf 14161584323)) (node (lf 1810637) (lf 8486484164185122619456) (lf 1810637) (lf 1810637))) (node (node (lf 1745045) (lf 3309861) (lf 8191210130727875624974) (lf 1745045)) (node (lf 1071961176731336846) (lf 1080966174076698682) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6107553867) (lf 7527109346167288709164) (lf 6107553867) (lf 6107553867)) (node (lf 1062977070778040516) (lf 8855401042256591503444) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 14832328845) (lf 3211609) (lf 6936768487716607623190) (lf 14832328845)) (node (lf 9076653869361651925142) (lf 954876376337989637) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8781650092016033906830) (lf 7527136373262611120182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 1022413881966198798) (lf 8389533805) (lf 8389533805)))) (node (node (node (lf 1368199) (lf 2023543) (lf 1022431476434206768) (lf 1368199)) (node (lf 12953329809) (lf 774706006252159006) (lf 8117414159328276348964) (lf 12953329809)) (node (lf 12953575583) (lf 1080990363466727526) (lf 12953575583) (lf 12953575583)) (node (lf 1108007568553951382) (lf 8486466146488078221370) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 10671480971) (lf 3293443) (lf 7231979437793722482700) (lf 10671480971)) (node (lf 1400971) (lf 1144008872412823596) (lf 8560289170271767347292) (lf 1400971)) (node (lf 7822338331541218279556) (lf 8855355976573503766558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69825364353055) (lf 8855365009061525962828) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 7895918115861830975622) (lf 3326257) (lf 720657310145576980) (lf 7895918115861830975622)) (node (lf 16174686353) (lf 954868683179196480) (lf 16174686353) (lf 16174686353)) (node (lf 51132458639373) (lf 9371810775139363586092) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273498697) (lf 9371927891819419615318) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 990895282450497676) (lf 3391845) (lf 8117450180428713984022) (lf 990895282450497676)) (node (lf 1515689) (lf 1135020364721520718) (lf 1515689) (lf 1515689)) (node (lf 132505178595473) (lf 9371864823832450269238) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980484301) (lf 1022424877485293588) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1646727) (lf 16577650871) (lf 1130531062436134972) (lf 1646727)) (node (lf 11611185315) (lf 963857190602063902) (lf 8191246178216592326704) (lf 11611185315)) (node (lf 4362592313) (lf 1144052852743716988) (lf 4362592313) (lf 4362592313)) (node (lf 104576584825607806998102042) (lf 9372080998813587701818) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 10805715087) (lf 3326221) (lf 7305586271203111387150) (lf 10805715087)) (node (lf 97318390292645) (lf 1026920777309929477) (lf 97318390292645) (lf 97318390292645)) (node (lf 127007486189767) (lf 8043744273325080887326) (lf 127007486189767) (lf 127007486189767)) (node (lf 140202699579599) (lf 9298140910026889052236) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10805780631) (lf 3547567) (lf 855765298966937620) (lf 10805780631)) (node (lf 12550824083) (lf 1080969472745799744) (lf 12550824083) (lf 12550824083)) (node (lf 130305886822541) (lf 8412670155297269645356) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145129) (lf 9298194966416557129828) (lf 16175145129) (lf 16175145129))) (node (node (lf 34636696870927) (lf 3457387) (lf 7231916395095520575514) (lf 34636696870927)) (node (lf 105016045559987) (lf 1080980467727859796) (lf 105016045559987) (lf 105016045559987)) (node (lf 14295916691) (lf 8412697182392592056374) (lf 14295916691) (lf 14295916691)) (node (lf 1958119) (lf 124804636803094) (lf 1958119) (lf 1958119))))) (node (node (node (node (lf 1335429) (lf 1085498367919390896) (lf 1022420480244023328) (lf 1335429)) (node (lf 122606218076303) (lf 3441021) (lf 6789194540624220913696) (lf 122606218076303)) (node (lf 16980091067) (lf 1135024762902249558) (lf 16980091067) (lf 16980091067)) (node (lf 102762974726248130400518164) (lf 8855301948771138011194) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 13624254603) (lf 8389369917) (lf 1022438074980466758) (lf 13624254603)) (node (lf 3825541159) (lf 837764097616855084) (lf 8117504244514963456060) (lf 3825541159)) (node (lf 106115557171361) (lf 8855256897381701435422) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980353243) (lf 8412670166292385923136) (lf 16980353243) (lf 16980353243))) (node (node (lf 12013756563) (lf 3473695) (lf 8117288046444081840142) (lf 12013756563)) (node (lf 11879637135) (lf 954865381221548037) (lf 11879637135) (lf 11879637135)) (node (lf 7047094345) (lf 7084369473998944649260) (lf 7047094345) (lf 7047094345)) (node (lf 1892579) (lf 8855401038958056620110) (lf 1892579) (lf 1892579))) (node (node (lf 14698111115) (lf 3211601) (lf 6936696430122569564182) (lf 14698111115)) (node (lf 101717107957927) (lf 1026932871938015237) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609573945543) (lf 9372026947921477763116) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958115) (lf 1130507969470382092) (lf 1958115) (lf 1958115)))) (node (node (node (lf 565253) (lf 2023635) (lf 1022413883576811558) (lf 565253)) (node (lf 1297071879269629976) (lf 105562176487429) (lf 7305793446681575456800) (lf 1297071879269629976)) (node (lf 69823350956063) (lf 1144034161180262490) (lf 69823350956063) (lf 69823350956063)) (node (lf 103367511432038939215151174) (lf 8486430117691059191866) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 112711552868493) (lf 9408965512754617893054) (lf 7010438364923710062604) (lf 112711552868493)) (node (lf 15637815465) (lf 1026915279751708677) (lf 8560289153779092930622) (lf 15637815465)) (node (lf 8338874188302428700867) (lf 7896071241543333707806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16980353237) (lf 8486529200181396406336) (lf 16980353237) (lf 16980353237))) (node (node (lf 47832447000599) (lf 3260711) (lf 999877188910776334) (lf 47832447000599)) (node (lf 11215908654132547092496) (lf 1135009369739460666) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 13758980235) (lf 8412553061706957799468) (lf 13758980235) (lf 13758980235)) (node (lf 1062975421309026468) (lf 8486484175180238897236) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14832378005) (lf 3359067) (lf 8560081966206000955414) (lf 14832378005)) (node (lf 1515577) (lf 963883579015348302) (lf 1515577) (lf 1515577)) (node (lf 44535523155985) (lf 8043645207327418089526) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315693645) (lf 1022425976594284558) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 204805) (lf 7986798679) (lf 1022439173015715888) (lf 204805)) (node (lf 12953329809) (lf 837756401035460638) (lf 8117360117232259432486) (lf 12953329809)) (node (lf 140200551866551) (lf 1135033558995271782) (lf 140200551866551) (lf 140200551866551)) (node (lf 48934106603593) (lf 8855419042361449857082) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1187857) (lf 3547567) (lf 8117450174931155845132) (lf 1187857)) (node (lf 24741897609229) (lf 864791193073483830) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172896167501956) (lf 8043708244528061857822) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 14967070879) (lf 8043735291414593568844) (lf 14967070879) (lf 14967070879))) (node (node (lf 1253401) (lf 3277113) (lf 7231952420594004721684) (lf 1253401)) (node (lf 132504104607889) (lf 981890277923356677) (lf 132504104607889) (lf 132504104607889)) (node (lf 100344827885064449117683724) (lf 8412634126500250615852) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960348811304) (lf 9298194958719975735382) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 18144022454287) (lf 3539301) (lf 8117504223624242528278) (lf 18144022454287)) (node (lf 1531963) (lf 963886874261880837) (lf 1531963) (lf 1531963)) (node (lf 132505178579089) (lf 8412643139197063512118) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584211047) (lf 1022438071625023508) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 1646725) (lf 2015416) (lf 1130517868430622782) (lf 1646725)) (node (lf 15369314469) (lf 981871589245796382) (lf 8117423177522647384120) (lf 15369314469)) (node (lf 35738222010401) (lf 6862963501421172195358) (lf 35738222010401) (lf 35738222010401)) (node (lf 122610245001371) (lf 8043699256020504772672) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 11879456909) (lf 3293455) (lf 8191029986742780477454) (lf 11879456909)) (node (lf 103915728511141) (lf 1080963975053443126) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023044291) (lf 9371909846634584522782) (lf 127008023044291) (lf 127008023044291)) (node (lf 9371950412022486253726) (lf 9298185946023162839116) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 828750302635278484) (lf 3211591) (lf 8117450179329202356244) (lf 828750302635278484)) (node (lf 12685090981) (lf 1135012668274344000) (lf 12685090981) (lf 12685090981)) (node (lf 8707854109071898132620) (lf 8043744281021662281772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893003) (lf 9298240003512342544486) (lf 893003) (lf 893003))) (node (node (lf 52228882882575) (lf 3441009) (lf 8191147086930162090010) (lf 52228882882575)) (node (lf 9224227824150620029082) (lf 1135023663390621780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569923) (lf 8486529194683838267446) (lf 14698569923) (lf 14698569923)) (node (lf 1974385) (lf 1022407285701640218) (lf 1974385) (lf 1974385))))) (node (node (node (node (lf 1335431) (lf 958563) (lf 1022425977802244128) (lf 1335431)) (node (lf 122608365592727) (lf 3359103) (lf 8117360113933724549152) (lf 122608365592727)) (node (lf 1581245) (lf 1026940570734198874) (lf 1581245) (lf 1581245)) (node (lf 117112082825364) (lf 7822338323837052616762) (lf 117112082825364) (lf 117112082825364))) (node (node (lf 13624369291) (lf 139104999932092) (lf 1022438075651555408) (lf 13624369291)) (node (lf 7046766629) (lf 864785690750451719) (lf 7674728344649111994430) (lf 7046766629)) (node (lf 869299194305118368) (lf 7527109338470707314718) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 14832853205) (lf 9371900858127027437632) (lf 14832853205) (lf 14832853205))) (node (node (lf 1243006692703223812) (lf 3211553) (lf 8191147080333092323342) (lf 1243006692703223812)) (node (lf 12819194023) (lf 981886979388424197) (lf 12819194023) (lf 12819194023)) (node (lf 15638012103) (lf 7896026213243641315372) (lf 15638012103) (lf 15638012103)) (node (lf 57731139018789) (lf 9298140911126400680014) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10805797013) (lf 3391829) (lf 720658409657204758) (lf 10805797013)) (node (lf 135802505339063) (lf 1035940073541779532) (lf 135802505339063) (lf 135802505339063)) (node (lf 131405666967695) (lf 7822257256844736544822) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859787) (lf 124803965714444) (lf 1859787) (lf 1859787)))) (node (node (node (lf 1613957) (lf 2056371) (lf 1022425978204897318) (lf 1613957)) (node (lf 10805829777) (lf 117656804573189) (lf 8117459193125526880288) (lf 10805829777)) (node (lf 69823216672799) (lf 1080989262411497477) (lf 69823216672799) (lf 69823216672799)) (node (lf 122609976631447) (lf 7896161328929044070458) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 43432789811215) (lf 8389533761) (lf 6493974566855176880140) (lf 43432789811215)) (node (lf 3959775267) (lf 1035922481355735084) (lf 936856480538820676) (lf 3959775267)) (node (lf 97926090784102505085681668) (lf 8855301933377975222302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825364451415) (lf 8855473088855513284672) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 84023517438318590189256710) (lf 3440941) (lf 5903633724897170210836) (lf 84023517438318590189256710)) (node (lf 11879686313) (lf 918839882200645637) (lf 11879686313) (lf 11879686313)) (node (lf 14698504387) (lf 7527136367765052981292) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563297027211302) (lf 9298185950421209350228) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12684796045) (lf 3490139) (lf 846759199223808022) (lf 12684796045)) (node (lf 12416639129) (lf 1026933973664432206) (lf 12416639129) (lf 12416639129)) (node (lf 12396716465226540187664) (lf 9298023804341949300790) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7315497005) (lf 1022399588717477908) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 335889) (lf 2023655) (lf 1130511271226540092) (lf 335889)) (node (lf 11208532131) (lf 864777998933950494) (lf 8191345251910836518950) (lf 11208532131)) (node (lf 12819292319) (lf 1135039055815114757) (lf 12819292319) (lf 12819292319)) (node (lf 1549287205854838808) (lf 8855464078357723643962) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 5435957263) (lf 3227913) (lf 5903624714399380570126) (lf 5435957263)) (node (lf 33538393350157) (lf 927841587722567734) (lf 33538393350157) (lf 33538393350157)) (node (lf 47834057990211) (lf 9298086841542593069086) (lf 47834057990211) (lf 47834057990211)) (node (lf 17114587343) (lf 9298113888429124780108) (lf 17114587343) (lf 17114587343))) (node (node (lf 5972893719) (lf 3473723) (lf 7231970434992514236436) (lf 5972893719)) (node (lf 1499315) (lf 1026926277083037760) (lf 1499315) (lf 1499315)) (node (lf 114912724082885) (lf 7896134299634698403884) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 8855464095949909688410) (lf 15638257865) (lf 15638257865))) (node (node (lf 34636831121431) (lf 3457383) (lf 8560280124589605617686) (lf 34636831121431)) (node (lf 34638576115739) (lf 981901275925528660) (lf 34638576115739) (lf 34638576115739)) (node (lf 1728595) (lf 8486457137089800208438) (lf 1728595) (lf 1728595)) (node (lf 7449927759) (lf 1022408384944848918) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1384601) (lf 1024123) (lf 1022439173955239998) (lf 1384601)) (node (lf 56628540153895) (lf 1035914782559158277) (lf 8191246182614638837816) (lf 56628540153895)) (node (lf 4362575905) (lf 7822194193255813709854) (lf 4362575905) (lf 4362575905)) (node (lf 9224362949183415074970) (lf 9298077853035035983936) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 14027202705) (lf 3277077) (lf 7010456380421731205134) (lf 14027202705)) (node (lf 130304812916909) (lf 1135007170581987382) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466154191170060422) (lf 9371927861033094037534) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14832771233) (lf 9298239989218691383372) (lf 14832771233) (lf 14832771233))) (node (node (lf 50031738707987) (lf 3375437) (lf 990873288056700948) (lf 50031738707987)) (node (lf 103366442500260) (lf 1144019867529101376) (lf 103366442500260) (lf 103366442500260)) (node (lf 52232238784583) (lf 9371909854331165917228) (lf 52232238784583) (lf 52232238784583)) (node (lf 909387) (lf 124807858315334) (lf 909387) (lf 909387))) (node (node (lf 86441664369572614550765582) (lf 3359091) (lf 7305766421785276301338) (lf 86441664369572614550765582)) (node (lf 1548349) (lf 981902372551442437) (lf 1548349) (lf 1548349)) (node (lf 48933972369477) (lf 8855473083357955145782) (lf 48933972369477) (lf 48933972369477)) (node (lf 7583965233) (lf 1130507970409906202) (lf 7583965233) (lf 7583965233)))))) (node (node (node (node (node (lf 286731) (lf 132507057856721) (lf 990876587061379098) (lf 286731)) (node (lf 105014166282391) (lf 3252619) (lf 8117459189826991996954) (lf 105014166282391)) (node (lf 1423205656265465914) (lf 1026938371845161046) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 48933972254741) (lf 7527136375461634375738) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 1006739467) (lf 2089211) (lf 1022438074846249028) (lf 1006739467)) (node (lf 12282290339) (lf 1134993976442454046) (lf 8191210156016643063868) (lf 12282290339)) (node (lf 96716463925156082222497824) (lf 9297933719155262193694) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 68725718605901) (lf 8412643144694621651008) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1812127763) (lf 3227927) (lf 6493974567954688507918) (lf 1812127763)) (node (lf 8707655931444491223180) (lf 864793387331960837) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416071) (lf 8855473070163815612446) (lf 5436416071) (lf 5436416071)) (node (lf 14899871904) (lf 8486457150283939741774) (lf 14899871904) (lf 14899871904))) (node (node (lf 10671579283) (lf 3539277) (lf 7231817313704694988822) (lf 10671579283)) (node (lf 1499191) (lf 954875280114745420) (lf 1499191) (lf 1499191)) (node (lf 100949364644900102929465414) (lf 8855464070661142249516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 614443) (lf 1022405085738827788) (lf 614443) (lf 614443)))) (node (node (node (lf 1597587) (lf 974899) (lf 1022439171941974048) (lf 1597587)) (node (lf 8191210140627843104910) (lf 3506559) (lf 8117414157129253093408) (lf 8191210140627843104910)) (node (lf 16980091053) (lf 1080983766262743130) (lf 16980091053) (lf 16980091053)) (node (lf 48934106587159) (lf 8855355991966666555450) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 9887797105876965343236) (lf 115457101795695841518534718) (lf 127558583386200) (lf 9887797105876965343236)) (node (lf 11879653543) (lf 954857684640038917) (lf 8191246185913173721150) (lf 11879653543)) (node (lf 4765294659) (lf 8486340030305348829214) (lf 4765294659) (lf 4765294659)) (node (lf 16980353237) (lf 9298122889031309770816) (lf 16980353237) (lf 16980353237))) (node (node (lf 1253525) (lf 3195173) (lf 7305766415188206534670) (lf 1253525)) (node (lf 1071961176731369638) (lf 1035930177802911802) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1663051) (lf 9297978762848117375020) (lf 1663051) (lf 1663051)) (node (lf 107598678076771388835266596) (lf 9372026966613175435342) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12684845205) (lf 3473751) (lf 7305658333195195957270) (lf 12684845205)) (node (lf 135802505322663) (lf 1144026463994478597) (lf 135802505322663) (lf 135802505322663)) (node (lf 8781587041621250719886) (lf 8855274924974350483510) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9224444023323630321834) (lf 1022399588314824718) (lf 9224444023323630321834) (lf 9224444023323630321834)))) (node (node (node (lf 581639) (lf 8389566565) (lf 1130507971886301232) (lf 581639)) (node (lf 12953329823) (lf 131950455947269) (lf 8560289137286418513952) (lf 12953329823)) (node (lf 12953575607) (lf 1144039658604183652) (lf 12953575607) (lf 12953575607)) (node (lf 135804116066455) (lf 9371900854828492554298) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9961593097067773902854) (lf 3195139) (lf 8117360102938608271372) (lf 9961593097067773902854)) (node (lf 11611234443) (lf 1135001673158066220) (lf 8191345269503022563398) (lf 11611234443)) (node (lf 125907840344261) (lf 7896125284738862252062) (lf 125907840344261) (lf 125907840344261)) (node (lf 69825364418639) (lf 9372081002112122585152) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 118208171532435) (lf 3244337) (lf 8191048004439824875540) (lf 118208171532435)) (node (lf 16174686377) (lf 927847085414924352) (lf 16174686377) (lf 16174686377)) (node (lf 51132727140421) (lf 8412580083304722071596) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870067985174806694) (lf 9372081013107238862932) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 990879889287708812) (lf 3318163) (lf 855766398478565398) (lf 990879889287708812)) (node (lf 12953526441) (lf 1080977169192976462) (lf 12953526441) (lf 12953526441)) (node (lf 132505178595529) (lf 8412634131997808754742) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980484325) (lf 1022420479438716948) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 1187975) (lf 17114783927) (lf 124807186939964) (lf 1187975)) (node (lf 1351717) (lf 954849988058529797) (lf 8191210149419573297200) (lf 1351717)) (node (lf 1581121) (lf 1144046255204073479) (lf 1581121) (lf 1581121)) (node (lf 104576584825608357357961242) (lf 9371981919621785370682) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 5436088337) (lf 3244301) (lf 6493929531958414721038) (lf 5436088337)) (node (lf 90673421238059478307651596) (lf 981884780365135877) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 8855392005370522796062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 122610245099679) (lf 9298122895628379537484) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 5972959257) (lf 3375425) (lf 7231979442191768993812) (lf 5972959257)) (node (lf 12282388643) (lf 1035933476472012864) (lf 12282388643) (lf 12282388643)) (node (lf 114912724033677) (lf 9371873825534146887724) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 9298239996915272777818) (lf 15638241481) (lf 15638241481))) (node (node (lf 17044242358287) (lf 3359083) (lf 7305631313796454940698) (lf 17044242358287)) (node (lf 94905178124558541550600218) (lf 1035944471454072916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14430150867) (lf 8486466144289054965814) (lf 14430150867) (lf 14430150867)) (node (lf 1974511) (lf 1022424877619511318) (lf 1974511) (lf 1974511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1085498367919587536) (lf 1022408385615937568) (lf 77978150488493595035746308)) (node (lf 87421577519247) (lf 3375485) (lf 8191345245313766752282) (lf 87421577519247)) (node (lf 139101174472891) (lf 1080981567373705302) (lf 139101174472891) (lf 139101174472891)) (node (lf 102762974726248130400632900) (lf 8043645209526441345082) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 9597722763) (lf 8389566557) (lf 1130517868967493702) (lf 9597722763)) (node (lf 1384489) (lf 1144001175831429150) (lf 891816086218522684) (lf 1384489)) (node (lf 106115691389089) (lf 7527091324072197799966) (lf 106115691389089) (lf 106115691389089)) (node (lf 1567320846287667276) (lf 9371873836529263165504) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 10403111059) (lf 3244315) (lf 7305631307199385174030) (lf 10403111059)) (node (lf 12819243179) (lf 918836587491065914) (lf 12819243179) (lf 12819243179)) (node (lf 5973286981) (lf 9372026940224896368670) (lf 5973286981) (lf 5973286981)) (node (lf 811075) (lf 8043744299713359953998) (lf 811075) (lf 811075))) (node (node (lf 12550627475) (lf 3457359) (lf 8191048005539336503318) (lf 12550627475)) (node (lf 93696104730989123407855638) (lf 981896874993221637) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858300615) (lf 9298194935630231552044) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056429) (lf 1022418279878557708) (lf 2056429) (lf 2056429)))) (node (node (node (lf 106501) (lf 111830139851395718072385586) (lf 1022424878559035428) (lf 106501)) (node (lf 35736342749201) (lf 3342721) (lf 855771896036704288) (lf 35736342749201)) (node (lf 69823350956091) (lf 1135026961925505114) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232641470535) (lf 7896134307331279798330) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 13758472331) (lf 1148555360443678910) (lf 5903624713299868942348) (lf 13758472331)) (node (lf 12416524453) (lf 981879282806915077) (lf 990896377800884286) (lf 12416524453)) (node (lf 13624729795) (lf 7527136360068471586846) (lf 13624729795) (lf 13624729795)) (node (lf 2072797) (lf 8855419045659984740416) (lf 2072797) (lf 2072797))) (node (node (lf 1237015) (lf 3162407) (lf 8191237152325639897102) (lf 1237015)) (node (lf 1071961176328683662) (lf 1080966174210916410) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 13893214411) (lf 7822257251347178405932) (lf 13893214411) (lf 13893214411)) (node (lf 1062977070778040484) (lf 9298122900026426048596) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14832607387) (lf 3227993) (lf 7674638250666331865110) (lf 14832607387)) (node (lf 9076626847213796245654) (lf 954876379626373198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1712209) (lf 7600923349557583544374) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 1022420479036063758) (lf 7584194637) (lf 7584194637)))) (node (node (node (lf 1630343) (lf 8523800679) (lf 124806381633584) (lf 1630343)) (node (lf 1319057) (lf 774706006386376734) (lf 8191210142822503530532) (lf 1319057)) (node (lf 17114341567) (lf 1135033558256893957) (lf 17114341567) (lf 17114341567)) (node (lf 1108003719927611542) (lf 8855401027962940342330) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 113810124955787) (lf 3326211) (lf 8117423153333391573004) (lf 113810124955787)) (node (lf 12550758563) (lf 837769595174993974) (lf 12550758563) (lf 12550758563)) (node (lf 8412634141899923931268) (lf 9298077834343338311710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070935) (lf 9298086866831360507980) (lf 14967070935) (lf 14967070935))) (node (node (lf 7896026202252887867526) (lf 3408183) (lf 8117288049742616723476) (lf 7896026202252887867526)) (node (lf 132504104607917) (lf 963875879145439237) (lf 132504104607917) (lf 132504104607917)) (node (lf 59929625468941) (lf 7600977387255553949740) (lf 59929625468941) (lf 59929625468941)) (node (lf 57731273498665) (lf 8486529212276024311894) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 990895282853150860) (lf 3424613) (lf 8191237156723686408214) (lf 990895282853150860)) (node (lf 1515673) (lf 1135020364855738446) (lf 1515673) (lf 1515673)) (node (lf 14027432137) (lf 7822347328837284118582) (lf 14027432137) (lf 14027432137)) (node (lf 16980484269) (lf 1022425976996937748) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 1187973) (lf 16577798329) (lf 1022424880303865918) (lf 1187973)) (node (lf 15369281699) (lf 963857190736281630) (lf 8117504237917893689392) (lf 15369281699)) (node (lf 35738356162593) (lf 1144052852273938439) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610379350219) (lf 7600977398250670227520) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 11879456911) (lf 3162383) (lf 7674521152677973508110) (lf 11879456911)) (node (lf 103915728511147) (lf 1026920779524898870) (lf 103915728511147) (lf 103915728511147)) (node (lf 127008023060679) (lf 8412679154799943008286) (lf 127008023060679) (lf 127008023060679)) (node (lf 122609976598687) (lf 9371927886321861476428) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 12416393367) (lf 3260741) (lf 8117423157731438084116) (lf 12416393367)) (node (lf 12685090995) (lf 1135012667535654917) (lf 12685090995) (lf 12685090995)) (node (lf 8707854109071898132676) (lf 8855392013067104190508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855486620552901755048) (lf 9298240002412830916708) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 52228882915343) (lf 3506539) (lf 7674638252865355120666) (lf 52228882915343)) (node (lf 105016045559963) (lf 1080980467862077524) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698602707) (lf 8855419040162426601526) (lf 14698602707) (lf 14698602707)) (node (lf 17114718415) (lf 1022438071759241238) (lf 17114718415) (lf 17114718415))))) (node (node (node (node (lf 1597573) (lf 1085498367650955440) (lf 1022421579755667488) (lf 1597573)) (node (lf 122608365592731) (lf 3473789) (lf 6936768493214165762080) (lf 122608365592731)) (node (lf 12685107373) (lf 1144031961552699397) (lf 12685107373) (lf 12685107373)) (node (lf 121510330671253) (lf 9298023806540972556346) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 10403045515) (lf 114852565098911132447113276) (lf 1022439174492110918) (lf 10403045515)) (node (lf 7046766631) (lf 837764097751072812) (lf 990895278289256508) (lf 7046766631)) (node (lf 106115557105825) (lf 9297978755151535980574) (lf 106115557105825) (lf 106115557105825)) (node (lf 1810651) (lf 8486457142587358347328) (lf 1810651) (lf 1810651))) (node (node (lf 14161240211) (lf 3490079) (lf 8191075022739054264334) (lf 14161240211)) (node (lf 12819243151) (lf 954865384510095418) (lf 12819243151) (lf 12819243151)) (node (lf 7047159881) (lf 7527091331768779194412) (lf 7047159881) (lf 7047159881)) (node (lf 1859779) (lf 9298122896727891165262) (lf 1859779) (lf 1859779))) (node (node (lf 14698373275) (lf 3244369) (lf 7010483406417541988374) (lf 14698373275)) (node (lf 101717107957911) (lf 1026932874287022156) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912858267791) (lf 9372080991117006307372) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056431) (lf 1022424876948422668) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1155205) (lf 2023603) (lf 1022420480646676518) (lf 1155205)) (node (lf 1297071879269629968) (lf 112159246352389) (lf 882793493800976416) (lf 1297071879269629968)) (node (lf 34638576148511) (lf 1035953265466703877) (lf 34638576148511) (lf 34638576148511)) (node (lf 103367511432038939215151126) (lf 8855364999165921312826) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 13758734477) (lf 8523849841) (lf 8117243009348296425484) (lf 13758734477)) (node (lf 15637881001) (lf 1026915281966759980) (lf 7674737355146901635140) (lf 15637881001)) (node (lf 1613893) (lf 8043645194133278556190) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 8855464081656258527296) (lf 16980353229) (lf 16980353229))) (node (node (lf 47830836371475) (lf 3309863) (lf 8191345238716696985614) (lf 47830836371475)) (node (lf 11216124835161333661712) (lf 1144016568389681157) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 13893198019) (lf 8486340038001930223660) (lf 13893198019) (lf 13893198019)) (node (lf 57731273252903) (lf 8855419056655101018196) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12684894349) (lf 3391835) (lf 7010591492808599076886) (lf 12684894349)) (node (lf 11511056563710617518104) (lf 981897974504865797) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 62127843418129) (lf 8412580088802280210486) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315693613) (lf 1022431474152505358) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 335877) (lf 7986798647) (lf 1022424879901212728) (lf 335877)) (node (lf 1335331) (lf 837756401169678366) (lf 8191210143922015158310) (lf 1335331)) (node (lf 12819325087) (lf 1144040757645852677) (lf 12819325087) (lf 12819325087)) (node (lf 48934106603545) (lf 9298140900131284402234) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1140973581) (lf 3383707) (lf 8191237151226128269324) (lf 1140973581)) (node (lf 33538124898317) (lf 918834384642424837) (lf 33538124898317) (lf 33538124898317)) (node (lf 1630279) (lf 8412643126002923978782) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 8412670172889455689804) (lf 14967038159) (lf 14967038159))) (node (node (lf 1677910037) (lf 3359035) (lf 828743701202665492) (lf 1677910037)) (node (lf 8855301943827363070096) (lf 981890280809250880) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 100344827939109294114947084) (lf 8855355984270085161004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960214593576) (lf 9298239994716249522262) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 34636831121435) (lf 3359079) (lf 8560226081394077073430) (lf 34636831121435)) (node (lf 34638710399003) (lf 963886877416013908) (lf 34638710399003) (lf 34638710399003)) (node (lf 16174948553) (lf 8855364996966898057270) (lf 16174948553) (lf 16174948553)) (node (lf 8523751535) (lf 1022439171136667668) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 1253521) (lf 16510681272) (lf 124807321157694) (lf 1253521)) (node (lf 15369347237) (lf 1026907583170199557) (lf 8191210153817619808312) (lf 15369347237)) (node (lf 4362575929) (lf 7084324430306089467934) (lf 4362575929) (lf 4362575929)) (node (lf 9224371956933029675210) (lf 8412634137495366893632) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 14026940557) (lf 3178773) (lf 8559964868217642598414) (lf 14026940557)) (node (lf 97318390243469) (lf 1080963973643681799) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023109831) (lf 8412697169198452523038) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967087313) (lf 9371972922318135263308) (lf 14967087313) (lf 14967087313))) (node (node (lf 1269787) (lf 3227975) (lf 8117459186528457113620) (lf 1269787)) (node (lf 12685090965) (lf 1144019866924613637) (lf 12685090965) (lf 12685090965)) (node (lf 8707854107422429315212) (lf 8412679162496524402732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892971) (lf 9372026979807314968678) (lf 892971) (lf 892971))) (node (node (lf 52231030431767) (lf 3457393) (lf 8560081968405024210970) (lf 52231030431767)) (node (lf 9224227824150619963546) (lf 1144030862041055237) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14698569875) (lf 8855464076158700388406) (lf 14698569875) (lf 14698569875)) (node (lf 62129856913489) (lf 1022413882771505178) (lf 62129856913489) (lf 62129856913489))))) (node (node (node (node (lf 1597575) (lf 958547) (lf 1022431475360464928) (lf 1597575)) (node (lf 122608365592719) (lf 3383707) (lf 8191147090228696973344) (lf 122608365592719)) (node (lf 12953559213) (lf 1026940570868416602) (lf 12953559213) (lf 12953559213)) (node (lf 990909030104334484) (lf 7896125300132025040954) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 7453250302387237781643) (lf 1139548160517701820) (lf 1022439175163199568) (lf 7453250302387237781643)) (node (lf 3825606697) (lf 864785695515344940) (lf 882809986475393086) (lf 3825606697)) (node (lf 869299194305052832) (lf 7600896314765679738910) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 139103053766861) (lf 8043744292016778559552) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 10182981044251920580612) (lf 3244321) (lf 7010609502809062080526) (lf 10182981044251920580612)) (node (lf 12819193999) (lf 981886982274367546) (lf 12819193999) (lf 12819193999)) (node (lf 14027399365) (lf 8043600165833586163756) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280644) (lf 9371927887421373104206) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10805797005) (lf 3424597) (lf 8117288050842128351254) (lf 10805797005)) (node (lf 101717107859607) (lf 1080976068271767557) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609439695047) (lf 7896044233139708969014) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859755) (lf 1022438071088152588) (lf 1859755) (lf 1859755)))) (node (node (node (lf 1105927) (lf 1859795) (lf 1022431475763118118) (lf 1105927)) (node (lf 12953329823) (lf 119855827861509) (lf 8191246169420499304480) (lf 12953329823)) (node (lf 106115691405495) (lf 1135032458745249797) (lf 106115691405495) (lf 106115691405495)) (node (lf 118211661586583) (lf 8043735281518988918842) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 43432789794827) (lf 211114689265776) (lf 7674566187574735667212) (lf 43432789794827)) (node (lf 3959775243) (lf 1080958476085460997) (lf 8117504248913009967172) (lf 3959775243)) (node (lf 117111747289283) (lf 9298023791147809767454) (lf 117111747289283) (lf 117111747289283)) (node (lf 52232909938719) (lf 9298194946625347829824) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 84023517546404981246148614) (lf 3457325) (lf 6936651393026784149524) (lf 84023517546404981246148614)) (node (lf 12953460909) (lf 918839886025949248) (lf 12953460909) (lf 12953460909)) (node (lf 14698504331) (lf 7600923344060025405484) (lf 14698504331) (lf 14698504331)) (node (lf 128108608413863) (lf 9371972926716181774420) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14832279693) (lf 3539291) (lf 8117414151631694954518) (lf 14832279693)) (node (lf 1515703) (lf 1026933973798649934) (lf 1515703) (lf 1515703)) (node (lf 12396716465226405969936) (lf 9371810780636921724982) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177957) (lf 1022401787740766228) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 598033) (lf 2023639) (lf 1022425979681292348) (lf 598033)) (node (lf 11476967587) (lf 918821190502694917) (lf 6936804530807277813808) (lf 11476967587)) (node (lf 17114325175) (lf 1135039056419192944) (lf 17114325175) (lf 17114325175)) (node (lf 1549287205720621080) (lf 9298185936127558189114) (lf 1549287205720621080) (lf 1549287205720621080))) (node (node (lf 2214731789) (lf 3260681) (lf 7010429358823966933006) (lf 2214731789)) (node (lf 33538124849165) (lf 927841587856785462) (lf 33538124849165) (lf 33538124849165)) (node (lf 56630687883331) (lf 9371873817837565493278) (lf 56630687883331) (lf 56630687883331)) (node (lf 14966972575) (lf 9371900864724097204300) (lf 14966972575) (lf 14966972575))) (node (node (lf 2214797333) (lf 3506491) (lf 7305757411287486660628) (lf 2214797333)) (node (lf 1532083) (lf 1026926277217255488) (lf 1532083) (lf 1532083)) (node (lf 114912724082829) (lf 8412643133699505373228) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257833) (lf 9298185953719744233562) (lf 15638257833) (lf 15638257833))) (node (node (lf 52229017165847) (lf 3506535) (lf 8560289131788860375062) (lf 52229017165847)) (node (lf 34638576050203) (lf 981901276059746388) (lf 34638576050203) (lf 34638576050203)) (node (lf 5839167571) (lf 8855392018564662329398) (lf 5839167571) (lf 5839167571)) (node (lf 8523735119) (lf 1022413882503069718) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1646745) (lf 1040507) (lf 1130525565012131902) (lf 1646745)) (node (lf 10846928731713944436742) (lf 1035914784774340638) (lf 990893079266000952) (lf 10846928731713944436742)) (node (lf 35737953509409) (lf 7895981169550786134046) (lf 35737953509409) (lf 35737953509409)) (node (lf 9224371956382669815962) (lf 9371864829330008408128) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 7674638256168252850316) (lf 3293461) (lf 7305604285601620901902) (lf 7674638256168252850316)) (node (lf 103915460010125) (lf 1135007170716205110) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466157489772093574) (lf 8486529181489698734110) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 14899970256) (lf 9372026965513663807564) (lf 14899970256) (lf 14899970256))) (node (node (lf 50031738707979) (lf 3391821) (lf 5903651740395191353366) (lf 50031738707979)) (node (lf 103366442500244) (lf 927853678659469317) (lf 103366442500244) (lf 103366442500244)) (node (lf 44535523106831) (lf 8412697176895033917484) (lf 44535523106831) (lf 44535523106831)) (node (lf 909355) (lf 1022395190134030348) (lf 909355) (lf 909355))) (node (node (lf 86441664369572064459407374) (lf 3391859) (lf 7674701303260138422298) (lf 86441664369572064459407374)) (node (lf 35738222026797) (lf 981902375437156438) (lf 35738222026797) (lf 35738222026797)) (node (lf 46734814781461) (lf 9298194941127789690934) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225344864161882050265136) (lf 1022424877887946778) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))))) (node (node (node (node (node (lf 286739) (lf 132507057856689) (lf 1022438072027676698) (lf 286739)) (node (lf 122606352326807) (lf 3449251) (lf 8117504225823265783834) (lf 122606352326807)) (node (lf 12953559227) (lf 1035945568885194757) (lf 12953559227) (lf 12953559227)) (node (lf 64327672045637) (lf 7600923351756606799930) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 1812045835) (lf 2056411) (lf 1022439174357893188) (lf 1812045835)) (node (lf 15503515811) (lf 1134993976576671774) (lf 882808886963765308) (lf 15503515811)) (node (lf 106115691421881) (lf 9371720695450234617886) (lf 106115691421881) (lf 106115691421881)) (node (lf 68725718556749) (lf 8486430120989594075200) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 3422740499) (lf 3277079) (lf 6789122473134578204686) (lf 3422740499)) (node (lf 8707709976289488486540) (lf 864793391962521658) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973286983) (lf 9298194927933650157598) (lf 5973286983) (lf 5973286983)) (node (lf 14765654176) (lf 8855392031758801862734) (lf 14765654176) (lf 14765654176))) (node (node (lf 10671579275) (lf 3359055) (lf 7305604289999667413014) (lf 10671579275)) (node (lf 30239992635415) (lf 954875280248963148) (lf 30239992635415) (lf 30239992635415)) (node (lf 100949364644900102929465358) (lf 9298185928430976794668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 109412288176133264657432618) (lf 1022407284762116108) (lf 109412288176133264657432618) (lf 109412288176133264657432618)))) (node (node (node (lf 1597603) (lf 811091) (lf 1044959918857977888) (lf 1597603)) (node (lf 8191210140627843072142) (lf 3539327) (lf 8191201133424225517600) (lf 8191210140627843072142)) (node (lf 1564735) (lf 1080983766396960858) (lf 1564735) (lf 1564735)) (node (lf 52232775721031) (lf 9298077849736501100602) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 9887797121270329483268) (lf 140204310257855) (lf 999920070199853148) (lf 9887797121270329483268)) (node (lf 12416524455) (lf 954857687928700972) (lf 936853182003937342) (lf 12416524455)) (node (lf 13356277955) (lf 8855274911780210950174) (lf 13356277955) (lf 13356277955)) (node (lf 1810645) (lf 9371909865326282195008) (lf 1810645) (lf 1810645))) (node (node (lf 14295441557) (lf 3227941) (lf 7674701296663068655630) (lf 14295441557)) (node (lf 1071953479747289230) (lf 1035930177937129530) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5302231115) (lf 9371765739143089799212) (lf 5302231115) (lf 5302231115)) (node (lf 130307766132933) (lf 9372081009808703979598) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14832328853) (lf 3490135) (lf 8117315072439892623382) (lf 14832328853)) (node (lf 7010591510958326464662) (lf 1144026464464650316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8781650092566125297806) (lf 9297996782744185028662) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 1022401787338113038) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1171591) (lf 8389566549) (lf 1022424879364341808) (lf 1171591)) (node (lf 12953329817) (lf 138547525812229) (lf 8117360116132747804708) (lf 12953329817)) (node (lf 106115691372703) (lf 1144039658738401380) (lf 106115691372703) (lf 106115691372703)) (node (lf 1108007568553951430) (lf 8043744288718243676218) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 10671497359) (lf 3227907) (lf 7010609501709550452748) (lf 10671497359)) (node (lf 1400995) (lf 1144008871808172037) (lf 990906273405534288) (lf 1400995)) (node (lf 125908377215173) (lf 8043699237328807100446) (lf 125908377215173) (lf 125908377215173)) (node (lf 52232641437727) (lf 7822347340931912024140) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 118209782210711) (lf 3260721) (lf 7231844334202947633172) (lf 118209782210711)) (node (lf 12953460881) (lf 954868679756480517) (lf 12953460881) (lf 12953460881)) (node (lf 44535388872717) (lf 8855301941074556616748) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 8855419057754612645974) (lf 1908841) (lf 1908841))) (node (node (lf 990895282853200020) (lf 3514795) (lf 8117423158830949711894) (lf 990895282853200020)) (node (lf 12953526425) (lf 1080977169327194190) (lf 12953526425) (lf 12953526425)) (node (lf 16174948559) (lf 8855355989767643299894) (lf 16174948559) (lf 16174948559)) (node (lf 15906676941) (lf 1130506870495608852) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1253511) (lf 16577781975) (lf 138001326473276) (lf 1253511)) (node (lf 10773096719422698307588) (lf 954849991347306526) (lf 7674728336952530599984) (lf 10773096719422698307588)) (node (lf 35738356260897) (lf 1144046255808168048) (lf 35738356260897) (lf 35738356260897)) (node (lf 104576584825608357357895706) (lf 9298239979323086733370) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 5436219409) (lf 3260685) (lf 6936651389728249266190) (lf 5436219409)) (node (lf 90673421238057828838834188) (lf 981884783251111990) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 113812943986883) (lf 9298113863140357341214) (lf 113812943986883) (lf 113812943986883)) (node (lf 140202699612367) (lf 9371909871923351961676) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 5973155865) (lf 3408193) (lf 7305766418486741418004) (lf 5973155865)) (node (lf 12282388627) (lf 1080969471201902597) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323533) (lf 7896161321232462676012) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241449) (lf 9372026973210245202010) (lf 15638241449) (lf 15638241449))) (node (node (lf 34636696870935) (lf 3391851) (lf 8117288053041151606810) (lf 34636696870935)) (node (lf 94905178115550791936065562) (lf 1035944471588290644) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14698586323) (lf 8855401025763917086774) (lf 14698586323) (lf 14698586323)) (node (lf 17114718439) (lf 1022425977131155478) (lf 17114718439) (lf 17114718439))))) (node (node (node (node (lf 1138821) (lf 1085498367919587504) (lf 1022413883174158368) (lf 1138821)) (node (lf 105014032031895) (lf 3391869) (lf 8560280126788628873242) (lf 105014032031895)) (node (lf 12685107373) (lf 1135024762163740677) (lf 12685107373) (lf 12685107373)) (node (lf 102762974708232082422267924) (lf 8412580091001303466042) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 10403029131) (lf 8389566525) (lf 124807858028614) (lf 10403029131)) (node (lf 2751782949) (lf 819749699107340332) (lf 8117459208518689669180) (lf 2751782949)) (node (lf 106115691323553) (lf 7600878300367170224158) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853205) (lf 7896161332227578953792) (lf 14832853205) (lf 14832853205))) (node (node (lf 12013723795) (lf 3277083) (lf 7674566188674247294990) (lf 12013723795)) (node (lf 11879669903) (lf 927843786745823290) (lf 11879669903) (lf 11879669903)) (node (lf 7047028805) (lf 9372080983420424912926) (lf 7047028805) (lf 7047028805)) (node (lf 811043) (lf 8412679181188222074958) (lf 811043) (lf 811043))) (node (node (lf 14698111123) (lf 3490127) (lf 6493974572352735019030) (lf 14698111123)) (node (lf 93696104730989123407757334) (lf 981896877879017548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122609573945547) (lf 9371981911925203976236) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941707) (lf 1022420478901846028) (lf 1941707) (lf 1941707)))) (node (node (node (lf 172037) (lf 2056439) (lf 1022431475628900388) (lf 172037)) (node (lf 10625612834976808763408) (lf 86870478536709) (lf 8117423164328507850784) (lf 10625612834976808763408)) (node (lf 35738356211743) (lf 1144034160575987717) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232641372183) (lf 8043708259921224646714) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 11611021453) (lf 1148555360443547838) (lf 7231790286609372577804) (lf 11611021453)) (node (lf 15637749925) (lf 981879285692973100) (lf 999903577189843006) (lf 15637749925)) (node (lf 14161600707) (lf 7600923336363444011038) (lf 14161600707) (lf 14161600707)) (node (lf 139103053717709) (lf 9298140903429819285568) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 30238650343447) (lf 3211559) (lf 8117459183229922230286) (lf 30238650343447)) (node (lf 1450033) (lf 1135009369000722437) (lf 1450033) (lf 1450033)) (node (lf 13758980291) (lf 7896044227642150830124) (lf 13758980291) (lf 13758980291)) (node (lf 8707908163813707907236) (lf 9371909876321398472788) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10805747853) (lf 3277145) (lf 8117360108436166410262) (lf 10805747853)) (node (lf 9076653869361651826838) (lf 954876379760590926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 44535523156041) (lf 7822284278442500816950) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194605) (lf 1130506870092955662) (lf 7584194605) (lf 7584194605)))) (node (node (node (lf 139271) (lf 8523800663) (lf 990888681689284656) (lf 139271)) (node (lf 1581217) (lf 819742002525945886) (lf 8117459195324550135844) (lf 1581217)) (node (lf 140200686117023) (lf 1135033558861054054) (lf 140200686117023) (lf 140200686117023)) (node (lf 1108007568553853078) (lf 9298122885732774887482) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 13892837519) (lf 3416479) (lf 8191210129628363997196) (lf 13892837519)) (node (lf 12550758539) (lf 864791188308672517) (lf 12550758539) (lf 12550758539)) (node (lf 8412670170696942895236) (lf 9371864810638310735902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967070927) (lf 9371873843126332932172) (lf 14967070927) (lf 14967070927))) (node (node (lf 7896026205551489900678) (lf 3424567) (lf 8191075026037589147668) (lf 7896026205551489900678)) (node (lf 132503030833297) (lf 963875882299736128) (lf 132503030833297) (lf 132503030833297)) (node (lf 100344827939109294114947140) (lf 7822338316140471222316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454243913) (lf 9298185951520720978006) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1302559) (lf 3457381) (lf 8117459187627968741398) (lf 1302559)) (node (lf 12953526441) (lf 1144027563506122757) (lf 12953526441) (lf 12953526441)) (node (lf 16174948557) (lf 7896134305132256542774) (lf 16174948557) (lf 16174948557)) (node (lf 15906480301) (lf 1022431474555158548) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1253509) (lf 2015464) (lf 882809988824203326) (lf 1253509)) (node (lf 11611218085) (lf 981871586225405957) (lf 8191291214212866113584) (lf 11611218085)) (node (lf 4362592305) (lf 1144052852877934716) (lf 4362592305) (lf 4362592305)) (node (lf 122610379350171) (lf 7822338327135587500096) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 14026940559) (lf 3211535) (lf 675618015336906766) (lf 14026940559)) (node (lf 97318390292621) (lf 1035927978913873974) (lf 97318390292621) (lf 97318390292621)) (node (lf 118211393151171) (lf 8855401012569777553438) (lf 118211393151171) (lf 118211393151171)) (node (lf 140202699579551) (lf 8486529206778466173004) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 12416393365) (lf 3342661) (lf 8191210134026410508308) (lf 12416393365)) (node (lf 12416606357) (lf 1135012668140126272) (lf 12416606357) (lf 12416606357)) (node (lf 8117504253868195217548) (lf 9298113870836938735660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 9372026978707803340900) (lf 909421) (lf 909421))) (node (node (lf 52231030431771) (lf 3285391) (lf 792718202718519322) (lf 52231030431771)) (node (lf 105015911211163) (lf 1135023662652096517) (lf 105015911211163) (lf 105015911211163)) (node (lf 14430134467) (lf 9298140897932261146678) (lf 14430134467) (lf 14430134467)) (node (lf 2089199) (lf 1022439171270885398) (lf 2089199) (lf 2089199))))) (node (node (node (node (lf 1138823) (lf 1085497268139327664) (lf 1130507970812559392) (lf 1138823)) (node (lf 105014031999119) (lf 3506557) (lf 7010555469509138186272) (lf 105014031999119)) (node (lf 16980091067) (lf 1144031962157006934) (lf 16980091067) (lf 16980091067)) (node (lf 120960574963908) (lf 9371810782835944980538) (lf 120960574963908) (lf 120960574963908))) (node (node (lf 13624270987) (lf 139105000063196) (lf 1044959921408114758) (lf 13624270987)) (node (lf 3288670245) (lf 864785690750451717) (lf 999902477678215228) (lf 3288670245)) (node (lf 106115288670369) (lf 9371765731446508404766) (lf 106115288670369) (lf 106115288670369)) (node (lf 121510733455565) (lf 8855392024062220468288) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 7748434236364146507923) (lf 3522847) (lf 8560009904213916385294) (lf 7748434236364146507923)) (node (lf 16040583345) (lf 963872583764852794) (lf 16040583345) (lf 16040583345)) (node (lf 13490512069) (lf 7600878308063751618604) (lf 13490512069) (lf 13490512069)) (node (lf 1859747) (lf 9371909873022863589454) (lf 1859747) (lf 1859747))) (node (node (lf 120409073901723) (lf 3260753) (lf 7305631311597431685142) (lf 120409073901723)) (node (lf 105015777091751) (lf 1035940071326973957) (lf 105015777091751) (lf 105015777091751)) (node (lf 131406606508239) (lf 7084387493895012302902) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958091) (lf 1022425976460066828) (lf 1958091) (lf 1958091)))) (node (node (node (lf 1220741) (lf 2056419) (lf 1130506871703568422) (lf 1220741)) (node (lf 1297071879269580816) (lf 113258757996549) (lf 8117450185926272122912) (lf 1297071879269580816)) (node (lf 69823216705591) (lf 1035953267547095140) (lf 69823216705591) (lf 69823216705591)) (node (lf 103367511432038389123694614) (lf 9298086856935755857978) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 7527046280383705464964) (lf 8523849793) (lf 6493947545257412608012) (lf 7527046280383705464964)) (node (lf 1400875) (lf 1026915282100977708) (lf 8117459212916736180292) (lf 1400875)) (node (lf 46734412128323) (lf 8412580075608140677150) (lf 46734412128323) (lf 46734412128323)) (node (lf 1826911) (lf 9298185939426093072448) (lf 1826911) (lf 1826911))) (node (node (lf 47832447049751) (lf 3375405) (lf 8560289127390813863950) (lf 47832447049751)) (node (lf 11216124835161333628944) (lf 1144016568860000314) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 14698537163) (lf 8855274919476792344620) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563847118798918) (lf 9298140914424935563348) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14832377997) (lf 3440987) (lf 7010609507207108591638) (lf 14832377997)) (node (lf 12953526455) (lf 981897977524863054) (lf 12953526455) (lf 12953526455)) (node (lf 12396576851988690042896) (lf 8486367065097252634678) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389501005) (lf 124804099932174) (lf 8389501005) (lf 8389501005)))) (node (node (node (lf 598021) (lf 7986667575) (lf 1022431476971077688) (lf 598021)) (node (lf 2617548835) (lf 864777994168942597) (lf 8117450189224807006246) (lf 2617548835)) (node (lf 17114325179) (lf 1144040758115811430) (lf 17114325179) (lf 17114325179)) (node (lf 12691760790363645214744) (lf 9371927876426256826426) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 2214731791) (lf 3178761) (lf 8117459182130410602508) (lf 2214731791)) (node (lf 33538393350181) (lf 918834388602028086) (lf 33538393350181) (lf 33538393350181)) (node (lf 47834058006599) (lf 8486430102297896402974) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 8486457149184428113996) (lf 17114587351) (lf 17114587351))) (node (node (lf 2214797335) (lf 3391803) (lf 8117396136133673811988) (lf 2214797335)) (node (lf 1466419) (lf 981890280943468608) (lf 1466419) (lf 1466419)) (node (lf 100344827939107644646129676) (lf 9371864818334892130348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257893) (lf 9372026971011221946454) (lf 15638257893) (lf 15638257893))) (node (node (lf 52229017165851) (lf 3408231) (lf 999881586957287446) (lf 52229017165851)) (node (lf 33539064487979) (lf 963886877550231636) (lf 33539064487979) (lf 33539064487979)) (node (lf 16174948497) (lf 9298086854736732602422) (lf 16174948497) (lf 16174948497)) (node (lf 7584211023) (lf 1022401787874983958) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 1384593) (lf 1900728) (lf 1022438074443595838) (lf 1384593)) (node (lf 8412490009117514285188) (lf 1026907585385365534) (lf 882806687940509752) (lf 8412490009117514285188)) (node (lf 35738221944865) (lf 7527046288075924013086) (lf 35738221944865) (lf 35738221944865)) (node (lf 9224371956933029675162) (lf 8486421113790339317824) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 11879587985) (lf 3195157) (lf 5903651735997144842254) (lf 11879587985)) (node (lf 130304007577765) (lf 1080963975187660854) (lf 130304007577765) (lf 130304007577765)) (node (lf 7896134315035445444742) (lf 8855419026968287068190) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14967087265) (lf 8855473095452583051340) (lf 14967087265) (lf 14967087265))) (node (node (lf 32437673615379) (lf 3260743) (lf 936830092259754004) (lf 32437673615379)) (node (lf 12416491669) (lf 1144019867394883648) (lf 12416491669) (lf 12416491669)) (node (lf 8707854109071898083468) (lf 8855401020266358947884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909411) (lf 9372081023002843512934) (lf 909411) (lf 909411))) (node (node (lf 52231030431759) (lf 3482023) (lf 7010609509406131847194) (lf 52231030431759)) (node (lf 9224218816401005428890) (lf 1144030862511161428) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8043744303020015894674) (lf 9298185933928534933558) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584161873) (lf 1022420479841370138) (lf 7584161873) (lf 7584161873))))) (node (node (node (node (lf 1204363) (lf 958515) (lf 124805307891744) (lf 1204363)) (node (lf 7010483411371519295630) (lf 3408255) (lf 6936804522011184791584) (lf 7010483411371519295630)) (node (lf 16980123837) (lf 1035947767908483077) (lf 16980123837) (lf 16980123837)) (node (lf 120960574849172) (lf 8043699252721969889338) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 1155085) (lf 2089087) (lf 1044959922079203408) (lf 1155085)) (node (lf 7046832169) (lf 918828887084204037) (lf 8117450202418946539582) (lf 7046832169)) (node (lf 869299194036617376) (lf 7822257243650597011486) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832853197) (lf 8412679173491640680512) (lf 14832853197) (lf 14832853197))) (node (node (lf 1243039678253408260) (lf 3277089) (lf 7231970431693979353102) (lf 1243039678253408260)) (node (lf 12819161231) (lf 981886982408585274) (lf 12819161231) (lf 12819161231)) (node (lf 15638012101) (lf 8412535047308448284716) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280612) (lf 9298185947122674466894) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12684894363) (lf 3473749) (lf 8191075027137100775446) (lf 12684894363)) (node (lf 135802102669463) (lf 1135019264605519877) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609439662223) (lf 8043618185729653817398) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056395) (lf 1022439170599796748) (lf 2056395) (lf 2056395)))) (node (node (node (lf 122887) (lf 1859763) (lf 124805710544934) (lf 122887)) (node (lf 1319071) (lf 125353386082309) (lf 990879885126467616) (lf 1319071)) (node (lf 12953575611) (lf 1135032459349426276) (lf 12953575611) (lf 12953575611)) (node (lf 135804653068487) (lf 8486457139288823463994) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 9961376916589078724614) (lf 211114689167424) (lf 6936714439023520940044) (lf 9961376916589078724614)) (node (lf 1417387) (lf 1080958477629521964) (lf 8560289157077627813956) (lf 1417387)) (node (lf 125907840311491) (lf 9371810767442782191646) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825364451407) (lf 9371981922920320254016) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 100615985504407) (lf 3506477) (lf 675621313871790100) (lf 100615985504407)) (node (lf 11879686289) (lf 918839886160166976) (lf 11879686289) (lf 11879686289)) (node (lf 8043708269824413548682) (lf 7822284272944942678060) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394310) (lf 9298194957620464107604) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14832607381) (lf 3244381) (lf 8191201127926667378710) (lf 14832607381)) (node (lf 12953526455) (lf 1035941170838618117) (lf 12953526455) (lf 12953526455)) (node (lf 14027448525) (lf 7822338321638029361206) (lf 14027448525) (lf 14027448525)) (node (lf 16980517101) (lf 1022405086275698708) (lf 16980517101) (lf 16980517101)))) (node (node (node (lf 335897) (lf 2023607) (lf 1130512370738184252) (lf 335897)) (node (lf 11476983971) (lf 918821194462494750) (lf 7010591507102250238000) (lf 11476983971)) (node (lf 140200551833759) (lf 1135039056553410672) (lf 140200551833759) (lf 140200551833759)) (node (lf 1794139) (lf 9371972912422530613306) (lf 1794139) (lf 1794139))) (node (node (lf 3288473613) (lf 3293449) (lf 8191020979543525720078) (lf 3288473613)) (node (lf 90671650296583557193433100) (lf 954863182198259717) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 56630687948871) (lf 7896161313535881281566) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114587295) (lf 8043744298613848326220) (lf 17114587295) (lf 17114587295))) (node (node (lf 3825410069) (lf 3522875) (lf 846758099712180244) (lf 3825410069)) (node (lf 1466531) (lf 1035933474257108997) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 8486430109994477797420) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 9371972930014716657754) (lf 16175145189) (lf 16175145189))) (node (node (lf 34636831121423) (lf 3539303) (lf 6493974574551758274586) (lf 34636831121423)) (node (lf 32439015923739) (lf 1026937269984591877) (lf 32439015923739) (lf 32439015923739)) (node (lf 6107603027) (lf 9298113876334496874550) (lf 6107603027) (lf 6107603027)) (node (lf 16175194343) (lf 1022420479572934678) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1646761) (lf 1007707) (lf 1022425980218163268) (lf 1646761)) (node (lf 10847144904496058220550) (lf 1080950779503951877) (lf 7231979464182001549372) (lf 10847144904496058220550)) (node (lf 4362543153) (lf 8043555122140730982430) (lf 4362543153) (lf 4362543153)) (node (lf 1810525) (lf 7822347334334842257472) (lf 1810525) (lf 1810525))) (node (node (lf 1204243) (lf 3326229) (lf 7674539167076483022862) (lf 1204243)) (node (lf 130304812884109) (lf 1144014369366392837) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486466157489704943750) (lf 8855464062964560855070) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 122060556337312) (lf 9372081008709192351820) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 10404368998033136959498) (lf 3440973) (lf 6493947550754970746902) (lf 10404368998033136959498)) (node (lf 101167016476820) (lf 927853682350473292) (lf 101167016476820) (lf 101167016476820)) (node (lf 52232238784527) (lf 8855419034664868462636) (lf 52232238784527) (lf 52232238784527)) (node (lf 811083) (lf 1022398488668962828) (lf 811083) (lf 811083))) (node (node (lf 88521357615255) (lf 3424627) (lf 8117423161029972967450) (lf 88521357615255)) (node (lf 68723839311931) (lf 981902375571374166) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133264076869) (lf 9298239977124063477814) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192074449) (lf 1022425977399590938) (lf 132507192074449) (lf 132507192074449)))))))
set_option maxRecDepth 524288 in
private def p40749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4114a1a943f1de615248395449910a2224a244ffb911239744438f5d287a34040bc88851ee250ec7fd9447090e51261de8462a88f20bc439543d905e50f4439544386960202a1ecc41187e1e54a1e8813101e0ad43b49443288b175c04054438f2a50f440787591ed61d1c40985ad110a3dc44448e5d287605b4a2185c71e3d510e4428f71109a1f6438588871eba21e441c882f0d7e14ac4528a2313ee26344ed858527f613543268f4e9e771a0479d543d905e50f44428f7111123974a1d88790f2a20343a387591ed621343ec870b047e1c1435b86d90dba22947a78f1f2883288ca0993faa87f20bca1ec80b10dd50ee2138437085a10e46fb8eb71a020efc11e94398692127aa1bc6bf1e2950d63cf85cf0ae606d438354339d6e1ee46a25431906e20bc3af887106e61cb21a8c35306a20202a17c2b908020f92a16c34128571f94194415982b2059c31a542987ca507c335542787620ea4086816d0295502e44386790cee1e5ca055425895e129c30b52ed83121054976542386d60da49ce53b3910a1fbc9d9542190fe0d640bc92fb0cca507e4af896b1379507644288610fce22b29fec85727f94df6441937ca7c34f84456541b826e50664db86371347281c4d146998bce1a624f3c7d70b621e1c4f38584a82f271c4c7541592d6257aa09c9f713b54b9636f92e4a7031e1c9c0895aa6ff220421b937ea82322041ac843507c1503e27a873ea81b4c3c506540b906622caa04c88108524dfa993c881085605e4a0383e30f0a4c9aa03c42b25c150162058195274d261e50e8986a70f1c2c9c3540385120c9aa00c0ed01a14ffe3cd883d0cf54ff609b8390a7f7137c39b53f9897a00a29fbc417111222629fac7bf11314fce09b91c6a7e317042d253ef8a5a15b29f6c51f01014e8644492d507ee4b5c1b4836b2741242e504890aa7d7247c9f4c8dd00c14b5644487a3059a0b3c96a49e793ce28444c453e78bc218d29f2c88908ae22c246ac8d5126d4f8e3e0880ca7c320d41f853df8fca204a9eec9eb0f0d4f6e3f088aaa7b31f9419253d78d26226a9cfc88910820da41b5939f0cf9283e4448695032a19e433b87a310820fe2467c8cf141d4f563e185cf0ae54e9e44482c9274d4f4e16487a4a7a3222416484570fde22cc41a83f8a79f033c2d353cd899215b29e5c5e50c954f263e780b5060d4f1e50e89b2a78b13d496853c38d66226a9e0c7e326ad4efe0868150a77b17a42f58028a7772224455464f90d6051c1d846498c9e20cc32453b98a7214d4014473b8e161cea9dbc7130fd213d44338744a72314b49c853b590c622aa9d9c45711594ec64d989e50cc6209c3c353af91aa27943c353ad8db21c129d5c8950f0e283450e89e4a753173c29f53a7887e0fd24ddc9bb25b24c72468c8d113754e9605a8308a74728444da53a18a7a4e7e29d8028a73b14cc2978028a61b4c344da539b813612c408a8028a7331d2439c5397a71228829cac7150e2e00a29c9ca15130327dc4c052fd8d524bf29c8c7cf26ad4e3e2ef86810cc54e361648328a6e34dc450d538b908219429c4ca0713b14b9e9738786a70f137c39d538593b627dc4d253838f0e26e49c0c9f713d54dfe1ac83e0a6fb1a9444b537b8cc615549bcc9b3143a25ea9bbc5ed0ca14dd62f0852b0cd54dce4d99371943a283246ec9ef11b94dbe25384f8a6db0574081811b04664dae47b93699416246a0c1c5ed0ced06060c1800303014d9e06e822ea6cb016c02a808701454d8e1ae83f0a6c30d6c1d552d190d24b429afc6f910254d7601b816f01014d6e12d8276a6b31c4438a84cc8b3b167425684f6a6af222416187a4a6ab14b43d25349857e4d229a9c04b054e02029a8c7ef08c54d3e33987a4a69b0afc3e7934b8a621e9231fc63f0c72210a9a4c7eb064d4d1e026851b01014d1624882f906a94d0e38993411086222423153418e2622144308842a67f066c0cf8380a67b06bc99dc1b50701249650589248027012c00953398546012c12d828aa66f012c15380138516004c0404971941225c2994c88510b24ca299ac7010dfa092412693338b9a0202998c23f0dbe1c02997c87b2656199c1f189b3103e4cb646a8a0d11294cae43d895512ba23544688a0d13761994333881d0ee62252994c7ef089a22b2993c82b0cd14c9644187c511314c8e44186ad083e226a990c3cf07a2020298fc3bf088a126a98ec87d10a210ec452531b8a42020298cd319112a283446a895513f60f843c0882ca6331dc43ba882d07c24c5e4ff8a0712b14c563478700a627179c34792f5910e1b3c97a53118fe216aa987ca1d12a94c364678a1ea617051c11452d3a5a619f2984c1470c954c1e1ae8380a60b220c3e6842511314c0e388872aa603221c298867aa5ff04ac0e352eb910e4baa97ec7cb113925a61e4837c91a7234c4b452fb82f20fa297cc13703f1091e123826f01014bde44385ed0dc24bd629b8674a5e7221c2f686e10a6e19f2978c71109921cca977ca1f12af28444ab52ed85860fd2975c5370bda19f2974c787143e4b9e50889e6a5cb221422788b0a5c721fc2ef86830cc54b8643f817907c94b7e50e8a1aa5bb0f2496dc12b06f94b664688a24a5af19ec42083f6a5ab19ec969c5f30bea00a2968c7130fd60a243a252cf90ca22ca34cc6990ce94b3603a807b06a9) (ReplayFast.packedGroup 6 0xcb2822c5cf10193e4e3f088ac97cb1f7c3a04a95952a31ac5ccc85910dd2a5654a8bcb171f1f8c2e3880c952b2a543628c1116ff21744374a95952a2dbc550c7e50692203a54ac7e50fba21f440685ad0b9e2e842938a950b0a263c4e38a2510de212c42f88a508622bea54ac86f10b6217462784df182127661df885f10e11cae388872a93672764503898a8e571d7c39548798f42221454a90450e8e1d647c98039006a2dfc6358c4f109a1f6455088891662221c6158037006a00ec384887910721e7c2b88ba10f6614a430d8bf11092177c25c86810e3a272450e89b313ca27ec334878707be20b25bfcb7f1f2600dc01a803b208a1d1c54a8887110a21e441c879f11122e3c2b8861b116e21143d8870918622cdc5d38bf70d0a0ffc25c889528e61c725c7ca951f2600d401c90450f422a825bfcf93006a00e48228a950f4251e4550c80b060a173c5504b0d87920dfa550c03700761d643848887110a21e441c888915421ecc5868c2b18d62cc46278ac30a520ae43ec878713d627dc4dc85c70c362f2c5f886bf271d2c363d9803700761d1c3848887110a21e441c8889108a51f49d549cf93ee273a550c03700761c245d38b99161a2e845508b8f0fb20ae43d888450802171c30d8b7f17ca1afc2958683265a4ec2a3ccf93006a00ec82287590e8e2a543cf8795102615c4a3c834928f54eae30d8be5962a2a9c5c28bf717ca2f6c20082b90fb214a434293aaa8fb21143d8803700721c2443c883b09721a1c38e89cd140e284c44a83fb070151ee42287b1006e00ec3848887110a21e441c888916aa2ddc5838b61167a1f6429486850c362d2425c85df0e3a27244e68a1d140e26cc4f28a130cd21e1c1ec8894a8f30d245b754438dba1c12476c03f141223b4060505b8876365a061c03f01853f1e3ec87369f5f1bcc3814f93905e416c822876b0f2a3f1c4098a951f263ebca21887291b7281446d8060a8ef16ec839d07300c151d626a85a4a8930184a248266a8e727345038a12a8e305b40405447a64221ca848cbe110e542364d48901941224025f0c17117c1417e73788b71db93ebe3ca8813108a1ec43ac87470e12221443c8839105e1e7c0248047009a16947d783fb288e1244326905f28ce1f6c83384df211a424442993fb13aa28744e48a0d0e3a225425a867f0a8a17fc2b68617170d51be3ed885527f6275c1c389fd942227f44165067982e418e45b8b50a0bf22145e88fe1916e2d127d7c88511120d247d78fe1167222dc5844fe187fe10041a08a9c9f5f20e4024804d105e19343cf80470f2a169483190671f5e417c7f0857d0c562eca7e3d04520b6175c7e3544f8462513c4824fc7905e21cc405876b1f8d51b60718236a8d700cc3029463023a51a64d588f7941623daa33cc59116e2d92a32c5270aa5518e286865ca8c340dc46c545f923a08daa2ec04700960c9a9b4c10102753e4e4178f9310e5238e9b488e2a8b7380c2148ec4a8b3213442a8e02a863281c4a74f93a08a3e4c3b5905b28623f1e1e68fc6a8631e547c994309f8f1e843ca808126a63f1aa2bca0728ab27fc41649ad940a26b2a29c91928a32824476544f940a2472a1bd44f286e3d22a27c6bb0d8a3c6a7c9d045152a416c4178873079a3e4aa1dd43b1c2a10dc6dd543b885a10c46d35017909a1f642d385a50d6e135445293970e6d3e4e3b58759105e21cca27880b0e8e1c24443887910721e7c3ca834b202e02049a38427062a0124629864d0b4a1f644268f932876304aa27c88518de510e1a583cd010151064298633270a1cdaa1ec6811dfd50ee4529441179941ae4c990379416238a7c9c6b71f261aec35f8c131e2a020407685a69f271adc6168f4901021b1407685a71e352f8607b8080952b416c41b882f0f2a22247c9944f17c21d7c407880d0e5621c439682b101f600ec0409353009a1d041e4906b152a2c245b29037080209d454e4a958f2a20dc4178741009a22144448a95206e22dc62c4a9588060ffc13a8a94a0d71e5441b882f0e8201344448c5316662dcc81b83fd04ea2b1281bd06b206e1cd482f4be1a0b61e54a238be105621dac407505b905e1da44374be1a89e510c5f09451069250f25f0d443288e513c7c987a10f2a2224409880f0eb251545f0905b01ea0c1c1e48e0f0802351282dc3c916b62d740404be1910a1e843ca943b077e175c0098be11f8f011c1934be1a0ce20e4990935d00763f1c82d861b0c0a2f82a21d44f0f2a510c409945328ab30fc6209444a8a71194442943aa89b03e40405443a89e510c442944ca887513c61f8c412885514661f8c4106a23ada125c24b0941513e1e694469f2720bc7c98872a863175c4095337983a306c0404f93a8623e4c4428795208a0ad43b48759079a513c3ca848709220efc40985d7266d513ea1d8813287a513645b834b1ff550f6442943ca897252411b89c51241512649288d8a66f1e843ca9337064950eea2488b716b6175ca1d54498bae3feaa1fc957129950f65ad834b28773fec04088b716b950d632e88dd80c223744d75073a0e6236a83cc51102ca19742dec5bd135a41ce5028994a08b20bc43750178f421e549a98081008e0cb2493ca05124d3fee6228c4701013e4e417887308363fec0d681a9033e50f44428f7111123974a1d8eb72892405c7c990790906)) (q (ReplayFast.packedGroup 6 0x2d8642e864916c2192a5c2c85d0c92192c28c8b61895e13e2591c16d10e52c5e41a886e961b1f8c29685a695db179c42143c187820202570cebd09be3a9256dd0dd22d215f48b34acda2564aac2be92a4955348a4885857d24552a4e024804b07612a3e8f3919d03ca444a53bc7e30b82204a2e5c7e30b96204a009c581002529c626f92c493ff0d244ff4a4b90ba191a4ffc3bf088a2556127849e91ab091424f466d869a0c2a2fec8d512a900563898bba8027004c43d803b0e5600dc43c9485002a2d6c54c87090f622114a3c8ad113b62c1c15c840106b217f44b38b7710a24dfc4aa8959143a281c50689ff112a20b433f866c92cf21647c945fd86b2521454c8401057200ec3958b5b108a1ec4384887b006e109c1f0895512b228745038a0d13fe225433f85fd16ee2144416866d8bb6186c8378c4e8bfb19fc01d872b16b62114384887b006e21649ed90ab16c2215441685db0c3a2d2434186d116a9005600988b7002652144ed887b00761cac43c9479186221649ed8f9308c200545918aed156a29dc586911e802b004ca4289db002a018e20183ff15250056009948513b621e4a3c8c3110b23e4c23093db0fca005418688130da200440078199006e00d49af8966802b004c43d948513b621e4a3c8c3110b24f6c7c984610e1221142138a8f14961f9400a883f0f4a1b442fe401590f651e4547801100de018c0a4803700720dfc1d98a710da21adc01b803b15521b5c36d85fd0f4a20f430d8015223e05e4995867f0d061a148378b84802b1c4c031801500e613dc5928b17161e137c09b8fe68bfb1b6c01a800f002a00ec2fe853f0cda15da554cb1d0dae0d6488f8bfd129f256442b8137140e253c1c64a7195260d6436b86d115522abc42b813702f20e34a1f83e29497294c5258359223e1b5c368895914d629c450388570bc25152547c6b7159a2a3c52782b90dae1b6c3688ae115b6441c5734c3190f600ec3958037166e31145648b0107fe1ec4422911f12aa287450688950cfe41bc5d386850d0e30c45fb85e70c35441e29581790bc250a2855c7132155432e42c93b2927b27dc49e50ab8fca1d643a08311143541be01a803b0b9e15da627cb3d0d0e2d22601c52b25c52f9601b8039260d2f2e8c8910703ca47825ddc75910b62f92586c95f12d626f435b806f00da01c403986d10dae1b6c99b8c03177605e49ba4a958fc6171c4094a1b8eb21f7c40749e58bc21aec332498d93ee26324b3c6f5038919b6336800f002a1b6c355853e8bfb163c00780150da24ea2009c013107e17f401b8039161917f6009883d107e2a543ac8c4f0e8e00ec3958c3f006e00e45b79485158651e457d88550702186c5f894870bf721243da87091102447c1ac895512b2287450389c913fe1c7441685fd0bf63f42009c0370072520c01b803921962dbca428ac328f22bec00989db1662447c4ac8a0713fe255450e89c907fa0d644408a950eb2313c42a803b0e5630fc3da8747006e00e443c886d17962fc430d861f108206e41c040138026160601b80392905004e01d872b187e521456187b5007221e45b7858128f22bec0098a1b16620ae41fe8429223e48444aa8a1d090624dc170401380761cac61f8a950e8e52145618b6f0b0251e457d806d00e201bc3ac807300261ed43f2870910f2279440989671662447c4aa8a1d13921c7c42490aa93cb00ec3958c3f152a52145618b6f28f22bec3da87e50eb2313c384887913ca276c837885908c5276e01b803906ba10441c04581a90a1f9454a8759189e00ec3958c3f00de01b401b803900e201cc43c94790026160440989db21970dfc5d0c83510e5276e561947915f621545b787470e120ecc4368ba121960c9445682c918d62cc443e87d906b2447c4ad895912be27dc503896b13b6253c5138fc7071a229426a812d0d6e18bc3248c10a19721545618b6f0f6a00dc4b38b3111020ff41ac911f12aa256450e8a07139227fc5e590ab93d62fc25e5c70910921c7441685db0bfa17ec421836d22bd27ae01b803b28fd259e036800f00c60b2422a83270f4a16440684581952a1d64627803b0e5630fca428ac328f22bec42a8b6f0f6a1f943a38709006e00e443c880b12ce0dfc41a835d17422cc444082b9223e256c4af89f712d6276c4f58a2720de22b463587d9114a3f1c3c386b709aa14942c085a1179541bea428ac316de2bec598911f12b627dc4f582b911021f9418689e50f4a118c29293db0f0e1f6c36d8bca92cf01b4038806f00e651e40098afb189e1d1c01b803b076621b45d08967109251fc5f84ba1884e10c44568c6a92cf2bec5d0896694370b24208936293cb0c3422a84610f4a2cc4635852511020ae488f87d92701259e19788550f6a1c2401b80390e3a27244e58a1d142225544f28a1b12ce41bc88f8b3106ba0b241c0832d07f6121486590aaa23f0ae41fe9408a1974ecc22a8c6b150a21f43ec81e1114941be01a803b061e0c543d288ad20de432c2928c6b05a61f643c350ab806a00ec855847b05a6447ca04948788222cc2a42c03500720d0415f8304a9070f2420d8382a9031e644094ba18e0e1aac3538ba109722fc2a3fc6a70c3d4c5e98b882ca8fb137c95c547b8daa1c12a3cc03700720d6c1de837ea8c320c443753b1862a41b29d5d46100c14cb63f282c908a2) (q (ReplayFast.packedGroup 6 0x202a62c8531372530ea0994bf140553066f38dd509be1f6c42986b7192637b437985e10a56432c6d281790cd626e4a098737297f1d1c43b54bd8fde4ed2a5dcaf715e6109c21c8da50592103424c849b07e20d0c41a9090a9731134a5bc7ef1161509e15f82c9284e348aa5ac41f113552ce3e384c926051a763e5869d112d52c63e2937c919b14dc466549d8a56527497154af931a26e2a56c7ed276952ae3e586af112d51566ee867510665152a54c7cb0d6a225aa53c76710ed52962f08685294714a433154a18e8e135439b549f8d2219d2a07c7ed281d52764dc898d0b0d526e34a8674a9330acc3b654978f8a52563568896a927177ca48c52b0cc5523e306899d136d52360128148a91704340a454898c92191c2f88148a8ff1d1c38e546f8d9a17b433a5455a6f621c43d387c50f961d1c6fa8dc728832124a17c4b90e3950a63d88894a84f10046d254218d921b1c7008dd527f721649f0c7ed11554f7645b8db8a7af1fb4a2a53a59316268c31945a38f2e168a9c7c4a709f523363498674918704c409a88c311994dee44b86a926fa1a4c6e38ddd1bda275629489d4a6d31c2ca37501790fa405a9a2c8812851279e29389e6a66b21fc9bd53198d564cd297dc87b26314b5e15c947e8283019c0a052d38e1651028f3c435284141e654994269f8f221c9694c3181ca41e25f0c85327f52bb644393d6945b22149f04a2b91124b5a50ec88125f5284638591e6941721ac6184a09906621ca503c88715d92816020936894071c2c7e3466d8f8619b2500c2b117c1279643e89e493f7217432649f7910250ba4f7c7cf2749275643f938e939703cc9a243e591020f9238ec7090e39046e017811a8e6f1c2c39b4269806209a2133c03104cd12ee01984ba814700b405140a5805a0292053c02d014d04f6020813c8277010409d4139808204e205fc03f017d030601f80c0818b00fc062427f808609fa13ec04304f9047e017811e823b00bc08e44e3808a138a272c04509c9138602284e08e731c2c39c4939942224e24beca1112f9266e508899a938f28444e548df943a237a4cbca1d13a923264f788c892db27bc4b6493393de24ca494c9ef1251239e4f788e6928f27bc4a3497793de265a4bac9ef12ed231e50288c6926328144984905940a241247cca0511f125ae5028974928325ac4a0491792d6245a4d3c9c7134d26864e389a09307271c4c14915938e24524fac9f727b927364fb89f4933b281c4ce49c3940e27324b1c963138525be4b1896e93c7258c4f149b192c626c24f0c963145925e64b18978938b27144f04949938a252249ac9c5126924ae4e2892a93db271451548c5941623124b0ca0b12c1230e50488c2925b2824496482d940620b24f4ca011059237e4fd882c8f0f27b43c348d993d21e1a030c8df00c1235e46c8060919b235c030400d919a0032464c8c90019232e465800c918f231c00648c5918a0032a43c4b90f6621242ab809f06120994392495f92be25ac51388a4a7331f4c3859398a90b1b0c21c817907c620ac43e83e50f0a20943be88a5136b287c50889b50cd50f8644083e087d322041f443e391020f8a1f3c88107cd225643d8894914b21f4452466790fe199a335c87f0cd5198e43f86628ccb21fc332466990fe19a238fc7090e3d1c8e38487228e431c2439047258e121c922c6c04d0b19464602391908b971f0c2e54967910a259a7c9c8851f2550060239400961b17045864a778f8229da43cc88310f14bb644492eca85b0afca1653f591064fd29edc88527b54f963f793e4a76b22149da53c391064f0a9b7c04d26dd4efe02493bea5fb220c97e4183910e060a9b1c88926c51676026859ca6b70a8c9ad428b80960a2a27dc04d09f513fe02684fe89f3013427c44f7809a13da27ec04d09f922be44288ae915b221445648b1910a22c2455c885115522ce44288b2a59f22149674277807209da33cc8870cf119de443867687f322241fc467d910e19f233ac8870ce919ee443867a8d33221c34c489b9106226a131c71704c512ce38a84b28e8b1c4c3a2414b8092052a0a6c049029905460248150829f01240a740d1808e034205bc035016d052602481488e5b1c4439647318e221cc23a1c7130e851d0638987408e7f1c4c39f44cd80761332265c03b0995134601d84d0899f00ec26744d38076134a1f8c88907e10fce44483f287eb22241fa43f791120fda397c7110e5d1cce3888732913b220c44e48999106226244bc883112d478602391e0a2d321ec8b4510790f6441a395c7bd0e55520e3e19484a7ff221c9ff535980764d62a3fc40128d705e499592e0a81f2214a0748c391860032a2ac88510b2503e36d88aa812f025c3d253a989f61c542578842a703210c08b921ea6eb1e7416782cd10864c262f785f10051487e3ce921ea4bb0584a35521f8f3602749ca5215a4ba487c23f9214a4bb1204241925ca5b3009400f853ea42307340e3808f016d479e3ec8738931f21f43ee8587114a4b644c751e181de16448c8458d8b1a12b427c5191812e03425ddc71305122eea8b4c87f110239528b3c75f10dd441e43f887d1ed1437642e87e30e261d64a074b6196c2013432450ab8e121c2c7b5506f8902486a2e5c34f0b95313e104821d0e0930c636c930887830f0c1e04b8590ba21ca0a0c1411709) (ReplayFast.packedGroup 6 0x109c21c843328ae36946dc8357081a53b25b0c8b7294e2e121dac85d00fe01f403c85e510de4d1c28f864d076a186a57acdfb19261b5ca828de6919b234441648c38972523a1dac1090291028605094c919260ed4a108de6876b53241da8c9310ba2d84a568e010d8637b42f692eb0c961376086825582da0522050d4c9076a37ec57b8af115ea2bcc649949b1bce544c700926b26f637fc441923d1bda14dc98988cd0d261a745768ddd108220cc2f985f50cf2225c6e393a9099605443c487c50f9a16842d58df52a16348c2e480950972107c0cf80b700524afc8e692b91b7248e486a82550e9a1d2c26e822d0142230a91ed37b1bfe1f64429923d1b7210cca6a523d95ee2bcc1e893212a1a52d49c694bb1bba287c91e8dc6a6f72bdc57988b71b720f44990950d0b924e3438194e129d549ae6fd949b2a2638043ec8de710a653241da8c931baa13f426f95151bfe4c8c6dc8433114a4a945118a21143e118c4c689a327464dec935878f1bda2bb434983ed0cf149ae2f0852b0b1618dc0f2926aaa2b22dca535513a992535aa4dd4c9076a37ec57b8af3192621745b094ad1c021f64a4d8db92a234c84a86950f8b921c125b0c85d16c205b40a49489004a13e2a86c2532641542e15a876ca9e70b0c1fb54cf88220fdaa64c6b7076a37ec64994c91bce214ca798db92a0a38043ec88b7086637fc4528a1f27464dec3d387cb0f9a371ca8486cf1bda17849358529299e198aa84cd231c021adc6f388530fb236e46498433114a288c43e870b1baa1bcc293869313ea226ca83c2b92999541635b86d10db637b46ea95038fb61c2c42984df29fa2f84a80c747173153fe3a3886ea9fb14ac2f089d713ba4e8ca0b89a70cd6162c0f28636a9f7018449a827ca9f320cca7bc6a70c3153d6194832b058e0a2aa70ca1f274652946e387070d4653846ee538d8fb2214c57b8af3114a109c21c8da50fe2531c064938ca9e70f241da54f192920182a64c6b70daa1b5c6ea94c91c0152d635294b4a9db0b241f854c99bf61f6c42e949b294f0f246dc549b9bf6213445b84331bfe229450f886f27460ad4a53876c92bf0fec2c494c892ab539433345898872257ca4243b58b12255464983b5170a379c35e86c91bda380429b93e11066526aa17c7b3285d523e340948f13a952ee2df86a90e050ed664983b512aa16245c28de700f637ec9fd88771c021db4a5d8dff116e36e412887050e0216fc6e394ed143e4e8ca5294eaa9df09d41bd54ed84a2379ca738c92a9d71a546f654dd943e48f69d189d48b130ed464989551bf637543ed807b0e162e146f384fd10ee214c26f86c70e8e1db45f089d713ba4e2443993a3282e288442c94a71c0237fc45288b71b720944382923d0b5a077c2c454d387f61034a6949558d6e0ed403d8dfb19262e146f388770eda21cc42c8e0129ba1b3c6f694bb1bfe22dc4aa8db91bba0944a738a1f274652946e385bf29d31a8c38354e78fb2214c45284270872532424d54e5a6e62252a5dc7d910a6529c4688a25297622924aac7d910a622dc34188471b720944a7088d1142e2894452842712aa126c19e83fb1a46538e3dc8894a9c327546e385bf29bf1aac38354dd9bf621dc43988591c021f6441a8747170a379c42986b70e16324c6ea8be1271228844528427087210cc6d28db929b70b2420583f08d2f179c34b84c90c2d534ea428da4a98b1a8c26494c18bca185a9e6c5bf0a5a1f1c35193cca94f1f149bd5455a4d605e46d292fd882e49ee356889aa4d7178433589e50a5219fc6e387cb112d44c629585df13aa19ac6e38179299a4bf286cc09501a1254e37e870101f217621dad4c11926535c70083b50d922e146f343b59bf65304a6b8e01109a1f6464994c51bda0ed46ff94bb0d26229444b8a23143e1e3c4e793a30d3251521dad4c1298a37b45c28de7029e37eca6b8e01109a1f6457b8af3116e36e4a6383b50fe214dc9898ddd0bba211c4a988a51442530c4ce84d50b56168407785bf0102371ca5386871bea134c25c91cd0c5618324a9caf315ee531c4aa43b59bce37ec6498dd509fa137c935927b23a20a7409883b512a6251c19b80d30176037c89890d9011a0342a62cdfb2982535c70087d919262e140a78de710a61784a6294db1bfe52eca6954db8fe2214ca6b8e010fb22bdc57988b71b72531c4aa88a5143e530c9d184d5294a371ca6cc5bf0a5a16824aac42712a953166f385e11bf6214c3ec8dd509fa137c29591d1298a530c33581e71149535e3f794cb90b222aaa60c6b71bf6324c5c28de710a6532c6ff94c10db61b3c7008ded0fb252eca6ac5e129a7229450f93a326f61f2c6e385290cc619aca67c67f02f2226ca66c4171b4953066f388530d6e324c6ea94c10fb6137c3688e012976530c45254bb886652ec6dc54cb9bf62e146f388530d6e1c2c64994cb0fe21b6c3678e011bda1f6445b8db9299a22945108a1f2746233ca6794a51bba371c35185bf29a3093c38354cf8bc221ec341884728ae0d5c97189e50ee605d40bc88951b4a0feca1383f6a99b2bcc57b94c7084e10e424f8da504a60b2443b808105520c92a65cdfb170a379c57b8af3192637543ed84df29821b4470088b71b72531c42986b72986532c45254c390a6530c51154cb884e10e424c94c988163692a63c3470686)))) (q (q (ReplayFast.packedGroup 6 0x9d44f7551386ba0df2a79c41529e554468eb81d9226554260b58148a9d709d43e48732a9a71f34212889ca93f0ff415c83e4a8831fc43d2513185860fc2839c5310d3e19ea6f3c35d1085375616483f69b8f1f3c05a85768b7341cc2dc4c9385864d8a579c2cd12a70b3c9de469982e202021dac531293d028605083b52992380464986990d861b2c3648ded1baa534c6f34699a9d637fca548dc701420ed4a648e011926216c1f589531bda1a4c44d88970f1e1f1434c8df509a6377425c9323082e36e423184332541254e42d83eb15ee2bcc4a991311bba1a9437e870110de21cc2e481710eba0202898c85b2952371ca2089d492a7216c1f594a91baa44c46ee86a512a544c642d94a91b8e44c4a20c9b9139e510443754eb81420ed4a648e01116e53aaa83c5bf0d221c0aa75cdb929d637b4050885b07d60ed457b8af310e65434a82c6950e0152ee42d94baa9d7028442d83eb076a2bdc57994eb1baa544443954eb90b60fac57b8af329d63774439950d2a071a9c38054eb8d06524c4dc89cf10b60fac57b8af310de21cca20950d2642371c2e88704a9cf13d42d054d390ce534aa70c40726c551063ab94410f6637d2a6ac7572965534e2f684f50c8d533625584caa99321843f388aaa98710fca7654558f9e02d42b9542192d626523e5c40b274d0ed605083b50d6e324ca108dff0db61b3c36a8e011bda379ca2a89bd282a1f2c6ee86a511360feca4294cc8f97216c35b945511a228944dc89cf109e52a46e387cb1b7210cc452876f10de51063a38757288237d23e5c6b728aa26f4a0a89b9139e534c9c688991bea53fc3e554bb8eae526aa10caf715e61b6c70088b71b72216c1f5942110e6543499085c9294f1a9c383542190b61b546f386cf1bda1adc6ee8847271a37d43d894211b8e529425c89b9139e51fea3f886ea84316fc42d83eb15ee2bcc35588732a1a1c1a9a0c5e70c2d1a760ca93a0876b37549a08e010fba21f41da86b7192650846ff869d1b8e149c36686931bce226c44b884f0f4e1f143e68df51a461c2420f8db908662294511950713e9526e3f5873ea91f065420593a0a84f268450b5421a682380445b8db901424fee42d93f9879221ca9cdc85b0eae0f24438538d90b64dee3ab886ea6831b441da526b894e13da6fdc12b06be4fe430e4da59302267a58bc86107d5220e4d3882c89e720a450e43b581420ed437988611bda324c1f584f28c73093438344f3a83a109c4308de70bc2375429586b709e637d431c8dff110637749be86a510de21cc3d3889b0e8e2c5c335817929992c5e1fd89b9137a273ca0a8b17103e104c6d2817907c52c5e38e84b506ea187a441c6b7109244c44dc89cf10de1d1c3e588970d5250bc6e3463989e637d4a0e842710c2379c2f08dd50a561ec4422886f0e8e4ca48658db91b4a05e41ff866b268a4cbc4dc82b705721a144e78d231b8e1c7c3e780b504ca108418444f38fce21843ab873f09ee12bc58b9340876b028443383b507d71d6c43743b59baa1b5c70087dd0142219c6f6852b0d6e324c43788730e8e1d5c6fa87eb07d649ac6ff83b509aa13cc31c873d1bf6377489889b9137a273c4c694150f96162c44c80b907f60cb4a4282c91b490ed644180a10fd6219c3898af715e6324c3a283b5050e21042f293091bba0b2c89889b9137a273ca0a87cb11321e941fd939b290a0fe46d2526b8142219ca8a887287d70284433886f0eae37d43a388730dae380435b8713192654546ff888324d613cc31c863f1bf6377489889b9137a273ca0a87cb1132534c1f58462a4d7220c0508df510ce1adc3898c93076a17949358ddca5d7133430b526ba26226e44e787cb292937eea5584cd0d66185a3e5c8490f950ed6421864d021e0952050cdfb076a49ac70080a11bfe1a4c44d8701112e1e3c0cf8678814302841da88b71b724ae429092bf879221da95cc24f0e0949ae1da94d69bf702846f68dfb0b860ed437e86ad0b864fec70087051bfe22dc1278db89bf737542958c930d8237ec3ed926b1bce214c26f85e12a06380495c8dff28aa26e44db88d1131a268c512858b0c6e07c445252b98fb61c2c360885309be53f45f0874710ee540ca8a8e00a4d702841da807d10ba2bd4a44523d89d2522286ac7c5112d2bd628d886e8f971e9c3e5871d0972371a206c76510dd0ed66fd8af51c0221343ec86b70142324c1da86cf0daa37b46f3840d1bfe51544688a25114a10cc9918db8881b22dc6dc83c90819257e3e384c52605103636a8de70d9e37b435b88770eca147c6fa840d1bba21cc41986170dee1a8ca738dc7143e4e8ca52440d909a1f644af8683108a1ec443b874710e620d4206871f04ca0dea206c8450f6227244e193c71426279444a817502f2509c1fb8da4876b37ec57a83b50de610346ff86930d3a225c44d8dc70f4e1f3420f9508881b0ed457a86f30142380445b8db9081a1a3c2f3861716c31474a68440d95ea380445b8db91bf637541da8de701421adc6498ddd0792211c2ee84df109a1f6443e870b10ee530c3a38765114a2f849698df5084e10e44eb87b11b4a0b244e388cf13fa1c741ab85ff07e20fec44a43b581422bd46fd8e010fb221346ea887d0d6e1c2c5798c930d9a21746f683b51bba177c5b08dff226221bc4db88d10eca28946fa88a51092) (q (ReplayFast.packedGroup 6 0x211ca71551d8f6655ca203c6ad080d42362288f0785920fe2516c5290aad1966846865888e7115c516445386ae0fda203c4070cfe073ca8f84531e0e399c4db89bd2862505423995591ef111ce0e786d70db63d54791852b2af610ac0bc8359026e215c1f1951d08e60e32229c1cf2a3e114c7bc952b014255f61b184512ac555d614483b0aa57547c203867f2a56214421989b711a250c44d18a25114a551c3e887d91e463dcc36a885b1eaa178409b863709aa55f2229d51f0cfe073c36b86db1eaa3c8c2f0852b0cc626dc4d18453026e215c31b84df1ee621849d9551f880e19fcaba8f07137a2344a0a8a172b1222dc734958b103e05e4a8f558b87fe561ca035589aaea3c1c4db89a32862101c33f81cf0dae1b6cabd842f2686393471a85e1026e215c31b84d509be398443087e72afb1d1413c954f071d55d6a3a84070cbe073c45b9574aac70b24ab15343885e05e49a15569877a4ff2aaec1370719547e1ff842b2a3d4d0e1ff9568880f1ab420349bb86c6210a203c40713763b0c0e793431c263c1caacd53d2a6f51d405053438d4e1bd44dd8ec1080e19fc74b86ab1cf21edc4ea8e97108e234450b889507f628944dc89cf1d86177c43f865f039e5564379947501424d0ca9b817506ae3752a3ac85f2b114d0e75188d1144a26f448b89b713463a5c2ef887f0cbe073c050931d2a6e51d43ec83570f4614d475d936307ee216c9a1818d0bed55664448b6b16d2073c36a885d1d1221bc43995470fba1d1c050836326ea0fdc1f88191031a109c1cb9395114a210c42693091d76098c3ab82650e3e3ad2a3ac84f263a10ec09b87d103fa18dc05c947493771ab44dd55558fd2219c27a873eaa5b1e141f44f078cfe3c1c36a95550bc2549472686a302f254b2aaac67f0cca198c0bc85292ab93c1e33f86a71e0d54aeaac8f550daa555479149bb839e197c4dd94db90be4fe2412c82511494ff61ad837ca63f52141fd931ea2630d8c21e94da8d5f102489846a9877e126a203c67f2afa101cac68e1302f24ff4354958b2a56199437586ae8d534ff4abe84072b1a384c0bc8359086a26e44de89cf1302505450e83e3056e1e1415c83fb1a8e1f3433f86a50d524c9474b8e79290e3ad29fed57d080e3b04abe84070cfe5634709887f0dae1a9c7518e972a4a215c42393fcab1b1ab4abe8407070a227c32f81cf2aea3b02357c6af2a49562e33f86b31e0d101e1c281cf0cbe1ab420343b7876e0d6c20d92daab130ef443955878eea2252ac2c35b077a0deaac1c2bf060d560615f8328aaff0afc3d2557d839e55ee050957990ca11743f788acaacb03740534f079e0e05e472094931c69114e050845306c62194ab288acaaef177c33253bb8fde4eeaa8ed51d0ccd55d64dd867f21963b0c35386ab1e863bf442387b713aa26e446889cf142e22541fd84031b260d74a7981a70702099413a8f6f2ae712e4392556b84ea0e02ab0c41106ba3752aabc41126c554aea9686670dd654aaa99c4112a65554e16493b3145a20d40d683f8aa9f0ecc4394f078cca199c2ef852b1e0d26ee33f80a11376342c7b294e11cce10d41ac81792ac23de4a9e86670f0a1dec50e92ef263954f61ac84352a795476a8e81f8937726ecab080a11ece33dc43d95492aad26ee33f954f137655acaa98ca701420d6421b8851108e177c97d83fb0802320c1279571879255be19e84a0aad726ec050954f0d4e214443d8ce5108e177c20586ab049e332c4ea89b711a22894ab588a5084e55b61e4849aaad71ddca2b8357298526ee35389baaad30d64a8f49bba9c2553c33f86ab01425524a9289baa5bb102c1ae92dcaa9f101caa794b91a19553e33f80a12ac25384734954f0d4e3d0aaa7c87b2a9d539e2df852d0fd2539aab3c77f0cc555963cc956387f206b41f85561880e52e2aafc08d005155763558e24880f19fc05093292a92101c6858f651ef23d542f0955911a2289498e877d23ce5384733555b90b61d12aacc5e10cfe198c29486ab1df5101eaa49329220e02842038cf71ece555e7a386a71e6a211c2ee841b27f64fe41e48f61106a55441be8359034e4e9c72955518fb254d4510931c880f4ca4aa491070dee0284aa888510d4e1aaca92955719ca332c42389d5136e55641ac8407194d5566050953528ae3414384938d19fd555e33f952529c226ee9fd955702f239047128e6113aa1f644dd55578cca2344512931d0efa1f648f38e60aaa319fc68686a72aa2101e20383c9087e126aaaad4930d4e3d02aa9c6a719c955467348f432a9f211c2ef93fd2a9b212c9fc554b867a10fc24e54e1887e5382aa4c85d27f1551e3ee931caa8b1edc44a55438f6e5392aa0c13709be18daa9fc169029154f64de88d1282a289450e877d263954ee0bc91e70cca1df44dd553984ea1cb2a9bc851136e2344a2b8a250eee4c72a9ac70b10aa515aa99c35d07e554c621a8e68aa5f04ac30d552d8cce199429485e11dc554ae29585291d95538616494e0aa4f0ae42009410a7fb05e41ac9526a7d702d43e782bf067a0c1a117d3eb045d220e1ac93fc8c6b220c31a552984f21d12a93d1e70cca1e0446655258bc2177c7955523826e215c9f3552186b20f8aa8fd32b07c5547648b89bc945b1fbc1648a2caa3701e4266551982561862a8bc5e50c3112f625e8616aa2b) (ReplayFast.packedGroup 6 0x3c00b8080ab8340dcae056db86de210ab6cc15d2b7d5b5e04880930f495b5639484cc8d1b224c34656d383ca565aadbc02f2b6d5b4601781610a2256dab67c4a50e6a138ab3cc7c32cf15b3601a80f1010116462c8859b8b361e92a56c7f10b411bae37594acad9712ac268543da87a3da2b64c7bd171d5b1e3748674ad8b0c3c18c87a4ad8718ac09d455d81ea157404980b685d3040c08d42df85be1dd4174546982ae04140e8944f027118ee08e94690cad044631d811102955b062cf84f684d30a3c12b8268ad7f0ad4156872cab77167c86c48cd82aa04040f495ba800325d49f4800109c1041e0828107119a19a29b5c23126d6047298dc0fb26355af64e389d688db11b42339040ad7702549ca56b9809204349ca818702915ade06b8fb4ad6b3efc0b0901ead670554b58c10102715abe08b9394ad5b05940ae8fd0ad5700e401a8308ad530374b53c08701455a9607380d91f695a8e01980312059512612b9448ad4303740728f98ad3f236c46b88e52b8323dcae0569d805e00cc7e5569b9016542ab45c0dd010e5a2ab4cc10324b95a5e4fa895b07cd237646e9462ad2b18147ea56939f92181483646598cb204ea2bdc6270af55a464d8865cad1f514405f568d81ba021c0e8968b8146238e4718230ad13141446b56878e364062b42c15702755a0e02280411fcd5a06418883d0e261c54326864b0b2613e2b3fc7850cd159f680c8605203d59ee2cc95acacf30d3c40953598e221c5426794ab26b127164e280608ac31584b3bc51d099959a601b9668aceb1c44389806b00d21db2a78d4f1066559ce19f8304ace31da4406566f9062575a57ac83115e93fbe84a90a30c563fbab36c341101d59ae26f907eacd3042c0479394accf1c44389807d00f61db2b32c9bd282a0f8a0c7c193031e00a22bdc5110af61384a1085b6acc71e243c88328acc31f24981496d894e133a322c96d135d18f631e86451085597e48d965d91ee046ab2dc2a70515596639982af2605595e3e384bf0e6559563e78308a743065434f93a09007202440187a4845301240238228aca3065c9cf9650aca714c43488678aca3065c7e383f8a73f21049cf4fc78f460b341678fc6ac9f17843355639ac722252b26c70504a2094cb2487692c97205424b8876ac934c84040876b10ed550e25c9618a88f2174aa185d70baa511aaa1c7970f1e1c14409880d04a2550ab23c7df0eb22032b22c61b0ad21862b21c7bf27ed59062f28842aa871da41a84817a94a1a14aa14815902e1e2440a50458f8241125f0c70b17c158fe0b5814aac7b1fdc2c2563b82da053ab1cc99714194e7e33e853d273d58de2f68646ac6b13d44338646a8bf236ca2f49bb90be26eab19c5270b0926ee44489baab670b0416295b2ac631b340c1562f826e46dab16c6cd076958ae37681470c9158a606f8333014640dc4a1562786620b821f8c36307e158963c083df13f9588e3f093b4ac4327d44f4561f8486543ab0ed4cd0996129c323561b939e26e2b0cc71d0a9e585e4c189d0ac2b1b4445556138a3e134ab08c8330bd221bc28f84ccac1f185c30f883306ea21cab06c98d0b09582e3de875f0e5a0ddc43b481f903e2064a18954eac130d6c421560789921caa4a9c8412bd2254c1fb53ef8b7e4fbab02c5310a761332b01c43b25f158061bc861eabff09d43e48302abfb0d84090837cabf71f1c2b68575260603d43b38765010157e6185830704d60b1401455f78bce1a6ca8c55f58e921c72a8ac2c32a294d8642f83bd26c154e63e49538abe71dac0098080ab5f0794ad755f18222043c42155ef8a5a1fc4abf55ed8fd60c92af5c6052b8515deaad876c8adf15dc3c7856eabd30da416683f6abcf1cd413f55e58f921cb29aac4cf09961f1c9aa55e3925a09f2af0c7270ac61332adbd5b711ad577e3c887a30ae557760b880eb27d91ffe40287ff0f49576e23d8236abb325e448445a98c0a129425d45a38b4616a24b7c4bb12de23aaaebc52110dd001e09c800704f9575628d84fcaba720cc30c55d18fde118445855cf8f121e5c2b955cd8d621862abfc7cf2afd572e4b788fe91db022447655a586b65692ae4c865115d4e2e43581472716193aae3c8690fd60a243a045678f1e1e8c18143af8aba159c3d243a7875e20d41d3413d82c20404315813cab8b007404055a1a82627a2074c0e92b41044e0898842ab87040408e55c18236000c0514395873e0e5442155bf82060472adec5930c8213daaddca052b73240cadbc8f702392436330890c91fb24ac47e55af810a56baadad03711dd56ce1b08028ab63021406155af818256bc477490d820a05fc09d8905121956be81b80a4ab5b023407480d0ab5704acad4c37d0702569e1568276ab4b217c1d455a391e2241409d53ed80764fb2ad0c08d016d567e3559454ab3b033c231559b8bda192a7a9cea11c960ffc7a955998bc2177479b558d87fe5632697ce0b080634baacbc08901814296847903f0e6a4292acac399029d564e984864aa71f145c9c7559184ae099aac7c2f504ed56361fe8d78880f1a54203558b916e39e20fdc857085e04dc0fd95898afa18da846c3632119553eaa7838caae705ac0a74407880e55cc3568f64aae7101c8658f6729c2556645b8eacaaa70794885554588ae554aa95c2c92aad547e4239544a9c7))) (q (ReplayFast.packedGroup 6 0x32a41fe8c84a6971f049a5447788ee488abd8c6812f61446688c81d9235d5f062938556af7f03cc05b57bda7065eca913c7bb13e9464e1358308a223466c0f99110a21344248c981f3244d49de0868398895312a429f5155a2ae180c3049276a247444c8ce81f32485439e89191bf03c2439a891c1dd03b2448a8a9d1530bfe45528a7c6ab016a073286dd13b229e07cc86d4c93881e324abddc5df0d8214ac33557b983c24392bdbc6770cf221043d183f6a2d718248b557b5906619f22b5c55f0ad61e92bd8c84909725ec4bd9c5df2f65521e4e78981290d5ece2948668af63586c39257af8a5a4f3abd6c4a90f495eae25484d0af5326042ab57a78eae489642d8740a42307340799210a243448491281d923795e961368028a9db1144a7657a38952132abd0c45526c5486e0e8921a8e631d5ca5d872d0e62145c25387c709955e7e3a48f76aecf0a24af6557585660d5293ec8692ae949e6bb38674a2af49f48ab860524f15e762ef8668af3701240238226af3303ec1aa5797896217dabcac6b91ead5006192940106595e4e01180d0a6ab14d49aa57918ade15cc01d939c8e771f6c26f94fd0e755e3e01185f6af1b21fc2ef89fca73f065c3698fc7273e0fe2bc5c6dd019e0892bc4d4130e754f3e3f893ceaf0f0b2422a83f8af0b0d34bc1c7c310255e066f0843519d1366e6cd842d085237826cdce450862366a9b1c2c926c55dfe084814aaefb551c0a7816906f95dee1ac81790bc24c5ca9054bd8dae52f2bbcc0b5047e0722bbbc7e506821f0c40783030e8e0994bbac7b1108a1c7abb9c6d32ee31a54bb6576f825a0882bb6d76b031e19dc33c85f50a7a00a2bb5c5f30a7619d2bb4c531016a1f3c2ba5767907a1e92bb2c1892ec70d74a7953338ba24ccabb0c7c32ebf0b0c181569791025a5abaec85911590fc616183f0aeb70afc3e187a4aeb34b44ae397578a3613dabaac5bf0a5a567ab98c6950d394f063e18537278158b62f6962c92ab14a43428954a88b1754a2245e3848a112c24e41fb8d8e07ea083c5e3020d57ce3b495f2a02f1c2c80b55c58076571225dc50d097500060228000a6d705749b554fd8d8253f2aa8c87d2aa14dd64449374a75301349d449e78f5a279a99ac52926690b1621082c4ae1f141cb98544f820a513ab12c6c92e1d56be06a95aeac071b24b0147838f065892a9dc6c32a751626361858891872124461536d805e4db2b93c3592e4d50fe024943eadab057c17456cf8a1e5b3ab61c15b2d8556461479590ad1b055cb4655dd856a57722d4c5070b5157ae0ad95eaabcf0a54af3561f8532099aaa5c6dd2c3d54562089514880f1adc20343eb90b60faaa9ec6c32a79541e367950688131024aa542f581e60bd2af0c5212bc15b1e28f96d4ab7b14dcb6355bb842656eaad2c3bd2b492f863ed8be0ab631464ade559581aa56c2ac7c2ab2b1d551e0b69594a7d710749f5526b8d96551a508c84d142128160aa8a049407213450149cb8562272a4b6c51712d921e628b926a8b1b14642c6478d8f1a21e29b7c51726dd4d6e01c935aaea71fc4067832cae4f0ae421b83e086c30d84b935423a73a508c0c683f6aea3257446886688c77058431d55838682560aba7c85927b508e611d82390101595e3b0895e858b09d44f79657058a0b04014836102420e02ba6c6bf0ccd5d2ea0f83e6ae934c3445257478ebe2762ba2c8690e895d0e2668023016d0bd615582f506a95d064fe894d07155cfe3f895acae7b083486c573b8082056c46d573980fe01e43f28354ae6f03bc2cc821321b15cd63c785a6ae671fc42d255c58b9e175cae284ca82cf059c46d57318c4e196ab97c7990f4616aab96c01d099d5cae4958920928f251c48f56ff81ea5bfa98dc2b32635026e04d80990f495ca61638028ae4f0d7c0145725a8a2030ab91c02704ed2a365468230ae431f8c29687c10f4951363db85290d0a153aa1fc16b28990e461ac8391287e0f82322c50b0bfe151425dc6450975379e4448de6ae3f1e143be898d282616143fb8736ae3b1fbc23088aca6af53cc9ab971b832206349ca4b0d8f8214b4b628b0cae33149c2a7571790ba28243234f1d8e2a1c4c41e88310c8e3c5e28c84f899e73c5c6798cdd0d7233ea78bcf1d1e2e1b047a54f1d8d8e1af478e5715910a1fbc45588310f490cae3df937c86470cac3cc8322ae271c2c3e993aeae231d5cae3570fac06245c513931cae0b0d8c21e9704a9db0d8ca76570d8e2a1c4426755f58f5257d2b85c0eb21b15c261a4942aae0f20d41be5705877e0eaab81c83310dd56e608095b8ab870554ae1439982da0e640a4570189965ba425485a0adff159405b4113822a044ab7ec0852df9242609d89091362196a978c7c725e15bf606a80a491c7238c052567b843259eab7dd3e9135e196ab7cd3e9123e08c22cdd5ad23c2166ab7bc59901de0342185c0872dcd0c06180879106155bd61248172ade721b442156f1abb21392322c6450cad5a46b4888feacbf597c11856ef8a32164c27b56ed8a3e133ab75c51b09f55ba6253851709955b9e070854701495b9604380a4a89f055c0e8944f02755ac615a80808d371a6c2f3867aab730554adc96b0adc71d7c3de880eadc357c40a5568f855e4d1a546d68f12312a2e5468a8b010122c63f688b0adbf004400c8080adbb) (q (ReplayFast.packedGroup 6 0x634635d88a4b19f1b1474e58b18fc662c2c66c7dd0d7e2292c65c7dd0d8a2292c64c0e711ad631e3678702b1771a44c5d58c5857e0c9ac61c24f09410bde3e098a085d70bac17b87a48bc70cf42f158c1855e5112c5fc5cf102962f635598bb8b9e1c0ac5cc3490bc562de1a484a083071a540c154e78daa539a0c3c18701960892c53c0ad0a6615ca25fc7c7273a12fc014586988965e2a0a6c169029912fe25f856cafd71f9440657b586b221fc0bc98a52fd659fa123c34d27921e6412346e78dce14dcbda9868af0b1f0c407466d8cda0f82a06c4012a4e19b6a0688948ba71af4c5342478f860d3440797850a42107405a85d3260619b412384a0b0a305449df9850a9370ac49ae5303878e0f141a880810ba6204a20fc049008e087a11ac41f113105f698196e9293505ee0bd817d046962d616e8a2cb0f750c41c55567883e61ea11ac8c90469247e5098a0d28ae4f1cab34235923e08ce1198059046962ce3de8aa0b16317049f158afabe20542bc4d7891349233e4ab88cf2b0e0f82c56d339060553d619182a929e957fe15f95feacff59fc1f4574184f25d02c55c8810572489e2939226b1531a8497b58a7886a0d6444085df02f26294335877f8f0a1dfc98b8a1cb14b10d41ac81792fc1628e9ad83acb1430d249ef589fa8ae26dc331589d8f460ca2c4dc87d0e161f64b10587b8f7e2272970c40130f6538a50cc1790d064b844ae941511a22864c4b5899883a0d3424e5897912a1dccbce589586920c8ac49c0cf044d624614283a8a75f1c2c9d758578816615ac47c41b0d515da634f9768b11b4dccc1b588b8f5227d2c44c1c7039a023c0cc588781d60342c42c19529e50d9e1b28366b1070654bb141838316060ac40c0d704615dde15f9776b0cf1774c33587f832e060a372c5370dc961f63df88968dcb1ba433c41838dca060ac3dd40d13ed5e9639997a4b0f31e8c33d577f82d25dfabfac7c92fe94c2e22d930aaf0f065cbc358778d7e524a3c0c88112ae1e02b94d3ff2e5219eac3ac8870fca4d32c39d30d292161c6a0f866aa7a71f949e9586f830a045abadc7e52eb5146e28d86488bdf192c32485ef09f12c365868a76b0db22143f793d2b0d7218c37188aeb0d31b9c9f058678e12604a9d0c4112741619615c9422a5ab065496a58638dc64ed23c0c78113f9618621583e0ae5317cc2fa97290f49617e3e085c12f91617689491c703b248bac2dc34130b30afc9e454238a5605e421586c1268927be210835d05864d5c4f7826b2845614e28e84d2afd305e4bd943bb86b604941dd837c8ddf218c3f786eeaea30ae41fe842b2ea11bbe3779852af97177cbf44733807600e439957a5af4a5f2ac2bc18907e5615615f97acb0a7118445948c38bbe230ac28c5f520e5096e12d8304b09f14c42b9584d832a5582acfc5312b3d0fc620a83f0b0971c2c3ed852b13e95fd613a87332fea55aaa99c1892a65612634386831dd95f3ebe78574b08f1e6c421582d86b2211cc16537590ba0d749ba94ceaef31aac2109778af5f1b74bd754ef884253bac22c7572aa9610e1b08842b083211c43d85dd2fcd1e063c0882907c160b62ee982cab372174acd583f844a088c063814d0dfe01f42ec583d825a09e41d8583b8d72300ac1cc85f077a21d2c1bc6832aed5e76341979cab1304dc42b958903f9533e1ae94ceb06b12e4b8c555d90ae5572b49d69320e960ce28696faaf5f16fcbd7473f90b61cfac18c4552f15605625c9814b05f079489a582d90ae4bea993d30f278e0ffc3419326b057012c0268744926709f44998906b0531a0cc13c6c129255f7e2ef97de8aab14a42aa506ba0d616dac12c4112e61608e34a81952c616086019802d0ab1514ea29823091c7021c06e88e2acbf040c0ae965eb03f00bc0198610b03b05e4bdd57e78e165f9a465c9351195606e29b86cf0cf15ca61659728b03316c4b8c58178a6e4f3ac0ac611145a046404f81c2b02722041ac911f10ae4c5a3fac4b910921c2429486810f5a273c4c089f5285e1fd42a74da59b4a184293ec45b24f95fc629897f0b023181491f580f818e03f2c06c7b50e39602e2149520b013585c5165807934220b2c02c6d30441600e0c586d30ced600638587db13e95ffe2f68842affb1b34b1b53af8fb64eba516c68114595db636c814704450d9e1b3802887cf05d41f352798fe214dc367976d058e49e2b95d72b04615fee3c283e4aff31fc429b87a4899f133c2b757f790d20a241d657f5896a5fce08c8610afe316fc36794acafdf1b4cbf6c18b2ca55fae4ac86690efe515abf4d7e12f655f9e4299456a817062ca0551a18d5602d48a791a0afcb1aacbbc57e38fce21843a057e1910226dc4de9457282a1e041f457b38d025eca8abc4df29fa2f828aac2c52f59453e2108249024a453a8a9d15522a6455abefc52b0cd15ef64408179248b1a0429497bca3431f3c3cc95cf2caa5aac1379332a22f491488b81f323415f763c787a30611502e368869528155f6e25a856eaf5b1c443e494eb2f5a5f32becd5ad03915f5e163828704c55f56bc78198afa7066408581cca59f1fbc22e92ceaea3177c0bc86810a525d4497057d18da2594abe5c7332f961cb2be7c5cd099d5f36a7595392f97147c2654ef38f5a1ea477957c98a5a15cabe3c02503315f160898198af87) (ReplayFast.packedGroup 6 0x585c72c464f8da61c022c8c5911c461a9c45b88b51c22398412285cf0e0d16462c88e510b37179cc0145918b22396442283c71c961aec40b83fb116e22d470898b91cc116463538b25164e22dc45a8e111cc20914395875f0e0e131c43b85d726410f1e2cd885d0b22398c3778e650db22c9459388b71c22091443788730e0a1dac1e3459b8b3613be3df9494875721748b34099828e21ac37687f1019e116c985822709de0a14ac9962b0c9602642748841065228041d544ef88b61bb49c5864f2ea613bc16583668b8b1d1ca17459b8dde399473088b9264638422c8c6ef1cca398445a8e628633218c9f0990c861f3664aaa8d9c841b0a3ca244007920a24c4003414b810a02fa015c48308e211ec240822b08ca499493a92850296073c01580d301e603b4867912b044a02140d2916f02ba2a32015c02b255e059495581cf01ca08c41ba916f123623dc08f965f0c0648040d692b080570ac401589cb06aa433c15f82d105f64abc06e81cf20fa41ec0b2968b0462480448d81a5206e45bc0518085225608342c89955239100ae158880910164abc015816f02da0c648b7402b84565e6c0e7802b0b8a1474950830f06ea45ba187c16524ba1814b4c810128c648048e489ad2e7a2474c40912a80574acc28a816501024d7401d8039005600d48b792a10e5e493486786050e36290414d80dd11b9052e23284710906499423d9285090249d4158859b20fa41ec1ba916f02ba052c03e807502da4724957804102024974950874b259a24b458685f92b864dac47f81d903a226c489592010cba436418785910a224aaa586c7e50202057483e907b24aa08c4caa8919161a2404b7496c32549495683e907b03b20744895920121b20c3c9aa96c4925b1f043de88071012134c26692b3255617e401396d104ee0a6c926474b88e2120c932847b250a120493a814b02da4724115968c8b3703742cd82f9219d052e2388465090249d423d928509064994158837522de0574017907d20f610841b98423249a052c31e91c90082040408d88f511f623dc49689291236166c11881d92256011c07683550626495412b828f04d209fc9f485010e96020495988070025166e83e907b01a6039406e80d706aa4aac867912b061e20242cd463d829e052442e95f0829711c423d9285090249d4241926506e649341b6842106ea45bc1159953219e0374ca8838502ba00bc83e907b020651a408d91c911f60e7c1ce95f10296495431e8043051e4a94957850727d1654e1588035139603cc0e098bd0e0602dc00b9444863347240a9822b039e089c067831906260c3c92a995332aa41f483d80e501ba4aac86783af01d16556080823126d624643028901254204ecb61862110f24a92ca9c101008200bc17c82f3219e493406e828f04624dac48c891d1202236c329813aad1b0b4417c90cf2d1a654690081ad0e01653e19782deb29b50bc25c9808a5ab09341248080945728ac35092d4b29704ac1c058d98f866362ca4c70503661bf2ca3c4110256544aa20c2c9288165162f086b92921580697884c92c014eae9d596a8b2831ae440b59278f82649aad9c42327851306210812b29d66504ab584c12b65644e08095b6b1ab14a44fa53d391124f4a9a6c88726995fe644397f8a697221c9a558cb8daa6352c01c6953005615e42798caaa3b2124a8e58178882615aacdc6cd2b3550be424942e9de71eac77946e98dd2605aaeec0472bb928ae3508417032a644c515556f883a55baca1c23f0db2540aca0c7c9084204aca758275061255ac26080ab06c11ace35994d2ac2f12e4c508aa10b5a1d1cb8c9617285d64fe3498897327b1b443c4878f327758544198674a76b1b5c9da59398dbe4f6a4f0c9e1129564dea068d72b26b1a1cc1643c58942204c1e283c6b2671fbc97259318d061a1c77458638bda1b8cc3186950f2e19d2c97c6d12ba157fe21095fe8bc710742f1491f86ee070a3b8c5df0d06247c44a87710ee6515c4db92e2b25b177c34197b4a7ab02d49ea592b8b9e15cc2b795cf0a5e5bb482259298fca4112c93c5cf1025649636b88633239648e09b8fe3302550363dc940cb2431b441da591f8dbe5742a5cc6d1297164764559351115d644603e9910b237108c93d55678d5a559ac8cc43507d1645e2ef85dd1e951cce3e28732848f106c1235915819e4c42c89c78f1139644603a85d8af6b10d4bda590f83160882c60c7c32eb60afca41834128ba203c40998c10acd588e36b9622b21b1c1443186490a3217baaffc3412bfd642e25384ccaa5b255c9d1952cb21323e4ae1566d8f861f94b3659078fc61692c82c7dd244d640e44387130fd64d3297fc6a725fd19660ad8658b203637c60041298c2e18642618128aa5b54b433558ff8f621c92c7ec88105721ebc4fa58fb8b8e1b74381542da3c250b2a6ed4dd114961cec6686bf30e563e62e38704b1ef04dc6bc58f599f204dc7a458f381d25efc29c85a6b1e3171cc63412982520202c77c4b50c3963b636198ebaa7a199a1e3c3c7288963a628a88dab1cf1b247a458df8d4e637ac34c24530d163961a498e388962352c70c2bf0fca0d0419258df8bca5462c6ed415144e257446885e10d7622943bd866a85ef173c17b58db88423522c6cc3411529635e3f28326b18f1a54c6358d58bca58d2c69d8ab12b5))))) (q (q (q (ReplayFast.packedGroup 6 0x502c65388b130d63932458c6b70d8e22c471a454d9cd234346338c632ca1150e2a6854313e92d265a48b4b010154fe084953ea2c34a248b0860525295feebfd932eb2f31b54cbbc5bf0df94ba638492e8b2eb101c383595fb2be288acb9c43730595dc63f79614a8471784a1148af8dae22ba441c4351105574636897708b1714acca294af0b151bc637895d0b1bb1aec2f098dd2a5a0fa450f877d114965c6ba48a2289f7146427d596f909e1b24452584790a64e1ac21c8870f3614f4c21467d910e611c33e596d909a2292cb5c48107195e96419867111554bbe2f985f50bce1e3cbd24539a5de615a066c539019a16aac45c6c10ccd20a6384988a8ab3209c40d882110524bea2a8c5590ee615422aac7b70d0a1552cb4c4012e4d12b63a28741095a5d5acb3c2af04ed65961b482cd07f1658e9e392df0cce19943bd882311494e1e3ed9386b2c306243e5574d8a565d32cafc9cf2a3965760478028afff221cbff595b88721b2c452563d8fb6137c38588d925ce4e244c4963d17c165660c494ceaf4b14f429897a4a50f457c3049286b2af50747c98f72841b010c10653e38fc24f8acaac5e102f219aaca9c8bb1c81654633589bd122e07f2c86c4011a9562eebd997e9317605d40bc94cf1cd5560e3e19582b18715b40e08570b1770b2473554498a625122c47c7a30ad962063a39044b0f31a54a37570b84025c2ac1ec3fb07e56056219843b1b656026c048ce10d76337ac04c6c30d923ca2be2c7e30b415e2633f9944ae93273ca175747856e533ab9ed4e119395c6634a819530f2533ab68c5ad0e0d5b26213952aad6306ac2b6568d8d82564aa39c52d0fc6173c3e09472ad171f941a09926acbf1adc98e562b8cfa1bdc33d56178c0a4562ae4d83d0c6d472e09b84b923950f163e1834d08320f12ac9cc030d065392a5bc5cf29bd174e42b85d2a8e716844b686ab0ad951a642888a4a8931a7c2b6482590fa1f7429389f512b6288c41283e091871044bd047538a521a042ef87b3097221f4384924d13aa230c4dc89b7139e26044fa899d285e155c2a787d90c220a6c28980e102c21d4a9f0c4b9301254729c5c12d04f25e2431b531790fa0d6498b937ea6d716b434a9355849e1c0a985c85130e54ace3a48be08c6b22041ac813710ae18d28abc85322ad4aae0ba866aa19f1af4a524e659ca2398e0ba95609cc31a5497a4e5982f23946bd989b9139e26047194e4b8d0e50bca3988949c7f177cc0a4e33897250bc3fb944c9c230d2420d849c9b471f949a54d358a6e19f24f7c7cf13dd329640387a4964f106cc614447848a111cc4749efa34227ba309c02f0066184a592c41b049e126a520c6ab016a1f3cc9549b18fc25852404c7c127a5171621090ce88bf1aecba489e488b3116436f88ae878f1b7c22f42d385a6398c1e38e61117622d45208e10878f171472c83c7138a39921e3c9b11c7e2c9472585dd0b8a3964404867f05a6398c1e38ca5116e213c708875f2e8e5b246d18e33087661cc7284b258b8a0eac72c45c5878e329469a8e650b8a1b2c59285c71c6517161698e631a6a1ec42e2930a964b0b4c73188b71c222c9459386b72c99388e1e484a08e971bdc37d964c8b8b0b4c73187b11a6a39949558da3256622dc70888090cfe26c471f8a1513021d2c17b83491c46171440a530b85a6398c73288b71c22202433f89b11c7e211c44a83fb25ab093c966c3c9316d4ace1698e63101226c471f83c7194a27249e392df263a1dec9718e518d2a3942955c2d31cc6217c69a8e65116e4fe47084d35a65234d293ac7e124cb2164b0a4809901234d61698e631c2222ec73088b71cca1f8442c96151ca2588c72589b11c7e503c719983b11a2285c4dc89cf0d06211c8b38e590f6222541fd84032eee34d2404c24f10121c1a92ad2df30ad20261698e63136238fc5928b2724aa398440485cf0bae175471193210d0e21dc3a587470ebe25fc72c89c3285d49561698e63116a29023a5c9b11c7e16b42e385cf1c66388c3a5971890130b4c73187b70f721ec47118d351cb2173c1a6875f10290b4e99186ad1c220b4cc3e8e6085a71ab486a8e59101226c471f88b90f523994c9f94a91ca2388c44b887f13aa14a434084b9249a1f344dc8d3513021fd41698556938b21648b34753938a1d4a926c9d52c365472404c3c7194a202473286c90d961b0c7258e3331523942404c3c7194a64fc4048e50a403173cacf50cfa3424d3283ec6170366186a83dc09b2f89366607b8354961b02540cc4a8d824e187a4d8cb25164e56cc73186a7136239945468e11117639845cc88590ed61da44398b0d25aa1c1a586cb25164e0f34a224a8d936229069948e6493631a9cad98e63164a2c9c45b88b51c22398412787070baa175c9909649141224c60938618925b13242b79659266523fe2e7856e91bb1484b5848098d7a1b0472586eb1c651d2e25a84b90e5639621e3d91b078e398a227c44f12cd1cbe2f3868f0ce90f1e1e38e650dbe1cbc73088bb1c22113ca5b445f88be5722397c3c71cca164636f974e878f22dc45a8e111cc20f1c17b8e22878f0f1c725872f1ca21aec2c88e3f116e384445a8e61108e205c1fd98b88e5f164471f8847164a2c9c36988b7116a384473082453176388c3db86870e0a171c2ea85d71c664c8443b88050ebe) (q (ReplayFast.packedGroup 6 0x22643ce878b33860c241aa848705ae17fc8238c652101121e8268c6521310b5e38999930e2e0a2c3ce878b06120d542438c57205e412c23c82d71a95315eb518c6520a206cc62b4c658ff63bca62bd02b1f16403c07082dd02ca083244cc2b506a659d4cce966727da1c44389950b0a420f242bd82f506ee28a43c588990e8e1e74830906520b217fc83486ab037a3dec18487fb06aa4102514c78b113220f4a9786248b6b3bf445d8efe85eb1e2c2bd8899056a664c1a9966707921c44389950b0a4214040399675333a4fb438b828b0e8e20f441f83810c3609dc31282d10f261e6c41f87110f161c5c17a8c65145222f4ac785b511760ffc9ab8e688b6b1e6c3c585712d3a664c38887131b7a3ae475f8b791d8639f425c9081210640e47e58f950b6a09ec62b4a29865e28a4779c4791d85319683290590c0a3f1217ac2650f162264cc987110e263de47b88f771c061ea442488550e3e27244e1899713e64e6413d8c6505ea22f4514c7fb145131963898f770fa61c447b887a918da0b44b4e879b0f3a1e2c1838571065e3bfc3fe84b90b6a420c7e58f9518af0584b4f457b856a664c1a9966707921c44389950b0a421404b3a999d27da1c5c14587470f3620f43c583fb06ea0dcc30d857b06aa272c16893050ae218947bd8ef318ae3194ce48efe9ef73dbc7bc8efd1c972124cde4c578e223bcc6328f711dfe12e48418c572101319645d88471d72392c73e4c57ad3a1c447b88eff0b6a12e481c8fcb02c20832312d9871e8915ee1a99675333a0ad4b3393ed107a0f241ba861b06e61c44389950b0a421e2c312857b14521fec45e9987292a3d12514d09921023f3c8258605330e66649828f448af70d4cb3a999d056a599c9f6883d0c361c44389950b0a423d0c45e857b213242043028fce917b6694826457b86a659d4cce82b52cce4fb441e861b1e860f2476187111ede5a74389950b15ea1d1c14b80e709063fec45e8fd11f963f3425285ff09723f4c2bd86f71fa922f61a987111ede31943898f752a162bd42809675333a0ad4b3393ed117a420c25c86091dfa1aac85048bd82c21814a3b966b2df51896817902b206240b47e087fb0c0a3d0a2fdc79d107e5c6a243c78b0f3a0c0c819903d205240d43fd82d71b250d4e38999930e2e0ad414587470f161fcc243969b0c4a17ec1e88353338a673a312d99310621e4c3cd883d0e221c4c0248047009a29245818c4718b216943268bd1182e137c7bd908b20763ecc8478fe70a2209ec06d86252e764da45148845117917eecc98c5733aa17ec5bb4c578e261c5c15a828b33721e2c0b894952be517eece984872d361da43a399930e221e2c3898707331267545808c4518ae66ec0098bf710aa17ec9fb8b36b3ab1c5c3899993056a0a2ccdc83cd30fd674e2438769056a0d2c9ae5989907a1c4438a99b10c353feecc48fbe890f1e4c3c588130bae1c4ccc98717056a0a2c3ce945d064a3fec1e88487339d3fee38887150ed21e4cc9384cd107a0ad43c588130bae1e74a2e935d0c361d1ccc98713079a5114af98ffb1602315c5bb948315922fdcb2188550bf62cdacdcc7930f3a1e2c1a599b9064d5a6e38887130a425a6ace8c16d2dbe0e62ce7c8992be5673615a88310e221c4ca8590913369672e3888717332967268178f870a8e40b2ce3cf950a924202ce2c7930f16124440959c3907e06f499e8706b3833e3c82c854720c166fe1ff84031a7166f63d88e4ab377520c56459b981de204a7ebcf85201e0b648054fa79fae3e9c0ec8ff0b36f365473583fd1d895c6eb8d83f6b36b1e4c3c58812b11714acc4544198832128219cc29d01c60ce2cd9c565099966c635184ccad0f5a1c80559af835e066c90f579faf3e3dc2cd6c109011a4e52cd5c78b1131665e38b8715332d66a67c08fe90a8e3f92cd3c78b292966967e18605208d668e3c581b5036e2272cd0c1b70ad9667e77f88bb1cf966763888713333701e403b876cb3333a6c1988d70b32f063c9ff42f38e221c5c1799995855609dacc9c3bd331966463cd883d0e221e2c38a851d0ae6663e30c84d0a75740647ca8ffd01ba05749d556bb821a5aeacc6c83110e5662e4188870b3131c4438a90272dda59f2cc3ce9b11763d0acc2c7910f32203acc1c5290a5639b2b9ac7892e69660645d8c62b2ff22dc45a8b68b2fb22ec5f8597b8f921d5c39657018a3e5c02c3fc7690ed602025e2c8630bda2f129f8c7e3009a011c29693f0b0d7216c3ab8742b0c7137c16948618fce2184c1557b78fc61e3c2c7880cad1f4f3c27d9914a8171d6439f46e780725a3a0cbc6e728161534c1198632f6e3d5436486c51a163c8c0cb86e58d2a1b92bdbc417032a1adc34997b6b0c73de46338c6314552f16024804d0ca1283e5e38bc5005115362a69823281515362a686e72816065450798630d2a606ac31d8630d921b1466c586399de1b2c7894a0f832a283a7e3c62722e9283e35b8c6318ce3f1ca67454da8161b9c35b81cf141e11542a64a0fa816065c35b88b7141e110434a987f30363a8c3628e88aca330343628bc6a8171a543738e69281638d436586c5194e060c726540b8dce39a497b981b1c9a1b240c58ca6916322dc70946e791621184a058ca70dce38d436398631c991b9e3f686e72f4a3982a05c457116322c435b8a0e9163) (ReplayFast.packedGroup 6 0x120c19b40a78dce09f43c9879d064a123437390470016249413e9039125e420481b87930f16029c7ca99a3036a06dc82c9085102611e43fd88931d81029e04f82d92d4e029c7fe99c70342421216cc7110e2e0b4416c95a720591b9e005892504fa40e449790370dce3ec44e58f95010a335c80c80a305a2672c4a1902c99af1b9c7d889cb1f2a0214005892504fa40e4497804309b240dc017815d2d2240b414788db123a08c40ef906d039e664c0e98fe524ee3ff24e5c6e71f62002c492827d207224bc02184d9005e1c4438b958f205a0a3c4e581a91ffa02240da901902ba074c46d88f1017d272e38b87112b1e04644b9c83f07011b9e005892504fa40e449788f7008e272c373901902ba25cc01a808d272a03fc08d4c578f361e2c17c81c10ada03a24b9c02f04fa40e40058925125e272c816828f09b2010c373901902ba236c48e90371f2a25cc82c849118ae0b449d59565338e06b48424c57a05a0a3c07682b1062a0d5483694fb12ce0b5c21d843126cd272e02382b1001640dc3888717007209dcac782d11f2a5704b5381551ffa5aec7f246e78016249413e9039205a1b9c7ca8943928641644b9c2dd2b21250e7ca800b124a09f481c892f206e067c0dc8ffd210a671cb7246e78dce5a7a497d0810e221c5c07380db01c203948238fb11f2a4064ac7969f205a1b9e168959084fb0ef4632400b8f261e74481800b18ca0e741cb970f070a3f9483696b3065207d40ed81e7210e40647fe80eb2b7641fc09e9082801740e44e58fe502aa1b9c01780431286235c08c827d1f2a24bc0059080925f20fc388871701ce039482390192b1e4cea005c27d1f2a272c4a18fe5207224bc4b98c570a321484841907f211218acaf387350016139262bc0352072272c7f281550dce00bc02189031286235c0808119106220f441f88370e26420cb4093a920fe04f4b61838920da664c82380e301b240647d88047011a0674b57494389b2143e2808831107e20dc3898943210509f681c89cb1fca05543738043005e20c441f88370e26143c13e807d02e2420c80c80dd11ae13644a1c5072d025a1a287c8ef01a6235c26c80ef01f23ec480c81d902951366cdc908084fb40e44e58fe502aa1b9c0808043005e1e4c3ce827d208e0c942878fb101be235c2808903106220fc41b8713128604ec31099992752421c83f821d0a0a136426b90810b32335a4a1c0df1286632484381e903ba3ff480c819f20b20b6c23c83328a1f037c477814b03e66324843427d93963f94477827d1f6203540a581f1332641b213ed3b12072272c7f281550dce010c4978903005e0e2413e96b304ae079c0fa902d1ffa421c28797372d46235a4e5d9af20da5a2482389cb1f2a661cb8d49cb91de66bc8369689208e5654280807318ae05b40249039008624bc08c802f107e1c4438b958f205a0e0412b828f139609fcc3f90890e6a41fc28c908321020584cd288d6b30f23bccd7906d2d12411caca85012072010c01780d521060584cd3559598ae0ac40b6804933a202040e78205042e00d480c8fb11f2a661c0a54c578e261c5403c80ed01f603cc7d890811f2a56542bc857d18ad5a26cd7906d02da0ef481c8043005e1e4c3ce87130e2a0cbc1488327042e053c0a4801f337a670c03c80c901d603bc27c9019210241fc0ae9688b38705b41de99af20da1e743c9832f064e085c0a4801f01a2053ccde90390522010c01788310daa420ca4481610b2a235c2889080b37b20c406980e701a242042cc8595291166e62889082b35f66bc3c9879d084e0c92cd7d039008600bcb4d9081334a420c0b08511334f1b9c46b569bad365182cd2c83f0e221c5c07280e120323e54cd0d58f267966260b090828dcf016c1478291052a40b4823908905e61b9ac64d98931923ec40ec9018b313632480c80e303a2235c7fe9737210256eccc459998c52420ac64c6f92106420428898c8b3275c6c08c879b107a1e2c0ec81f303ca40648438ffd033e06740d099a70df241642b890850c32420c30199c711263b6ab87c2b10e261c5c1458311073a0c4c1c2906d1fca3ec40f896b28dcf04641de89ab1236416441f95db203205c407b83810dce143c83f90832e1e421c32d86210c563f94103814e8a1f1c5c38882ad04ee1e4c38985010a1e4224b4d950b2cf242043739988ad47038484054fb808640b4b51825729f566361d9998cb313141483f598781ae5c6e18a8fb0ad3f1e6c3c599a101d15a761bb8fcb02ba046ab48d9cb05a2028ab43d3a920fd59f6024921eaceb0cb41528328acd7035c0718faaaccf00dccd75369a6d207440e98fa4aaeb3f740848fc2aa5f011c025832ca7ef10bc2148caa854b1c4c38b82a505154da67ec81e51f51042e01b87170e2a02540858028a6af1eac3d88f6ea06b0d64819c2b90cd940ae2318217022d409ecce95749ff71c4c38b8fd585520a2a16bc2d733193f0636c953e9de73bcc84545158a2a406a7bdc2b10f3620f43c585730c3203cc9ae45618e221c542b04ef3a13e1cd481e4515a01a1cd4813450f8a1e14548414c658e261c5cb2d4c5789f241fa514cf951f3618147bf4899ad22047a2bdc2b12f31121eb3e8fbe86a75a1c81342f588f211ec80742d7a8c21c4438982b506a659d4b33950b333a4fb42808521079215ec17a83771452))) (q (ReplayFast.packedGroup 6 0x6840dc8fff09a217e4adf896111f60b4447380a2818b20f438887150a2e25b4ae684cc818702e43c9879b107a1c44389871521164dbc28b938f12da169c26685f90c8215047f4813d1f9e5914ae18f9911f6239cb7e40a58172002c2878f95014a030c062813d835e06cc48440c5814a030c84f850909aa1e4c05c879d1f9e0314838998b040a0cb41528385073a42647f481f1027a56e4481903702d5081605c87930f3a0ca2062cfcf0f361e4c05c85a5018a0c4477987131f9e1c4438a909902be134478286030d56426a0afc83d29ed0316017909f007e02e43c9878b1022412cb52829f018a42640b088db11ca05ac0af95b71fd203fc102839882d71c4438a85f90c06134484d85410ad25bf47cc40c5a13e093c82b87f908fe3a22061c0c30e221c5428e88e10999030e28e970d080a15847d080c51f16030c0b5819b1efd05ae41e81190c31057e0aa99128187036428e970d0bf2101401d8f8301863e040f296d311e224147e540c39f06022414f80d90a1203e401f80b9009250fc0b5921f01fe04247bf95b702be3e349a982ad1f123e1c12b80c32bce24d447940c5880a147405c803b11de3e0c0448fe5018a016406088f1120a3f2c7c08049243e28040848f8d02be3dfa062c51d2e1a17e420280b900763e0c7f28089018a23c447c89051f963e04024921f01fe042408e8f7e9fcb07b47d8c6f91f3d23be28e970d0ac220f447740a58a3e029406a80d91f6210146328f8a9f970414b618f9a814b1c5438896ed107a029404280891f6215842028f8311df066c30c40a58e221c5428f84cd0a82030c4779037014a3ec47dec8310e221c4c2e7950b10e53ec638887150a3e13347cc85690f3620fc388871728aa06d40d7996707013196388871318c9059e28381669f2b1c4438a901d0a3a10142668f8511c3150404280d5014a5c944704c65901652622dbc39d18c9143e005850f0b6e408c78ed4610e221c5428f99b12dd916de2db800a99af42843158fec9397100444a49918bba18422dbc0b90b5a1c4438a85b71212251435384d092c320fc38887172b55251605c86ab121116de3cd883f0e221c5c0db81b5035e2494a2a95a88a1f1e6c05c85ad0a0a036c01f800b107e1c443c587170cfe143c2db8909033a06d40d78fbd124a629ca2a89452b565c324a2c03b0e221c5c38a806b00fe147c01482772012400c07f8ff302c2180c14d95b6924b20f43888715331d24263cd87110f161c542b984d1099a01accc888ed8246599a2dbc67f2da115fe44990128a1f143c33f883d0e2a1c442a0951909a1143e28280db011216dcb92899089b3036c05c87930f361c4c9b7938f0af2169c2db864113224da447644058e221c5428e99b285b342742be909485433fbc15086270c523f9a150d08f0c5e3faa146c049021a0a820d2c57f0b06422a0b4d5b50145002e841902d2032059484081a51ffa05a44e5800b1fca143c0828cd71211002e41f81a50f3a002c7e5816903760fdccd59059205a40647fe89cb128a20f43cd867b2106059430b9085006e01240849395015a02348448fb101ae08c448d8961051a086c836889308f60f54202428da05a406406b81a51ffa05a44e5908302ca08c448c94512b2e15e484090871e3a160c26c4169834a40b480c800b1f9600dc7ca80dd05b23f94084967d205a06944a2883d0c2e40647ca80dd05b23f943cd878b0aea3ff433d889702d242143ce828d0e010b660d28ffd210240b480c908319ae513a146c219299e42220b4d02d20323e5406e81a5128a07247fe9081210605940058fcb0e2a073c0eb892503aa421c7f2906d2b6205a4084814907320e8c83f8379070a415481c8507051a53ea0d2d083205a40640b2800b1f96042c0d281a31f6241647ca80d705b2021405190371236576a844d0892676339c9b3c68519c14cee340868719f142268238cc70d06330a4e5c00b1f9600dc4e55081a05a2514383502d928a42140058fcb0f3620f43ce883f0f1606bc0cd81b1049e08fcb1585751ffa4164cd583f7205a671c44990479dd6389c0bc8ccca05b3e5482c82d9128a421441887930df2421c455866111260b5c7578d811172560c7b24cd78c4218ac26c49cb924a074c7f28fb1009266b24a2c00b1f9606cc80c894502ca420a4a2c00b1f9606cc80c81bd1f2a069c7fe81bf20b20b64b54903712360374aed4943906220f4024804d0c9924be023955e924b002c7e581d103b23ff40858fb089f704249ca410b808e042a26cd07f091b1c4c38a84fa85b30b4416e82db205a672c82342a18e2e1c5401a995c8017002ccc69054810f021c06f80a2851b1c44389828d05420a748449047101614843b6427d8f665862053c57909c1002e246904709b24064071815d0016120ca25400b801640dc24684d904fa23dc05382d88dcf021405140a789b240640ae80a7001623dc37a90852106180c08f42d9a032411c24182d91f2a06ac38042d981c60b6405180032d3a40b414b833289b31234823827d014e002c81b8119106220f407c819f033a068482c8f95210a187416d80df0146020c0428fb12e6e080484380d10b2a093c83f86472106189c30184791d1d1236b4d80a684fb3ff4cc481032cba002a053c00b124a00bc13e9039008624bc37390470522029c80c815d21021fec26c88db128a) (q (ReplayFast.packedGroup 6 0x26a47c18f7d12e2029c86c4083809e002c2528f81001a3e1402c84b51f3e020c7cc86f71f3a28a47cd85450c5612ea041cf9f001a1be47c2404f9f02020c00584a5009e3e640068f8500b2002c0d98f9d0c8a3e6a027c00d1f0a013c7be80d91f163ec41088fa11efa135400588310f261e6c41e87110d6e160c32885ab1e1e1c6ccc682d8809f00347c284d5106220f441f810b1f061be47cf86510cfa06cc00584b5107a3e743308f9b0c2e17fc794400d80ba002c06e80d702460234b508f7d04220c4c7d08f8909b23e5c2528735001a3e040278f83020a074406184e52bb25a12061c4d91f2e020e3158f9a809f002c26c8f97094a042cb9b8f7f1f3e077431796f11409003606e808d02465a841088fa101ae3df41898f8909b23e5c39a804f008e5aec006404f80161c443898039009e30da006c08d01ba048c06b8f7d06263e24b5082111f4213647cb87350f3a20fc3898f83001a3e3c1fb82d307aa0c547c8404f8e363e1a006c00d006e0a9404680dd0246035c7be83131f125a841088fa109b23e5c39a800b0e221c4c1798f870e36013c10b848919fa08b4759404f9f061c443898f9103aa032c67e400d81ba02347c1812301ae3df41898f892d4208447d084d91f2e1cd4023800b10621e4c3ce883f0e221c4c06182f31f0e1c6c0068c37062a4e547c883f903aa0b4c67e8219028622cc0b58df2801b023406e812301ae3df41898f891f0e095c00596a104223e8438d8f7f020613647cb8735094a013c02e80330e221c4c04183151f22075400688c919fa25e448782192d9e13940bf86b91f3d030e11581c2811b048c07280d3001612d401a84fb0186315c046831320c240f42878139200203fc15283151f9e41c423381d526d904e638b87112b1e40bc00584b50f361e2cac882d12d6202da07fc0e509f63fa4091800b018612d462b90612002074407f890112320c5414f907081ff039427d81230186011c01a808d272a03fc189903d00b204e41c481668a1f039427d871702461c44ac7902f01860c4c81e8257008e00d4046939501fe0164491892911f6144c7f4850f02cd144e01a82a502363f3a287c05b0712578a27dc12309c30844a30413b80b2017409d44d98b2a0bd2236c85106b2637217ac7130e2a3c5a108c52118c904ee108813a853f119c119428d926604e2108c90712ea1382091c0e301ca20f441f966b053e412c023808d006a4e54146812d024641440d581bd022d048e071800b024617fc8264123853e59ac023867f006a02349ca800b096a20f410881230c390846071829f2cd60394825828d08da084417a446d839e0774ad6859920a50bd6146812d008e00d4046939501fe20f441f82f520a65cdc23642f58466246448096850c4218bc2469048842319fc071966b053e0394825828d025a002c25a8831107a1e2c11682112b5a4bd49f785990b2a33840748cc320a641243288685260a18bc7964211825a011c01a808d272a20f441f82f520860844236c121022d0bd623682f503763f0a17ac12d107a20fc08c986e851b011c01a808d272a002c25a8831107a20fcaba8fdd02320a34b3d8ff50cfa414c0eb84d92db223d447b890b123608cc17a861d20a2198467081810286085c6ec842920850bd611581c105ea410226cc047006a02349ca95750232002c25a88bc82cf0c5483840a382ce16dcb41400b81463c740054405856a4fb216ccf8706ee3e32152c04909f5028e00580a30a3a5c3441e9518853f038c06e8f8a840b05940ab8fea8147028c1158706834b55842314167808a010c81d413d99ae424a061c0e52d6d029680a900b0626403412b80ff1f7e3f641c495e311ea046a051c0a3001602947d480c328c210147c2802d0e221c5428e84cd0a825c342fc8561204603bc023883d0e26319480780df027a407c30c810b1fe25a9c47288eb12c61a3434490130cc240942cc936f203601141bc900b052e059c8088153856a4d7209ec7110e2e0b44cb38fd68187518438887150a3e13342a096ed0bf24d6480e804710621e4c3c58713203e21cc288950b0fe6204c0768f7b2be615a40a98f850cba03842de40a580161c4438a94610a3e13347de851f0f3620f4388878b0e2a5c3426686a70c3206bc2b940a380161c4438a80a301860294b769460814b002c05c80a5027a1c4c2bc936f034a0b6441e86f70c3105ae21b82d6818b3e5c2c18f9e814b029400540c38e2615e49b7901b0afa4074052c51d2e1a158441e86190a3a04acb8640a380161c443898715014a028c80d936f0a2e13342df87110e2a145c266854112da1c4c9c7936f009a02e43c9879b107a40742d38641203e3f6428880c32c8a59a426c8ff0818715042fc879b0f163e142b996fd0c2a2394c848fbe8147002c3888715014614742b084052e1a13342a080c31f2e17e405c883d018a3f9c02488ed0c310316b7e88e511f256bcae18fff03363f32061c7110e2a147426687130b7e4dba051c0b9001620f438887150146147cb7684cd027a5732051c0b9027a030c05c87930f361e7441f87110e2603142d290971f9a028c0db89250a82067405a81b5334641741fb820502d63c8416984011abd081678f8d5d080238c20b5c02f0a26036c01f87490e9a16e40b0908e814703147e680c301b61c4438a8f97010a2514492908f02c2) (ReplayFast.packedGroup 6 0x1ce424875280e3211440b406d93d601b2037c43f08161272036c29f00e601bc038806d001e2fc445b858116910a7e14f84ef17d50a7e007806f00da01c403988b511722fc49918b48845b00ec61f872b18b908a642d875910dd047608e8a98844f179c34786d30ce9086635d8816842f0ae41fe83e084170b248468363278a0a24434975320f1003e4f5800e83db1edc4aa406383da07948cf4039a22a07a48714037a3c6554c8ca400f80de01b4038807300722164994991f001e2d24533801117b6432c58a803717d6520c55383fd057252f4a078bd528462eb201bc00f00de01cc994807100da2d24c8d997c80231fbc932400f8fde4994c8f8037001e018c0084209acca1992031d0cb2af200ec4238063184a2b9c58e94bd29061cac5fe8aaf30ce306a031c84710b21fbc4568427219655e401d94bd281e08245298b2b161e520c395806302d65a32104c68307fe0824527982d14d508261ff8683108e048a007c03710b21fbc45684272196647c9948a5916aa2da4583800f290605e434192e1153100de8659579323e4ca40088847297a00dc52c8b5515a22c1c2e98b4e806f22ec008c209001f0044007991f219606640379579029200dc01d94bd32362bec5988c11185605e42e98137230a182c89c4209b23e646c5424201903e26da085d23730224532061c7cf060900e62c08bf7018652543df803881872ddca3c8b0117ee31ac42388bb0186318c62299bb00261ec420187c1174e1a1c44a8a0d261e447c4ed8b368073318c3998c4516ee01b401b8039007601c421194a9260e042c5d38b3715920d5425c83fd0662498a0d4c41317c905fe42485d282d71ec43dc8ab482d31ee48194167810a03540b4814a818700ec399872b018504eec3c879b10d60d6cbff4139877e127a091d32714322834ac3411d884a042a053c0a728f20202085c2bf0f9a5aaa061d98118d5029e35b92cf0092011c02680c3014e2f44988853701b630cc22d8a8b0d7a04163248c16814f1adc96780c3008e01240538a8b08b608fc11340db8096011c3d187970659030e025804700921adc96780c301b603fc22d8323074e089c1148497020a2ecc35d818b176d041636286bf16a22ffc83388b918265944081c7bf0d26225a07fc0ff14da1b1453140ff8d921b2c5d940db809a012c02486b710d6194442085ed0762116c06d86c30d962eda06dca630d7e29ca061c04d0096011c02486b70fe24c4429b972f065a116c32480c2818b013402486488187030c36486c317fd030e53686bb14e5029e02680490d6e1b043638c33182e21ac9bb40a5adfa15f4835408d8a2e642a044d61f11fa5b52041c865281d017622488ae80b31eccaa1404f801a20f441f87110e2e013c02c8fd9035e067408b80351f4a0364cd08fdc80b720c43c988ab05ae002c25a969311465a548514059809e003400584b50f361e7441f878b00b606bc0d181bd03763fc4811889d20260fdc0418059203a15b406d85451f5215fc71383d5062a405202cc00d009e016c0d787170e22020cac781a31fe206ec809878b037a2274811800b096a08441a9805d1f524da4044805911263fc49b487110e2634047b5821f0622145202cc00d00b2123417a85930c4224348124083809e016c00681af201e03647d4805d824200d202dc04f107e1c4438b805d2b1e016c046933d001a0164005901f1f7e3ea47f886050202036c9b4811d203a23d4041848d12025b0c80d408d8e2e1c44ac7883f03520e0202dc717009e1c44ac7800d00b2016c41e883f006a045c0ce831501490176006805d201e407c7df80d901ce04047d4901d09b2406c31580c280bb013c41e883f033a045c01a805d014e3edc315808c814f188406d80d920964134246862b209102367d58fb3014e5a9202ec05d011a03647d1810101863eda01ac0350e2e1c5449740c380ba002c302863a811b002c25a904d1f8622f4080863a810720c441e808d0c99013e418883d0e261c54027864d0c961b5457a84f8809f013c06f80d5001a002c25a883d01060314081810501863f6437c86fb054203fc7f6410580161c4c80f8fb7209a1be437d821106260a8485090a50a963b82081c00b096a1e6c3c585750df6138480740c381be0354006805900ba002c388871301863ea4807901b04220c4c252862b0a2a13947708f4d12e212e44d486568187002c25a88310f261e6c41e86f90df60a8445586750c2e0b5c06590a9114641dc7dc820900166024061860502163f4a061c00b018660242ff9006818b020c02780d501c2003400584b50f261e6c3c58571203a3fa48458fb5213218ac11f81030dee42742d080c48207426400584b5107a426c07fc6170197152c2ff8ed0818b017406980c321b24002041c7130e2a0312027cf81009e3e5c0418831107a1c4c38a864b018b5baca3040c38c52002c388810503d2196467684b91989020e0068f8501a6002c25a879b107a1e2c37b86f91f3615d47ce86171f3215142ff80db1efa082cadd8cc301063e0a053c48d011b1464b40408383ce07947c88f7d09b23e6407383151f15013e7c08831107a135402780830d6e194431786b71efe040400584a509aa00347c284b5011a073c09d80c51efa080451488cd1f050236317800b094a016402e80d3096a20f45148f9b0c36337c32b81e903e6)))) (q (q (ReplayFast.packedGroup 6 0x15ac2664ab590a6137c3ed86b90a5617849d285848bf74b042a390d6801f003c2fd4aaf801e6732553c00f332d2a66007987e950b003cae84a6b801e610a11cc00f04711a76007869c925b003c4964099801e0262533c00f304927be00789ee878b003c1e2474b801e1d2a515c00f1455130600784c08253003c0944247801e091a25fc00f097d2966007930286cf003c1b34a53801e5ca2527c00f26e9292e00793a09433003c9cf4a05801e4842500c00f266527ee007927893d7003c8aa49db801e5dca4e5c00f2e6126ce0079444858b003c1624361801e0d824bcc00f291d063e007818e92eb003cb264971801e4c6a4b1c00f2c91258600796b892ab003ca234953801e57e24a2c00f15e524d600789529267003cafd492f801e4c22494c00f298d2496007950c9247003c9c04919801e487a1e0c00f0781243e0079090921b003c5004351801e0d42484c00f2771241e007939c920b003c9de48fd801e4e5247dc00f26a523d6007934691e7003c98c4029801e00a2040c00f010123be0079320841f066c107422d91de08b4936854724d108b62a5822c91df431486185452181083e126819f11de2e64101824f033e55a447793f50456118c9839513079a0674ac181a110de003c2318195041e0ab4132884b10b62174a7c88f3288a16f400d872b04ed23ce3f29045084e05d440a880d0dfa0c543d387bd0d6e1bcc2ca96e911e623d447d88fd1dba3cf479c89039d363cbc6b88901908a100c40b48fdb09223f47af8eed1e96472c6f848fd908e60dc4de88d1122e285c0fc889511fa1a346ab84031cf923f67a881371bf123ee77f8f691ee249347a248f591ea240448188fb1bbe3cfc47e8f2c920737bc7b188fd1e9124067728dc91df223f63ec962491f74934a6e87d91ed523d645b88f50fb222945118a1f139e4e8c47d8e911d1e433c73748fbb06e3aa4a8e8e7291eb39dc7558e95249a3aca479c8f511f622dc47948fb9a02333467c868d19cd23d66568cb519621a3465b48f39a0632fc6438ccf19f6211420181ec91df003c477987f079a2e841be48ef849e55a43f2875f0036005c00c819d11de560ccb348ef84064c1c99f8463033220d4b0a48ed97c21ccc4eb9337138e5dd2475cc2d18262f343998c5291c320f4c77800a91bb003c2fd8de691b72114a1448cdb08e232e9cb9856919320f44198839315d0906120870484d704ac13586188ee321ec3b848b38daa63e214fc7b9053d162e35c858a915f213cc6e420d80620832455c7b33069228e423968c88bf213c22f43198dae0c62433c8472b251bb6423992c819b1bb4066448d8b621232431c88928810176431805c867311f419c48118f72272a3fac43127ed1d4e2908fbc895b1e5c256474d8fba656a399c7db22ad1c6e3d9994c8dc71ecc9f046998d7a548a346c7b32f611a26b0896ca8237055408d420b88a2082a22cc85908b1052e06a814a8afb17942be467d8dc62f12330c6c72b111966440977a8caf1f04c954651909a626a322c8471431190e43f9244820f21fc083464190fa641231dc7af2c4d185643f87f48c1710848d045bd8baa57122dcc7ad3031046e080811a893b151c24e45b78b665f0c65e45b38b660ffc2018c728b6732642008c7484d7003cbb1840f02560644983826b277916660e990f08b2b1e243c785a48b271f94c5083490f2251722c0c1df03e246622bfc04d009217b44fd457d809a01244fd40bb8a4e16cc05d85868aeb077c0ed90f28ac3158438345698b7e53642d1973f2b9d15860d7861e8a67003c36d8caf0dae32cc26f88530fb61b4465a852b0d6e296c42c89c519762e643a387670eca1cdc27089d70b5a16c49d18873195a6514a5487c70cfe32f4383983b02e232c4b66892c8a2b2754b0d942e84af17043e0852d0ada12d400593d2829f4ce442d87592cda459c9ad408984ae0222088c16d02220e540a4814f0c8657c2287c35b0a1d021e16d80868a27003c46e40d181da034429696c48a1f21acb20427f8086232c13f4061805a038403044fb98b61f3455e44f78bca292a270c737136616120a2c00f106621bc50482b50d31033600787f110ce13d43a29915019a0a1c9dc9309028a194226cd2a3225215f495444bb8d8a1b2c675449d81ba5b92246c5270fae1612244d6bd17c1119e15c83fd30c111260b6863c841f083c93b43e1801e4ccca2a43d58f7a1d7c3964389801e0124a384363a55243342a3929e86a7211c34194e52f390bd601185332f9e629a179c00f0d6204ac1be95fd108237ea16cc6db09ed0a964ea886f13721d1cba4422d8a92499a0d4c845043105ae3ef940a8273211c35f9592801f1604007411d8d06211c3db94e513a901b61a484450271004e41a93f8801f08b4009811d045a004c00794a91679003e116806d001e51e4568406d802600ee1fd927a801f08b401d8b07057201b4009873316b62124384800f10fa2144b93931712b617742ef9905169e2d54c548b42807706a4009c22d00da003c01d8b6f32fe211ca41872b00262a640b587c1167a1a1ca3c8ad1053e276c583429f886e100481a422d80da003c45b88b932363174116948300261c244248ac30f1e0a9461598791822177414f42a5801e22dc45c8c5d29062b0c036822d10921c242ef829f801e51e457d885113b62cc415c83fd262d) (q (ReplayFast.packedGroup 6 0x2eac34785e70fb2185c1138b612c09089e39782270d6e4c745304975908a1ecc57389d11342183c42989830c5a272496f870b005a00cc4ba8bd917ea1f644bc85510b5a1ba45328a6f8d924c724bcca3910f619fc97a85db12f2237c1ac8b1292eb1ecc57389d1130618b44e492df262630bc3ec89750cfe093c38086b70dba4c7453749758f662b9c4e889830c5a28f44e18a1313924b7c422802d0066154444a85ad116a0fec61198b912ea597c537462d805a00cc29486850aad183e019802f0d0e264202ed3230c1e2134429885518d2303c02e8af88c1f1ecc99180310066536c57c860f10922fbc1e49549265221dc6078c690e8e1f6439089c925be265c5f08bc926262ae4c688c288c1f1ecc01980310e4a0f244e4899725be21dc3a3860f26522fbc6348b850fb2280c6078ab909be22945e486bb262630a2307c7b3006600c439289c925be00b43718c29265231a43ec860f0d6e1b4c98e8a828c1f27244cb83c910ee1d1c50184d50fb227444d092df006600bc55c9717114a303c313862d0c1d1266068932309322e7c99482f718d2316c42687a905de27244cb939915862be42228a7a95874ca463482f718b61d243d482ef1392265c50184d5109a4b7c3ec8ab9114a552460786bb09be30a4bf88bc8957310dca708b2e94f709e4ad248b387a20f3c4928a010e0d1d2e34182ec89331ec457389c31426272496f80d1265229ec51a8ba5109a1f6455c8b8d09320fec46d867f116622943a58a5d087225e4585474b8da61d2a459d329174a1adc5618a5d0e970914380449995722e349948ba50fb2213451a87b115ce272496f88b5173a0d24c5c8a5d09321b243658ac317122df43a588b295871b243658b8925ee2df255cd329174a1f6442687b115ce272496f8ab907f62b0c564c8b517392b0e9948ba5069262e452e86c309334c744528ad5084e0efc24c4ab9a6522e943d88ae71386284c4e492df11b619fc45a8b9d049e536c1a4870100de2b5435b8b0b086e229253dd32914f62ae49f58ac70802290a55cc7b115ce274c4a0802d00624fac1278ac705be0b9c19782b900de2cd253dc2f70f622b9c4e9894113924c3c45a8a7b15724fac12794db157a01bc578972716512ae654a93eb15792a562008a7694f700b4018832f067a2af417182b914ef53845944a43a9c22cd24fdc67f26a90bbe01880330e921c82068c2ef183e034462686a1113603442118c4c87cf00b4019802f21a606ec8b942ef81a2313421180d1189a52a45cb802d00624c94ad98c350dc62f8a176c5df303d091e2f0884f30e503460688c49117622d45af932918a903460688bbf14860bbc17683fb1126091c2e08b9707ce0bbc1768893048e03445df85c105ee2e5a2e0c02d00665f02123c2ef048e25fa1f3cb5f08060ffc55c89ef05a50bb617782ed148617041f38b5f116e31543f0926510b2307c3428b970f82173cc9393e3296e1b86b3882b3121d0f9e016803107ce2ae417382b905a60bdc5cb8685280a307a2e0c93b048f270c12343e781a22efc52187c307ce30d457389d11306628401680330b5a173ca328b9687cf0d341ea875f04e220544d982f387a221da177c7b10f721edc61a8ab9172e27143af98bf18aa0d3445b8b5e85db0bb450a89cf048f2b9c12342ed91b6091e61a89c50ebe315443b88b707922d7a068c02d00662b0c62480d1172e1edc1238c1f0d0a14a42ab897f13862b9c61a82eb8f7a1d7c5c74247848e4c4c5f142478a6e03445cb87b7048e2b0c62487e3005a00c4019802f0bf2211c4fd8895142a284c4e78981127a267439285510aae264461a85ad0f0a301c17386e115721684b7494ea81a32b0c62485c105d6307c06887b92b3e2ae2068c2ed17c6211c0688ac318921f8c019800b05d6307c9a582b7048e00b4018802f112a28545098a0d127a267498782e70c22264455c882b180e4f0497983e705a50bb61759313183d03465618c490fc600cc00582eb183e221c2e087c10a5a19fc4fd92f730be15b45f1938f2dae179c2d295bd01a22a52175c2eb15721ee41798be3048e2b0c624802d006200ccc588a770e8e0cbc16f893b13861c84b038c3485d714b41238ac318921f8c019800b005a00c453b878d2e420bac17782ed217d0bce1238ac31892211c34185df303e267450988db186a1d7cc584247958631243f18a430066002c5648c1f05e62f8c53d8ab915a22e5c9c882d307fe091c5af4ad1908e1a0c2ef981f133e260401680330f6e28b253dc2f317c6211c5648c1f0d06177cc0f899f127a26045618c490066002c01680310f72100451682d3172e222453b9721065e0adc17142f39592307c016803315a20bcc5cb87b70a52155c4bd93c715e62ae4200840305a62d7c1ae981714f6433cc6f8c0695e70bcc5cb87b7005a2b440198ac9183e14a42ab897f13862b9c61a8a4309812b9e018803314b3211439242f3958631242e087c10a5a0fec3f18a430d6251542b698a71572130c2018b5f14b20bca568cac9183e2b0c62487e3148619fc3428b970f825d549f78ab90986100420182d316be2964ca349fb8cfe221c5618c4914861a1c5cb87c113f52b265688ac915712b465618c490066002c9e087c305a60ffc5af834d152b2b0c54a8c4895930fec521840113960b4a561c8b527ae315212ec02704ba) (ReplayFast.packedGroup 6 0x15602a80c9917231a202ad4bd29ae303c368873318510146991805100aa4ca4634405d88962c9202ac0d12646014402e8c3d257e552460787d9005a00c43a387650ece1d7c62d83c910e6282441a885f15f20154541824501922f245f089d71272638c225832f067a126c56083fb05bd0326122802d00661b7438087050cfe16b42df8b9f0aa21eb44c1856880ab1f644268a47005a00c421d8a6f144624f4a098a1117c209e45e4805504a20324197833d15821ebc16f82e307f6530c15c8b2e8193127c250843f07f62cbc2c48e61185101563f880811252172406483270f46405a028c05d01a2014402a82f33266310c33a92bf0e8e64cc12287ab0fa6214c2a68bf50c1e2f3c26f8be113ae27749d194170c9e1adc369848d185e2e9429586a32da21382327d3150e025e24617460fb2664afc3d587470a9a2fd43b28a49048a1f4c36e86912a961c144c188ef0b5a15a64fc87fd065e638a2a6d933048a15345e786dd0ad21c04382899f0cfe16b42df898130422e922a6c847006600bc5f089d72746266cc1d8991185e19fc32742f3a57e0154179932918850bce3a380d1265215345e7860f17ea1a5ca0982f329b62bfa179c84710f61c2c42a82f313d20f242ee8b851829183e994854d179e2a243a380d10c1e1a5e5f08675aa923052307c9dd282e0f245c28c1509be1ccc3638c2f091a1a5c5d2454da6521d1c3d580d10fa615322b4c847006600bc4c8860f13f616fc5d2454d806600bc2a689d712fa266c34883c917ea21cc50488470e9621746178c150d9e14dc33a867f1321153654480d1006600bc2a6897b13321a445fa88470e9630bc36783db182a214c4c8860f0e6e19fc5d284d50ad115363f880d1261e0f24439854d10ba217c49d893f182a2bfc4c182f330822fd4348d313279a30bc3168ba48a9b21cc41a884b10be1ce457f82790a9a2cd4a938ac7049e55ba2a6c02d006210fc16494c30d5e0c941fd994f158d0bce1ac8a42844f21543764055a652310c24c8c6080a30174068870b109a014402a82270d6e0bcc17583db0d2222d4a6d887b18462bc460593130a9a1b245f4835914fe211c2ee88df048a2664a83860f17391a46068805d00a2015411386b705e60f6c17586bb12490f6e42e886f10e61d943b383bf07a20f6c026872f11e90f6e42e86492912552c1c442f38d6e03443ec884d05e62df43db83db176a1aec568862d17622eac4bf84f716fe4e24a5043db87b62ec442e91670d210f6e35b86c914c20914a8242f3946e0bca113c0d100ba014402a822707b50bce1798691916a2f0a179c75f317e595c179835087b722d424c8bc2844f034402e805100aa0bac11383db116a211c5ce8ad10d0e308c36785370d222674307987918151a463db897f26d660821edc84705d603443ec884d10f61c2c3e388b50d22308c2ef874b0d0626644ce93c725be237c50992e3306e22941ab877302ea0f6c2138895307a2ca2113c0d100ba014411380548d2316fc36795070d22594c0ce984e844f0bac11388b517d1089e1759313279a089c3aa8b7f124b22d4605475585d64c4c9e682270eca22d46058a450daa2e14477872f924a543a113c227116a308a113c2270f6e52949bc862c844f0f2443b875f159101563ec803300162ee4113947515d601545ef93130eaa306450f93a312ae55249fc8c01105e52945c995ef29c22acccb48b2080ab1f64113947515d600cc01788470eaa28844ce872f0e96135460c88230d9e0154600860f13222e4c33f85688eab22d498e8c3b14ea171c1229442844f1adc51f822718321aec3618c0114ea0914aa587050b8618464778b84844f1adc29b805514ea1b24c3c8c0080ab091438285c7116a30ea028c05d01a2014402a86c50d961afc6008a750306306202ac05528ea2bac3ec884d0c223064113872f1441089e51f88a524d610dc53a822716411cbe3ec884d27121cdc309c747257d18461e4954910ee30043a3873314ea22d4c728c3a80ab137caa48c0080a322d402884991489014645a80d10c2255242bc80510e8e1d943af84fd00aa536c578405597c24e24510985713ba505c4eb93a30d8a137c3ec803324d61cbc53f8c23048a178429594a530764b4c2c28b9d18622fa4264923280a322d4068861100ba2764c598af100a254e455e4051916a137c3ec884d08ca014402b8055005a00c454a861318461cbcc2b8a23127a504c16f8737066e1d544f1894a8e5f10ec21b8a7f044e2ca2309c8b50c2610dc53b46138bc21b1426f884d10f6615c4669873144222344d19535070e18da308d549116a302c24cc75f3165089e2208a1880bb12643d985410e320344016803300ba2b9c4e8898329b618b411386110c264c4c3479341011a208c5d885270e5e154a411c85d2ff9184eaa48bfa8c231264068805d29b6089c3d98ae713a2260c31689a11392265c422802d006625d42ab85510b8214943bd800117a661e45ec400180a2014c02b8055006600bc30986110cb6208c4d78977000216ec3a4873692eb19fc3438bd317b22174a3786cd2c6e163437e42278f662b9c4e88983005a00cc11385270b82154c33f872f8b5a5342113c8450f662b9c4e889a10c1e260c316822715be2b949898ad8844f21143d98ae713a2268430780d12652260c31689c925be1c644ba8bb5179e))) (q (ReplayFast.packedGroup 6 0xe1c509899d303e176cb8c8a3d17f6217420888dc870f211c44a88bb116e1edc1c381953046126cbe88c14870f2fec45d88b7070d13ee24d8195310a5f445634489968e2d4c34a8a3314ce2c142448b4d10ba17b436698792ed629aa244c84710f61c2c0188033005e214c2ee8991133e26644ce89cf11be284c1ab835910222b3c54b83bd29de63fc5ac43e787ce2d1c5a9868716760344b168b4d09122c1427d89592fde295c5198033001651d456795270b8a2a5a27dc5dd108e21ecbf3835928ea2b3a244ca3314cd0f9e44980d107ce2f644238687171a11260188033117622dc4488c23185e173cb1193d7138a4f8c5fd8bb518321d1c244872487cf034422484fb0ad222dc45d83e68ad322dc446850fac5a1c2c45d850f0b9e567c93a8bf5182a2b1c2ee82b930262bfc42f87b9005a00c4173893b13862b9c8b38c428a1f004463044fb916e13de59a8859136222ec59444e98f561ee459493d51521112645d88b708920f9e24d868707cd126e5d29275173911260ca8033001614c4be8880918c1104e5ec88bb116e0f9e5f4927517e90e563db85c107134e4c44a43879846588c617434fac5a648460a42f3955a3064a8a8b1a85df04ac0168033005e1324978861d215e09b4056890485bf211c34182ed284e538a094c03307ce4a2201dc7ed25ea5e94c0d400180a20344000803b02520b7c9828a9685bf52a40168031292a1f343df87c509f62a7c55986e3155a64fc16f4129807604a4177930515490bbea5486a506564df486a87cd09f62acc54f82ef13a2260c1798aa327ae0b7e45c8ac682532d1c3598a96807700b401884ef070e00ec5b38b470f5e1a949e190d507f62d6417789d312820d3c173403b807613bc1c383890f7600b4018949702522fa461d86a527860b7c4e98941072a0b9a16fc03100661c843a3886f10ee0dd4ae94129805a00c419882df127624fc4e1898305de0bcc5dc93d702510e26a54802d00622e0c5ce803b0d4a0cc416f90d512762e4c4e182ee870f13bca54838707122e74198803b295200b4018803305be24ec4e18553292e2e4a1c4c02d006200cc3dd8389145a26144a0927b07f60b7c1738331072b0ae42098b28871349ec016803107f60e241ca951d13a6250416f8331184629145158b28872b1ab444b90d5183230ecc9e812887130fec3dd802d00620ae4173893b126e270c987951d223e525ca3a8aea870f13bca54802d006228cc5b38b3b0f5e0e1c5a9869321aa226c5ac83fb2a3a274c4a08a2b05ce0ae458243878f5e00b4018803310fe1b8c2948a2d16b225ec9929713069f0ae42098b0485c7459c17589c51096217c5be8ba515aa090e2189872825322e462140c98f7a1d7cbf540558f86172c54c8b8e800301445b680d100aa4f5c634800117de0e1c56085690192303c1758c3d0f6a0d3c1758c3d262630a401680330252288c4c0850f0e8e62c44378b9f106614a4171855681932db4019800b10ba1b542f293cb09ee13a40648c5b0f1a171c4378b850e0a0e543b5838904861122064d3d701910e1e5b6805527ae180463442ef8f520bba000d3d718d22db41c3849b0002180645c98d918b500069eb8c690ad230f4424803300622b043da872513a226844c189c9132e303c36a85f927ae31a43ec85790b8e1bf4a39867f173e0004c10449b96da4f5c63488b905d6316a1c3d3d718d22db41c38a23139e126c2b4c8b918b5154e42495f4893700c401982eb0fc630f4424951d0e4662045cf438782520d3ea3a8af882534f5c63487d9109a2db42188a6f117222945418c5b0d76171c3748c2880ab2db40688bc900aa04a41a78c0f09362be41c38c3d0e92316c2b48bef0c02288c2a94601909200c401989cf2a3a1c945cf87b5317e0d04560456996da0e1c61e8b9910de31a4419855114461f94b368981208a2b045cf87b505c617021c3c4df0fb60e1c5f794b317322e7c63485270d8a15445118981131a0bcc2c28c5b0b5a1ef4bf54387870e154e2a88b9918d115462189856870f177426f88531446288450f941313464e8c4ab93872a722b0488f8b2f06ba154c31b8633070e04dc2a88a830c025e1cca28c288aa71b143638c69323e2a0a2a8c5dd10a61c2cbf3978d10fa30a4634854d90b21b449dd449b96da0154c1c434f80aa2dfa179c02d0066149c3d685b10aa504a60688b6d179201540948c5b10de21640644129825230f44e2916716fe31a442f8c0f15f22f8421888ca825304a44e4899717c22dfc607412990ee291c01880330e421c8c3d987b510922e7c560886f17de62fc41983cb0d460d3c094405581a22f24019800b00621d1c02a8c3d05e62a0c24d8c0f17c21ccc4eb8c29138e1c843d487b30f6a316c5cf98751581126e24d8af90a1e288c93594bd18d1143e0188033139e1c843d487b30f6a316c5cf968b1581126e3ed8033001600c4abc8c69109a10cc36588a51446273c39087230f52212462d8bef0f1a143a179c055187a1d1c5e480d10936272496f899717c2303c42e86d90a9a2be40a3851b05e515365f08c0f0fb6215439b84d50dde208c6348c290862633224dc747148e00c401987210e461ea43d9884918b62e7c5f7876b0ed2173c35182390e0d01563a3875f00aa316a179c6d9028e17ba171c67f2a3101565e480d100aa2a0c45c991f18d1) (q (ReplayFast.packedGroup 6 0x184645a8d870b97172c9918d448c1f094c128896315321754b25449f8bae175447788771016127a300c5cb0bda351217bd5671b0e0bdc35b884706b217046c48851156e093cc5e8d530d0e64d497d8d750bbe2554c3c8d7c8bdb0f2459242f7908e0d642e08d8910a21dc46be85ed143e22943be876f05ee19b43438d528bdb211c1ac85c11b1221444ab88cf0f02548433f86870bb605d49808d528b9717046c488b71172361c2778d8485c70b8c02b951915320f3450445c1a9ae1b5ca6b8d750b96535cc8f86db0b8117161ac888302f217122e5c6d11af91716a96894c8b83357464087ef0bc214ac36088592eba4eccabc84271a66347c0bc8359026e215c33582012fc115a642398968ac322e46c245338a7629aa287c8430c2e12d400544898912546227dd60d137111463538057049e1c0438385c70baa1844379420b8fd60b242288289211a082ca008095065913de15782b506fd13c62ca881289d35a3c22d87a312120a14ba9449b883625a2244c411126911263a382791421050e14481428887110c74886851cdd110e34186871ce5104e38584df13cd103e3bd8777313d0fceb73854712dd0f9e15c98fd12b60f921b3c6c30cc90a3645b88b51d7502fe3888842800f0d6c1bd40058522001c47880bf00060014146414b81aa514c0a542238446567411041438fd25d1427880cf08b60cb416582c706ce00a40a1927c87330aac1bd4395826e3d521c3c85b0eae21c2187c5790eb22eec187434f8fb265b2179c6830a560d4cbef87752e950bb6b6b80b685c721bc16fc6a710665462068c40f2ec60b0c1ae956b0f9209d40d1830880a321fcc6a40318a5e12ca017c44312cd00b63af880c800303443858051000221ec01682e3005e2cec1768b47108e1a0c2ef874b133e26644ce89cf278e4b7c509803116b20bcc5a688533076237c5a0835727ae5d545ba8a970fb21aec4f282df102222940ba83fb160a109c1f942f394660eac5b388b516ea2dfc36b876711e50bb6171802f16761aac32f80d1069e2d341769519025620cc504861f05e621ba1a7c6ab01a21794a628b7f170a185c179c747056a130c1f3876c85db2cec3558a33069e52cc9e688b50e8e1d9c5a08b7511e61ccc9988532805f0b8c342852915a20bb45a3897b278e1a9c017951931be04ac2ed8b4d0c3e45ec331938f1f8d0bb63db862c806300c401982e78f622962171c0d111760b8c1c3874705e61da43b588b705cd095e355825685cf0b9c32f841307ce2904176839527ae0e62176c52b08920bb45fa962317a50bb601888470d06177c176899f1332273c9e397750cc6310c35b974e872b2eac1ca8aa2889300c45f089d72746271cc1d977517bd104e5d293d710b2588cc9c8b7d17121ccc52e43e78d4e015c01894b7049208fc0408a2f0afa28ec9f888ed146d0bce45d82e305ce30ec5ce87b1108a2b9c4e889a10e962fa445b82f318c10e1e45d8387173222dc6304387b2520e1a1cccbf5158e0e5620182de870f0b9c5cc838685c70b9c1718403072a1d7cc949539153d0e56522839917390b8e17382e2870f22dc5d242e3869e0b8c1c383e72cae1d7c1ca43e797d20b7c1ccc2c515790e56a5b98bf121a21da1c3ca39148a0b7c3af953914610b8e5c18b9d0d06177c171434f8d4e0d3c5ce8a350e560f543af916700ae21dc26394f9055a4d721a7c6a7099252cc3e396072cb2187c3b28a45024e0204058892c85e71a8c42c8b9905de542caeb851f0ac215ba177c85910e50b9e45d87b70c5a25fc4e18ae712f64f1c568868505ce100c1798387069e6514a5286b70d760bba1c3cbdf2bfe2a921a7c6a73202015c395875f22ce131c5bf887729f228ec1e5935c85e72fa45228c3b09822af2173c7b70c5a25fc4e18ae7130228544bd93c70a521a1444a881d116e198c35b82ef328a535c17342ef85de2f3c62182eb18c10bbe9eb885927b62f0a173cc1518860eac63041bb8a3a060607a85d8825314742ec4053b2221bfa016c1290002014402995f70d4e00b430c812716a6060445d8c2283032d4c51e86a700ae2a645cc834e80af175c31c402d8bca2d4c35380d10256187c9c7802d183221142248688805b04ac30f85e517f6210451e802d006200bc17784c1171a2ab43db840300ae2c6c15c82e7126e4c3c88f8ae5077a60e4394837e80af04ac2f58945328e1044aab99590732457c8ae862b2279014e000805100ae2d4c1a7812931be04a45cc874700ae4f5c5da86a7266201445a985f900020344018802f17f6137c5f089d7138e5dd460c876509fa014c8ba4057abee04a2029c05300ae00b496190d70cba06bcad681bb034626a491d912f251e481448581d307fe0602094c00100a203441f3848908260344028800107ce122409483fb08060ffc17988b709ee272cc418a3085e7211c51e8b1b155a27bc5c687b705e60d3e45b8c2e85e700cc005802f27ae21645da8de70b82176c6d24129908e0344019802f05e6284c4ce981f1322176c45b812917f652f461741298d2a39841a7812926de208c5c4839517610bce179884711b6538c44a88bb116e1edc1c38695093614c428784e8870f28f460c8aad058a2e32179c84710f61c2c019802f07a60e1c42985dd132226644ce88df14260d5c46d94e3112a22ec45b87b709f60bcc5c64387908e) (ReplayFast.packedGroup 6 0x41ea0eac06303aa077c0ed90e091172424b9943838fee46ca155c2ab05620e0a3e8c3cb10e91c9639280dd01ca430a392d0bb01c2486232cd10f0b0248aa2bdc1d903ba446a04dc09b0256129eae9886e86bf326421b8cbe84bb147425340f9a20a463c0f9921c81371fcc04d8421025609740e695190c3e574c07c88410a3e132427b92db2a161c943d3890e84bb108405a80f98256546430f88410bd25b1c1c0409d84ba22d445d8b7a81371fcc46782b5077a0f34436809b0256187caee835f1b32147ca8c85e9108257dcad99517013a1a24b638757070210448b48747047e093430e869106464d4423194cb28ba4f5c35b82b701f222ec2b8c8eb150d097663788b916e5084e42b86588137233c3f99519108220e4095861f11c209741b9841107f6147c2f585e92bee56cc43683cd077a0ad41af95170e021c1c2d6857b2bc2129c04d81c52a16084c27c96010ae24cc43f788908ae305d435b91690e8e1bcc10a94f50fa215c444588b91e4e365477f8f771eb239ac15c84128ae31eac2b848dd8852372a467c12b1197574c439461d84920934040435f8256106c1e48969070621041af861d0e52659a3b6ce8b1d7a1ccc7574725884204aca8c861f108217a42f5851f070255acb63876d016a4f243e787993056254a07ccb5116ca2d142098b3e813b04ac30f851f2a3217ac42084c90eda1fac3d387252d9a03e4aef832726b60a1c99f8907013a2412450c2b923cd224628f95e1094e41ec0e2425d8a3e04ac0e683810e52542cad587eb04b9222e7528ec51d163af473d884f0a4e2b842704571916a22ec75f8dbd1c2e352c73e8e8d0e160d6415c85272d2d13e632e86dd002e0662253c0f50ae1023628f84a7011a1d5c27c48718f561ebc562409b90825f5c41e883310721fac3d389052dae026c0e2482388f248523d3c7eb30550b2e0ae87a6812f0b2c04b83268a2f013428b8080903b098499c83808427084c58648098f220c923efc1e103b247723e6c1e103b245023d3c16102aa466a2fdc15702ca44fa2b8d6dd2dfd0fce35381cc875f1e2c3cd857085330a64930829724910a6614c829d248d075e1d780b683ab460c8f181d921f5018e03181eb03aa079c8714063806e074c0e890e88073002403181d103ae43ca004c00900c600e2004d0f722fa07cc8f44003a4ba1814001800907e505fe7788ccb1db23b8c774817f1c4915262d685490bf64ada2a4c5490a8a43423b9c7890f220c9a065c54b01951dc640387cd06a9032e2ff80cb198604dc6df476f856623d239dc8492f1918ee0b385868bfb0ae41fe911f0bfa18ea38cc4d70b09199642b85e10d0a5ed2236c17908d90f5638086fd061f05c407c851285c3178435e8664851b0afc12bc7110f921e92105c6c30d06211c08e820b04ae234450b8a25112a236c1a7876f114a65bc42582e1051a3a841d58eb285c322d4170937b1d690b861708e71075639d2170c7df0eb2411212bc6c3041622d408e85df0d06211ca4995770cc605d40bc87730ef6225450692df069e65bc98e825705c23a2212bc8b507aa0c3c1468e7704ae0b4a1eace0b1d46095c738430fa9ce437473c42e185c236b46d890dd1b6d0b8684682d3061e381a105c3d50e3222d421c843b0d86073c170820b0142384ca76908d02ea1fb440443d5908e1b0c450877106ae22d421c843b084e047434185f9039e0f5439d8a15141a273c9e394932aee05d43d38f071b2d1e9e3f2908d1c0a383c70387c1208a1aac52093ef0e8e34a425a980c8e77225446d87a687ab1a0c0508eb51c26423446d81753119082e31088470d8622843b88357116a10e421d8427023a17e40e7865f0e220b840508e791c26217c4dd87c7211a082c444907902265e5c146827910c61cec74442e188761b0c08e86830bbe0f543af82652cda20743dc94e3142a283449e93c70cc61e1443782e110be0cbcc5f8daa903b64a469d47a78f4e222c73a94331d6a173c1a093de9013202420a8d451a8e0eac6a048099c26382c1d58e0e8fdb1a0cc1b937329c51f163d187990da264ea3cac15b0c56196a3bbc8410c2d16963ca879f0b491d563cd87930b491d2e6598cbf0d7632d2397c0fb101614842ec4725828a1862391c5e102f254b4488894d32d607e2390c7eb2f4d018e0e980628ddf43e48ef81d922fd1ba62ee88572a811b8eb8f963c84c3098414546b3825a2a3c0e881d922011abe428884d109e3792076c0ed01011a9635290b101ca42b2352c0e101ba45221edc6d507b51a5e29593828d271354a5d469180960aa404046758bba601c4c8466d90b20a9232ec5c90b8602022d5c78f0f12011c02685aa8c9f0d6415c8a1c8c734a2c8b18605252d18b631687fb0ff24822316d1ed0fee47d228dc85d0a3621ba308c7910f1254ba300d4b51db1172e8c681d922050c7618e91e10f49170625a85db0c2d0b8e35382e28ac3173ca7442f78b960bdc699843f0c010bde2b082f71a8915862b08d870b82362431682f785ee3204225860085ef184417b84ef1b0d0bde30885c11b122adc45b8d450c1e0bdc1fd92cc85ef17046c488b71a8a18440e7860105ee111468f42f7956e183c30084270b820bdc6b586a70e0e17542eb845112c6179c49846119b0a17043088d888ac317046c484ef0ac1172e2e58d870b823624316c8b71a89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c39f428385061d749124b0d8d760472585c9fb10e521a670684311b3d050e4348142956722d475141438f4e050a2c5c4df0e161784a48858b157226e405c82b728262acc1964b07885a10dc6d94b05916e3832495c8b71b65183625c85af8fca1f0c1a0966d10261d1c2d6827c84cf2bcc7254061908e1edc44a8a13133a28544c089cf0bba149c25c8e4b1156547430685570b5e0a6c133865512560182580d25514192bfe45b8e0895f753ac6a54af98e8e392a579c74730712bc645b8e6e95d722dc7384ae791763a02314d291251a18a48dc4ac789be2b1a54fc757153e52ea572c8b91d492b8645d8e1695bf22ec7924ad98fd60a1c3a24ad591723852567c27532f52b2645a9558818f1fac0634ac790a656949c593609587634c88f4ac1ab92611a55ed30d069d2ae62959383328912f62f484bc956f212402c44e189be1382274c14309d12a861a4984717c209e43a38809154107ae41881ea956709e4c234aad896a16e2552c12d0c6d2a8e2ee95a0953f21e4b3049b58a5626d254bc85706b2515a54ac9990cf52a463f283412f050b3623f906e84c70b341b4826293331e3c3cb880c8ec75edcc83450f82ba0b2c8a54335ac1262ba08ac115133107ae41f883d0a1d037e06f9129238e07948ff40df83d644040f390f0810f037c04382db11d2252419a47618ec61d8404049c7a41a47640f389c6951f4abc8eb81e724152a2642f96088743043c1d081508f9b1f3486f4a83869201ba53bd12b239207649184351824a1da41a8493f94ee45820edc1db127e617253fc8ef094129ee42f970494ef4a1c2ff860322b529d68b5929c94d720cc30b4a6594c22992146c7f10519299e2f3861894cb0284a988d0c94c3028421b8a60874f63dc692428985120e9a530c43b194d2976164843f2e1125ee3dc897a94b30a1c1934a57887210ec6d340fd815e03f2529c2f7097234ea523d19d247618ac91f4a4586b60ef4ac2885f3145290e69f84011c110f7e1ef945693f70f344fd4a41953221ba51fc76b079621da51ec0f505d9172e29589b53199152e42f916687f31da42e542cfa22a07c48cf4117822e659416783f88a8b002c2a585451f31203e8ec982f2419075e07a81d683d707ac0f8918a83bf1f94a7a880e83b7077c0ed81d92251077e8e381df21e100ae0159230947706640044a39808e01342d1434b916e339a1a2c3450696020251bc4371b711bbe377847f09062f2a322c4270c8928d63c78797102528ce45b8cb094631f6442694dc945f22dc7484a2b88723852091c8470d0610ac091424390a2090a063c0c72b0128662148df093f70f2c04049f98eae59824f7c8b71d2d27ae08e8cc119921ec443349c391b64dc41a7497b8f620bda478ce4b05ed172e3af972d153114be73384371bfd133e2b9852f099d0c5e18b83110e89140e18683170f49139689189c323b2076489a44a5894a140c27241d3921252b201cc039221a465c0f291e4807300e487e81d9230d00e60e981d121d5002601c80090b960774478438388424d6a17ac38312f502b605682f4814b141405249e7884227ba49ad0e7221123f62198934807305d401c446d886e11b23cac87f30951dc615987708a0f141c3ca464f886a193a25dc6bf097517ee3c988fc82bb05742fd49e38ece09c24ecc7b31c7d275e3f298c089c31f6c27040a581c202924e9c88714a5274626089ea938f471c8ff81e92561270e0ee81e121e126ee8e891dd0e6a46a24cfd89d14a520263c4880886770cfc19d808084e309c4af2497d933e490a411c82312f91f7e45d8b5681f303e43fc87df222d15ee45d8b4481f315ec07c49a98a520d4a4d0c695126115ee2bd97b92361267e91d8583222525f64be92149337211c2e9497b92f646b2031c00b28be018c281908a933319c4bea499794b622ec54344ab895617da4c8c52d2e65248e41f883d124526169b48fa693071f3c183423b816208ec0e4400581b200124aac955231243fc0f891fc92ab260c4aa90ec930707ac0f291c292fb11ec23a921287071fec1c1497b8ff247524bcc8bb12eb3b947138dc90ba63baa4b7c7ef2eb9110e2218e991cf61a0475749699da63b1c76887331dad258e82887fb213524ee49d8ce726ce330a49dd33b198e4cec3418ccc8ddf1bbc49d81d303a2439249dd10503ca463a359d1af243647c22ccc93b0d661664547495583ce449a4a9c75d0101252e238848124bd25166d58e7b1a7638144a0c847281924fe8ce81f122251f7e3ef893f21e9023e04780b6875f15b40de83ae84c34ce4130837e8adb1e2c3cd856c859f0b3c01448fd8f3a59d20a6c83f107a23f2084c109029924fe0ee913692771acc8c54089a2a2491c8f892610112494a49cc78b0f3a0c2249bc7f5191210b464b49358872416a498d6df2dba0662492c7ef064d0f9e0bc83e692171eac3d48eb687272b8474542f9838a0be40e340e787260982071c0e301cd1c960ed81d9224d038e071872481cf1c9407380df2179075601197c6806f075401b45eb8bd6179cc4449078f22623a47ec11711f923c60f090e08b0343b42c091c280c700cc07288f0808b01040224037806e018c87b81f122f923c6285945e808b011402191a491db1784bda40138026126a475c81d0659026e353809a81db011c07648cfadba02da448d71d0fde) (q (ReplayFast.packedGroup 6 0x3e74803896308f2021a055c83703d6002c8328fdf1f1e032c8344035801a08fc127815f001e016c37e883110de0ad43888717035e06740d583bd04ee00d405586d72c7605320d5c1af12e5016e00681ab092e057c00584b50f2620f437b94cb05ae06840d9907d001e06dc11f800328ea118c5c1805b08d223f465841ab906221bc15a815f0f1600343ce883f0e221c5c0d981b7060e09dc1c0415fa8c200340af883102ff0c3c439415fa8c220c4439815f001a125407b883102e2290415984211b31057ea30883102be21ca027c04f0015057e0068493336a2abc57a837528ea05fc0d58aa70f16225c0de800b096a15b43c5889702be124400686fd0146081c2a2844301da55cc45c86d705ad06f600584b50ada1244051815f001612d42a2844301da16a445d87fb117a3b6a0d5c1b5001905fe0dc800c829722dc52d411f81e6233a076ced932623bea052c6c50d762eda031cfc5040a04047ef404f8bfe18247e840438436551a020c00b0e222e2c5eb84b9180900364188873001a20c43c9879d0e221c4c1e683cb10de59bc108950b28ba26ca006c831001a21ca019c00b096a67048308f8f1f5a029482e400d801a00cc0d387068067018c0de800d001612d41d7837702de20c4389871710de1c1415a83c9077a0484b2d81ad008620c4437879d107e0fdc49c849100161e4c388878b009e01040df8033035611ec0bf8237023e294c490902713da1fccb3888c101da100458489188067013c418886f0922002c01987130e2a4fa40a581c3135e1884b75847b203e3f64283901a8387002c01988d728be40dc80e8ff106163e120dfd0131fee3f7c0e8800b096a404cce08f8f11c63fda0dec00d037a1c1a0d6cfc1021106ae805828f201905fe23d800b006608dca2f891d135a518c818828f207d047e0058033046e517c48d8297206e3e2c825849d1fe90036a3080630356000c0bf8491001a06b43888717056a070c23d8237123624744d68973077a659c1e6896105a22ddc47a811f1fa23f342838fba823f23dc00584b52b8228a408f40038922002c83290611f1e000c7e241ab8356518201ac793107a1e7441f87110e261c5c1de958f2cb60c9c192902b006906ae38381ab037d0816005906524ba3f120dfc063107e1c4438b81bf2b1e0e020dfc79d00c620fc1fb870510620ef49fc8ffb037e1b7ca0795ad1249052e248800b0066052a021c205008505fe248800b203e40740bf8fbe829760cc0a5901e8923002c285850d213106fe3c9879d064a2d9c23141adad5a5ad2006c00b001a1a9480f901d02ff000c7c2414b801600cc46b9833206e4264801849d1f35028e00590a121363f4c0018f9c80c71c1c0df883110e6018c248886f056a1c1c382800b096a1e4c41e878b0c3606b435681c102fe1b7ca3a83cd0842409cb3880ed0bf60b5c0e7800b096a20c441b821b02ba248c1ca8a290146052c7da8fb71f46121e2858002872b2d2c45b8bf282ff1c1c0e086ad0d2a002c25a879b0f16630c0d6883d0c3620c4439806309221c1435b886f056a0fec3c983cd0842409cb3880ed02fe01241a2417f906220dc4c2892314d22a1c539811d14bd028e00584b5090d018e3838705106221cc43783fb001612d43c9879b0f3a1e2ca3a93f906ea0dcc7fd98c30d2a1ab421081c10822018c5b3832480c720f400584b50c3620c44378ffb10e61c4438987930f16204ca858af501461c1c33f87050d6e1d1c5c486d7281e5d74b1d842702ba018c5c780a102fe66a45c983951a152e4e5c98e4b023a3d6a5c9ce4119ca35b496b8f3480c7018c5c98e9880c7038c0058033096a1c4445e8a53052e018c7eb4b9399623a4469f92d71c112e3e00584b50e2622ec5c688bd0ff6120c80e4b8d9e6e3c2479f8f2d0e66339a5c4c7930f3a118c1924b83801641d47e496991ff12df6157837a96ef20c43c9886f2cf266725b7c20b1d05010e80f815b1fb1010602180411fb516a60058fe9211642642d48fce852f0a5c148902896d30d242314b678f261e7410e832696c3086cbbf41dfacc6077a2d4d5eb2b9616a2400c80119492416482861887370e6c23143a588c60e94c624505910e4d3a271c50509c650842dd464ba956192a470c7c1309d192e86a92ea8ad723842b5451b90ba1924325804d0a3605125afc8b71e6d2d6e2e386fc96b31e44a40425f8fc65cd4409425b84be096a2afc55f09510b2e420864c82bb057416542ff85e20bfc3d2450fa58e45e430292bc85970b2c287815b2275254e3ad895296ab52bc2464b5391ea193232dc5110cb52d3e94b862b237d15ae2b5861e958321042ed84df10a6268c9c48ac0969b0ae444093ae9693112c5504b479d1a137c75f402d8f7a00b24afc76512bd189e313862f237512be25784fe968717842ef8e8e96833a0c2d88e72967b2cf435f86bb1e252cf678c86c51e8d2cee59e8b3a936b17844da4b3d8d7e1aec7404b3bb19e3a0a2a3d0b723d6151c8f64b37a84a13fa371c4df0dc52cd645c8e7a966339ec45c8efa95bf2b7c7464ab3916e2aca2b9c5cf0f8215ca597ca991029162e35c887f0fb6162a595c7eb0e7d0ca63f5832896531f5458a4b21933a5fd258ec4b91c1d2c6ebac8eba962b213c35d94dc94b30b1c52c4b13a876516a587ce9911723d023aecb731172317a275c7e909d6) (ReplayFast.packedGroup 6 0x212c49487651cbe1bb46fc438f9c8a5e041c786b70d7a1b0495c8f2f09ba3c2a1c7d2d71ae206f61e4956e82bb55f40ae83470d561ab40df815d068e1ab40de86c303d506f60ae83470d5a1a9c33f82070bbe27544688a25037a0e3c76080a10abe342c3748705263a17242e18a530ad10e3e28581ea837b1ab4353834702ba081c4ea88d1144a22d405088b703d610ec9358407069e3a243828ebb0b92170c529415daafa0d1c35686ab037a1a54356815d0d6e1c141c78d0f092e1b0429acf2709bb1724207c5c30ec50e3e0ae86b70e0a0d1c35684112ac20d740d3837d07020ab40f583cd0d82197456f427b8b6222ac24686931ee1057635683470a6a05746878ec51c0610bc4ea89b7134614a433f84112ac20d740ba81a7031a06441be930704ca0ab49268f7104da380c2ef83cd154e3d6442b8137081e654426a80b929763ddc0078f270cba222a0aec1eb0cfe27544688a172a3e0fec56889bd122e26dc4d194310a5255841ae8175034e06441be930707661374132815d249a09ec7618f6f080603446c9427b8bbe22ec6de8b791d7209b49b18427154e3a9c42b81370d320e3cca881f90ca609e406b945f0e4209ec75f4aa790ba24bc4014535868e1a9c3568624868f55f41a3425584aa14d21a3c255154d0d0ea3d86d5155d095642e840b274e530c037818d10822e841a1834704aa21bc1e88b52955f17242e184f511de5c5a553c6950a6b102c9d394c300de06340c8883510822e841b48343068e00a443783d112e2101447a92b9096614d43794a898fb2537252cc5c72885294e42d8b0a89d31b7429a84e880b7177c02d94dc947b1f6458a47b38f661eec17b4a07940e26da515ccad1c0a64946d585d31ce128a670385b11c25281e42c881e93db1b6c382445382ea114a314c3ff3059189e3148627169d0a5e397829693b304dc6dd49d79a02135426f94bb1a0d270e42984e0933f10ec53b4419869a10624c2c2c90f49124e25d849292f31b243658e8092e722dc657432186420c724b1c14f3189258675386c71d19252e07790d8928705e499749398d86141635f8cda8007000c28247ff80061ffa400c00310010bfe00182fe925b000cb79492380062a2219ac003066924860018da29233000c51e48e380065822281c0030a05075e00181d691af000cb7048918006224204bc003012d0c76001831c85db000c17648638006218a460c0032ffd18f6001863c917b000c83d489d8006275a421c00327a520fe001986c907b000c9a6483780065fe2418c0032eb5200e0018de68227000c08947cd80065b6a3d2c00310051e7600195f08f37000cabf47938006281a31fc0030c7d1e2e00187a48ef3000c421476d88660d3a3b1c85d16151d563dc87b71aad1d4e45a8ca68e2f003c9c28be08e2b3a946dd8b431c2a04dc42b881f2f691c4e7888dcf1e02089c71647118f5614ac43f83ae8dd322e41218f228a171f5445c850a8d4b3aa44e18eaa8cc322dc1054607916a33922fdc8b51e6916d63e096468b5322e4757456d91763ac22b4c7d50fb23dca2afc4071a15122e26f9418852f122c43b42118f221e6440641eb84220a5c45a81ea8a8b0994983450d8566125a285d31d1b75044600186d510ba2e145bf8111011b023432644f99ece1af47ab449f8eda3a9224ed37132dd125e7ac86bd1ed1125667886bb19f1124e78686c919a512461ad83ac890f10cc5154479826e19848c443e190a60f82207cf591c061784a0d82e087c31b8c4dc43af90a61b8a1d0c27b0e710d2e7728dc90876117a185c7cd21b50b5e21792f885671b0cc7342a9855244440f081dd21dd0aa6a889240854310cc21d8dba852f342c65d88b71a1909861548260851f3b942d88f148507431c8ac927f2506121c940423799b616c46664213887210cc70442119a1e343445d8cbe840f2c3c102c8b7116a3a5a0f5c8b91979074e658834b19d107460018110838706f40dfcb31116e22d473c41bd8b6a39f20d6c8bb1cdd06ae3b185a282ff28e40e941698c1e127a020c6a30081057e1d0977c818f0cfc063414d86b2646209ec483129503b6049855e81971fac52c40ab8fd60a0a051c84913b1021eb31899e80c71b3c27c405b8ef2103a027c6ab07c101063e3892c806b10d410940338d0615a2007c6c70dd100360e282f9003e5efa005c40102d1000e006883d001612d483e883110de000c4a1804d009200cc37c8753001d00ce006823f0f1600d444b883d001612d483e883110de1d1c0018943009a011c02487130eaa15b4020813d00b6013c0cd81af27fe00cc4498570809f00d400584b50ada000c024804d001a20f483e8943008204f402d878b112e018c027889317e5016e006883d001612d483e8003036206d40278545170d00d6006883d001612d483e80031286013402486f70d56003e15080408007000c006883102fe21ba001c83110e620c4437800d155e1da415a800b096a016c2b6815f0f16227441b81eb0922093c0078d99006a24e41bb80030146224c02785451db500d6006883f0e221c5ccd0400f801a08fc127805b154e057c00786fd106221bc557876915ea0ad43a3800b096a15b43c5889d106e07ac41e879d0e221c4c38b8035060e09dc4b9819b28ea596c0d6864d1712503c05585b7010e110c2a280ed12d2181c4bc4087a0a2))) (q (ReplayFast.packedGroup 6 0xc0217ac8b51c51057e0a4815d889613720a4c15d02be0c64abc86ad0d2a37bc3558eeb0d4e3cdc7b2867f029263d49eb8f1b21961fbca6b85270b6245a4bae86f5068e0d9c43b97e32c760c4417a43678e8e1d5c55b8f5c868f33e47a486c71eca37bc42b8f63001e137c209971f13490c660ae957902be057418c80a10d2a1a9c79a86ab19ee19fc0a48f4726523ab421786292a8a394a18cc15f02ba0c6434a9329117632d218cc15d02be1aac0a49329110a1a54353867f10b24f5c11b90cb0fde5d74213828f0632387c76f8dc30c5239ca18cc67f063222ec6d943198b62149c42388bb1c1a50346a182bf13a201664378ea90e8e0162147cdd11d063c343148e2e846f22ec748415f82ba057cabc86a70d561ab411b8efb1e82342c050828f02923d52147c6bd026e27544db89a310b24f5c791800f32ae3dcc21394c9103e101c2e98e66846f1aac356867f06320a3c0a48cf1199a4f5c66d82370d72524c4dc8981131a22ac4eb848c851f1aac0a483190d2a1a9c35586ad0cfe4ca442c93d7051e37247728e7b1d9a10bc09b9827136e207c8658974851f4f5c1a38859110a27544dc89b71302432c3f7975d084e1c541478da71bae5d442d88d2511560afcbd68df6851f0d1c4ea89b91302177c1b38e4f051e3c54ba891e7115635e415b97ad1e9d0d9e4ea89b7134626e44c085df10ae04dc31b881f09aa5ed471b85b1001e22ac16994bb1cb90d1e35e86c11e290c6635386ab0d5a19fc6738ddf26523a642178ddf19ce21649eb81491e123cb4ca285e110ae04dc4db881f2f6a432c72141fb8822544a0afc15d063252f41b386a70d5655e405095250cfe4f5c1a3884702be3b2c7718ccb304e174c4db8e251346101c00794c91ded057e9eb88592196647435b86f513aa04744db89bd1346245c0af8ca707fe32ea0afc3fb108e028421e842f08f60ffc7268e35026e07ec915815f233110f670985d31d450d1e42c8f2b1db2339474b86bd294a04dc21789b7103e0d1c20394d686cf1a9c35586ad0cfe55e40a4836687b70fec2394367a7ae432c1b3884707b622ec51543db90b2647435b89d5023a26e445d89cf130238cc1ed85b7195e32dc55694ea87b72164c8e86b713aa26e44e789811c6622ec08e8847087a0f6c7058e9f08022b3c6a043db93aa26e44c683db091a1354a5d8e0f0ba636d221ec8bb023a10f47058f53044e36c221ec9d5117626e442383db0e2236dc4cd82d287b7381c1c7c5d31b590d9e42c991d0d6e1fbcbae842706ce0e3c7378e1b268636fa1c7c8bb168636bc7478e09294604dc42b82012f690d9e45d8cb0868f3cac7208ed90cca33921a1d4890a323c5ca4685ee86334ca40ae4149a7ae216436b94c90e0a0c64c8881492912009478b425592d2330a0dece2b1b9a1994780415d8d5a1a540ae81bd1eca3da42d486ad0d2a05740de86ab0d4e3cdc1a394db19f23bac7b48e5504aa288451189cf1bde0d6467c84392a9237bc428943131ea0e341d988770e8e50bc7ae87650836388c00981251251095621c8f650faa65bcaa48f48837b09540ae86951592057434a86a706863cd433f836728ea33dc7298847014250340de8d7e86cf057434a834319ee101c3494343916a09560ae86951ece33ec45d8eb104aa395c34a86a71e7251d46f8867f108e50346c1841d108e5034ab88d8284ab1a540ae8f6711763ac42058255087a1aa20aec6950d4e1aac356867f02ba0e3c1a18367037e07ac10385df090e0f6c733953b2a6d0f6e36189d511a228941a7850b11723af4b8895c71d6e1d1c28a4367868606fc1a1947506ce07ac36188b7116a2754050953d1c250d9e29a8a328687181c1a18e27208e3b6c66685df2a760d9c1ed8dc88687181c883947506850f6e4de9415263d0d0e29486990686399c0508d0b2a7a5fa21a1c5290d32177c3ea86e9192a32a4428843730e6537466d849506860f6c6838d0110921d2424b46e98f5a1f542948a570d862ca44ea94dd137223444108851109a26043c38da71bd237f415c83431a4a375c2d885b9115612d44fc8df68d33390c6ef8ce702f263b2303c6070d3222d46658e251db205e421c92e11aaa0efcab74699916a02846658e251db221443764607a8ea181c42386e9116a0284530885106b21a6402d46e98c0e1d4c36188b513aa028453088d12a7a28941a793fb05a5181e30385358a521b0c45a80a11c8205e4c75438fa8ea0e3a24bc5290972145413e86b70b5a4ae21c7c15d0d4e1aac356838f1dfe333c76e8dcb1dfa38a4376884b27f2667a1c7c15d0d2a1ab435386ab071e343c7a28e031cd6125c2318ec50dd21adc360850d0a6a1c12374cd0f1e8a39ac0bc97e9137a505421a952108f6343c7a28e6b2fd226f4a0a864f1b2a245c0bc843505ae478c7ac81d510ba5f341528f70892f380cbf489bd282a193c0de8d94871f057434a86ad0d4e19fc1c7862503d61edc29484971cd23b0c0bc83ff06a5125e57097e9137226044e78847117638cc6de8e171d721bb4a0688551a962b3c75f438fa20e0e3c6558ce9192e1a6442385df06b227544db953527f634221c7c38f014239a47a1954d0dd90e3e1c784970d331adc349d2b90abf106c1e480131c4621dc092897089bb106cab6449793aa26e44e789811c6604741fd83c900264fe47118877024a) (q (ReplayFast.packedGroup 6 0x37c46c189411cad00ae0ae80cd0f1a1a5435386ab0d5a19fc13e87050b8e175c2ea827b08c60d440b6830106ce00ac0f688fd0b6627aa015caf10a520d1c231802b03a60894704416d8baa175c2e3816d0ec633ca1a8d42d106105b60b683018ebe27ec43b427d819a1f940ae86a70d561ab433f86b70dea2a44016827b02da0c0442381ed11fa16cc08e827c83db211c0f6827d116e25120f6c22903d90c0633f8a910fca00b40b68301068f366c1098cb0860319fc578852915222bfc1128a3282db1d540b682971c52372c6ab8ccf1cfa10a496b4297823a66fc0a1427d991a31dc14f8c9a84f7106c966422582f24b5c333953d1a3107b62ef89d5116e2344512834f19720b4ca9d8db682db391474d8de1268633a20aec0cd0d2a1a9c355815d044a1c142e385d503da1f940b687c3082a560c1a0975f2b5a258a0b6c3a1059208a414b816d092609ea0f6c0cd044a1c142ea85c702ba1a5435386ab04520e8416487e50f1a19fc0b6827d084e07b43e1841506820c744b1976083db07b41808343916e1abc2ef98731d0e3a0451e8350860360240c38af084fb0b243f2878d2ac620d41b4886f1faa202c4028097280107b60f68cf304f905b63c6885d0bde0d0c0b688772e2e16343ff427d868e0c0442e827c83db3b747858ce90d8207b21d0c7bd0e565e8c42143678d861afc4b9422582ba033434a86a70d561adc37a82250fca2a44016822904f70a5c51788b70cfe32d47398eab1d5260541a786a514460fec4e7827b2ac10a5e33f8eed1e723ac46c18f5f0806547c50a95610822273c13dc1a70a8a5472112c0cd0452033437a8a910d6e0574355867f04f6177c14b8347044a54ac21388b706a336ac9858e6c844b211c2ef82c90d6e0334355867f0daa089421388b71b5632b47388e7704161f64aa883fb08a6117a1a3cd571cfa100c18cce630fd90a5e13d80cd0dea1f940168a910d6e057434a89d511a2289414b86f310ba54ac2138301116e0d3c6db8cb924d63a1a180c11d0f6e050c20182a505ed0a5e35b827b13aa23445128001019a1bd43f2802d152205743f986d5044a109c13e86af116e22941a78b631d661df4039427d93aa26f448b811d0f6e050c201847b190e35ec6938e6305ad050e4ea89b91302352c0a18eb884f7033437a87e5005a2a4435b815d0d2a1a9c355867f04f61bcc42e952b084e417c0f688b71b5e39fc42898730bb6200a0f6cf3d1ae23a6c42284031cc607b213dc0cd0dea1f940168a910d6e1a9c355867f0daa0894213905f030e057a112c2c90fca1e34ab1883506d60da443789091faa20041924187916e2d0c74a8abd2945057e4818f3c82bb2a0c06640138792004c711835110ed05260b485c70bae175414b8a7e828712e4c5a924c819b0524c8f80cc819f204468940cd82921a543568187019a3d9434a86ad1ed205742d440cd8602061c0a486a70d561ab433f80cd1ef23bec7a08e67019e057c760842d0286051c7aa41438bbe213c58a98730ad2050c791415fa9b6033e35686a7030e03347a085df0d563bec1808f79029219fc6ff852f10a261cc79180cf044a3d52067c5df10a261cc7918b150ad2216c275954b16150336a3a86ad02be0c040c3867f0d561a9c0a48695220e033459a80cf0bbe19fc35686ab0d4e052434a9107030e0c040af80cd28760c64356827b044b4eb4aa5840e819f19fc35686ab0d4e052434a9107030e0c040af8207019b39ac7628f451dfe380c58985df0a520d640668f270b6208947ac885d275a6444067895b137259fc88f81751b2a0d1c40c94591eee05f47b884b904fa1d1c5bf434792a24eb442e86d916fe21cc1d98513071a03bcbb740cf8b621f5c3d68ec513022734455854f1ee212d45bf87470ffa53ac1988d94819b380c36e954b0e0a16b42e180cf28b2215c7bb80cd1eb1033e3f880cf1cd6380c77f85291e8a177c76283591dfe1eb47a28b0b13f620bc42d88771eee1d1c385834712b627a488f88491b2a61547b843478fa61c2ca0989cd31fa1ce43fe8d9504f20cbcc624319917236ec9858e8a84f750ec5948ae4844b380c42b87ad0a52651435c89b90dc626044c6827b1eed061e34a8225068e3d9c5648347044a1a540a48f67030e1a9c79a867f088e0c620a3c6d9028e282a18cce53108e3d9c6f6829f0bc635fa0c3c69532c22b220a3c84110d6051c22d818706310d1e11281490d2a057445a856c844b51d41124319925e0a141d8417d8eae1f240be422582921a9c355867f02be0894180831913de4f74ac588b70f6e14a442888470bbe384c1ac843725f6016cc3997cb07b21aec74486511566033475d43199cd23d0c77e8e011d860ffc2ef88470f6e04742148359112a1adc97d800b142a1c1442a8d93130216b47ba944d096a12e44fc8f6e8603230c0a44225916a19fc35686ab0d4e1a540a4815f1186441c312999f117636f470b8359108e1eac0e783191d1a1f5c2d883470d6e1ae43828ea7322221745bf897110e61484289961d030203bc1b38175044a109c0058d4b08420c021b3c5290f5639441a98eb908022bea1a3c5df023a4cd4a4e840102cd0c661ac8529108e177c3d586dd2a961c142d685c316161d8c4fd884b10b63a9c43b8ebf0e8e1c2c3e9984113d25884c7e897f13e6504c15e85550ffa0e84b144301923e) (ReplayFast.packedGroup 6 0x485a1b3cb0916e6100454e428f851e09ec686434d907218621a5c5630ab61e2a1a3ce0d0802350a112c2250e950d0ec868e16864b2d6419343018fc6169a112c2251d621b2474e427b84f613e2147c27b051e33ba159cab31ead0a5e9ee8e00851f1b2435d8cf6850f10a4314427b8d861b247a3426190b2647212ac85f11ae4d82112c6c30d7a3a9a0f6c97912c10706679849319e612ec35d86c319a106f6a3a801281473ac408e8e7c8027033411480cd005607b40de8013019a00ac05196230d2a1a9c35586ad0cfe1c1435b86df03823cdc6ef8f2d1e12339c79f813710ae5664245994483831adc3f0867f10b2259c4e282ef10de109c1e68747153259e41128255093e55142ef81c11c9e37a44508d78838307040bc9577137a5054a4f8d251ac61c5c6c64255999a0a94680422599f237bc7a48f1b0e2e3d8a009c0cd04520334015801303db1bd4ba741bd819a00ac2268e10830f54fcb1d837c82831ef43b0880c802700ac06687050dbe1adc05187e12c461a5435386ab0d5a19fc42c8967138a004c177886f084e0ecc1e68747148259e40a08255030e07b40de8d6725ae551471d41bd8cfe061c0f6842710b255140de8dcd0e66376a0ded0cf136e268ca1885e110ae04dc1c6881f0c6e0d64c3181bc83db32c46718c7b1202337a0c3c97b1d223ccc7988d691e523c0c5f08845080658e20a0c97b10b221bc3a384270cfe05040c3954503da1c4c4338d2f25ae56346a041ed908e07042e992d71a2634541ff811c83830b4c3998e31054a38620c3c9eb2a8a16ca0a0c847084e19fc0a09545044a0a3c0c3815d326e391a0c3cdc31b3e37ac1ff8e4a82bb1c5c31482d2828332d46638cf518fe100c72540a38b8e27b2015c6ad0056061c0518d0f0d563bfc3538f450d2a3da4066801304523ddcc5d86ad1d8a1a9c7a286951ed2177c70186ab1dfe441c0e08e6b082255840ba81a72a264c1c1e583cd04ca1f944d9868d005a3dc2051c6ad0d2a00ac0c38f690d561a9c88380cd0cfe3bfc7a2822914b23c9c05189d5328a1adc0a08f588147004c76282291eee3d142ef8e031dfe26e44db8981133a070473581890822028c0ae8f70838326f4a0a89b706b2447ca9a8d95109257fc7b841878056033434a86a70d561ab433f81c1030e3cdc76d8ddf1d3214a421881ed19ce1a64361956102ea199c4688a25069e08a479f41ed80561ab435381871bbe070474c8695019a19fc79b8a5904523c2412195991e5a1b640a0d3ad16fe175c0a08a98830f070401580cd0d2a1aac3568261030e32546f78dc90d860a844ea88d1144a0d3c1148dfc830f1ab401581c104c209ec42880cd0fe61aac33f81ed0bbe61cc1148001050e171c175947b0e0a1adc14b8ccd030e3be4ab087d902ea0d2a14bd4dd0efa1f647b58c5100e50a1e49c8ecd15123c8213dc431087632f20f6c0cd04c2070401586950d561ab467c8eeb302a08a47b1827b082255840d39513260e0f2c1e6826513661c1435b81ed069e657c7ae427b9ec61f643858cf91d5e1e3488384631caa0d6413e8d8108ce0ae44ad9415244e289c78d931d0b8e51ec1594261838200ac06686950d5a19fc1308def14b2375c35f987711a228941148dfd069e109ca99943a84c309840e0802b019a1a5435586ad0cfe296446185df10a250ecc398ecd04523c843ec94dd0d6e50dc1a3870484c3070401580cd0d2a1aac356867f1dd6230c52c8f1b0fba1e3475784311caa08a47b1870b04c2256c511911f0aa20d3c6c08f490d6e108454881411139098629398ab1b021f0c21095ff057e521c7ae41c1802603320c3cccd2a76389a0b6c189306105262f8828702fd050e2018d3081fb1f941e2402b819a00acb368a910ed21dac2eb89b308422c2c4fd81252e0d033e95792a10c0a45ba064c34d313210740a484a1102a313c1e880fd153100ae066802b14b21a5435386ab038209ec06781431dba098406441438d56033c3aa827b019a1f940e0816d0056296434a82610e0a00b435b818702860a5c46e8e2884c308a43f2878d0bae17541808b0b13f620d443b8a99100a202c092826106fe025ccb38027058e14fc3ff41878eaa19fc35b86f50db200b40a182971c520da46e540cf84f607040b6802b019a1a5435386ab0cfe033c57881871b36382421b8dae830f08a452c83670e0a175c2ea8763030e22dc59d40cf819a1f9452c86ab0cfe08a41a18427019e1c142eb85d506022c2c4fd883510ee2a64405812504c20dfc19282c732cd033e21388470fca19fc35b86f50db200b44bd88b733064b8c4688a17076210dc06743b185a6382c2c58e06868708a452c834284f707040b686950d4e19fc13d8f391be23ac46c18e57108e0d64214800a84f71a54353867f04f50e86583886886d318a477343678d6e1b640c3434386ce1c142eb85d50ec60d0a1b3c6d9068509ee517827b16090d1e2eb85d50ec509ee423892b116e0a7c6a141c1819a00acc5c98e508960d240e083d102d2603c59740138836004a0aec72b02ba14742eb830082db230c015415f8806219a0a1c7551cfa050c08e415d805a1e64cac40c98e0a4eb435b80c902bd00ae066878d0d2a1a9c33f815d005609ec231816d04fb0d44548416d82da28bc42388b7044b32d46d98e0d281a350a0f6c3ab05d61bca0b6ccfb1e72)))) (q (q (ReplayFast.packedGroup 6 0x11c02693f10b2a628459f46658cca62848334665a94a2344512834f3142519a32cc6db1471168e02680470d6e168c32bc6b72e9e2f440158bb301fe1aec2f18bb68ca3137c5b24629974630b44ea8bf288831ad43508b8113aa2eda11ec047009208f42208189043d181e02580473129180602580470fca0cb2165c04d009220d416545f1809a012c5e88c590fd2556a2f7c4df18a5178e0238049047e643a2dac85b0f4d12461de8490807301340238049007116ce31592c08b4f1b2c3608f688b1b03d405b45819b620ffc6ce436186c21de22bfc7d70a4e16c42c34573910e14c43e7850330b115c634a86d3047e1c02237d22f033a4332104c1790bc20d6421a846f111e08222b1d239225a07648e641ef819a1bfa0f4c1ef03d246da2b0c6590e4a16022adc55b197610a4653455b885e10d4709454585a2616405a83110626431c0b3911c8a6b1edc4d444058c32187cb8184051411043608695088a5f2664be2437186e21de228ec16531d1146659d8eb10d723a9a285c5210d2113e627c8f310d0e3d7227cc6851e75133e17687bd2e8512ee15a88f489431a9ca68415f8f72057a129d195090246d2128c25304a2020224bc6872a3d119e2cc83ed22410eae42c84571f2500ae0158b7e844f22dc76d402b8ed6089c3b4861d2c460eaca3a802a87f33d141a78f3e82231b6408843ab844e1da442e80571615089e3b4876b0eb21d1c1d5962301e21e340248047003a005c0328067018a15f42bf86b70daa1b6429f823907f2089c37c86f50ffe61f415b836708ce0fbc342868717b90fbe2cc81db07de24c2233c87d170e2e045cd8b9517221a0cc3b87dd0e161ec434b422781e20eac3a3857d0afe031435b86d907f2588c11c804910ba013432688410bb61b543ac82270e0e19fc2338b8117362e444269873084e10ec5498ad688cf089c383867f01e2588c1d587470afa15fc06286b70472012442e804d0c9a176c3ac8467084e124ca5189b911a2273c512834f17ce50bc61c4493983a30845ee9971069d119e113870701e20eac3a3857d0afe031435b86d907f2012442e804d0c9a21040338065008e1da43b580372ac624c21fcca5f14d229cc28a8a78844f03c4b1183ab0e8e15f42bf80c50d6e08e437b987d049e089c45b836798822fcc6168515174508e65d48bf918661454623422796ba2d5c5a58515167d03c6078823f296d03c60ae823932521da43b580f1106621742e786ab296e067437e861d20e64fc437940f1847264a43b4876b0ebe03c405a94b70c3a012400d804d0c9a659c420933c81e31aac0ae823932521da43b585cf0f821c1c37e80f10c3a09240ce93f10de614c4a24869b07f105762e794df10b23e4c3f0992704725d3c3c687c127ae26c4b119939092664a43b4876b0e8e173c2da94a90dee187422681af084e15c405a81b508e6140c18680ed0ad6119c1b3815d15c62bbc3998a5082bb05746048a6d17ae089c58c436797ba2ac45ab8403127d057624b893f0d0616dc0ae8366892f29a43998be688cf2d1456e8bb716222ebc5d98683050d08e624999290ed21dac3af87470b9e16d43e094a9092e1a8c2b097c90ae62384aef86fd045628d435b832f04722164c9c8f932c460bbc226890f084e15c41d9812b2a32083c0e585db299e0fec2108467177a2b745db8b111766298c38488450069119e25084bb0fb6214c2338be109be2ba4a7e8a5089772aec5b28a7d1842619416944a197fe29b45a88b1930ca2aaa233c85517c2137c4ee89df134e234c31b8485026e296a11cc5cf092e1a8c37e88e10f825f242b082390afa08fc37942398b9e125c35186fd11c2573c3e097c90ac264a43b4876b0472119c42e86f2892f64a43af84968927124cc9487690ed61874a5b4493892664a43b4875f0b9e1f049f894b70d561bf426788e10afa08fcabc86f2892f1aac32b4493a96e06bc0da956889170b4c71d8e3d193e1ccc715447f8c1e62da1afc35f087610d470b446f90ae23b2235c6db05b10c762e386db0e050b66009870085171b440ea86d705b1096e1a082bf110a20c442c971d12ce5d3c3f08813063a163c492828b004e008412d80b50a7d119e9af86f90dc22032229cb2311ad11463ce8150888f2174401443d90ba2302207d37911550f161ff8c0310ce26f43ba94152811051e11f814685e705e42ef86c32a59061eab3860081930324c8d8ee481932e2c07e8ee7087a387406483ff080239c46a8824f030e3b8c3f083c4819303f477393d71d9210f470e80c9198a2e2c3f7957924ca370476f835902f20bcc2078ed0887b03f48658ee6830f22ec73880fd26523b9a07ec18715d6093c0368b8b087a387445a8ee3116e39c43078dc110a2227c0648cc501fa3b24c788edf08a21bb476840fd887a38745c588b51dc622dc738860f019237044288cc50e9a287c4ab80fd2a4e354221ecaeb116a3b8c5c5843f0c1e06f40b4870688334784421440f81360b8c77140c9b23e3b9c57580c932c23872064d91f1dce061ca6d991f1dce103c36e8ec90fba1adc11f8b8b1b82214421b88a5143e255ccb480c91aa1103e11f8b8b037a1c020c3c8b51dc5043e0a8810f030d101e0c586e4876310e43618a3086ff1c2c4298aa317c10c1e5ac830686d30f2420c413d827a0da4235846f24250da609e922108fe) (q (ReplayFast.packedGroup 6 0x137c3ed84fb0cc5036e353804d00960074034806b292a0caca58864b0f1215dcb81401b82ba08e400d80da884b1b4c2f142cb908e026c5a540db81b6027403280690d5a534c1aa809d0096011c3b9949481b70194025804700d2036c62f927b292a10943c4879106aa0c9a06dcb6b116e319a00dc23902ba036c63385ed0036112c540401b884e093cc8d8c5f0032005c00d801d08f2283c36587dd294e2fb416588a5143e4e8cc148441184d0b2e0258049109621444278af7181a0efc16583ac88f3093cc8d8c5f08f2529c5f6447994721b54606884f0d9e309c02680470b4a006400e85f90bee248c57b86ed32ea2cb2179c44515ed036e11c84dd0b2a093cc8d94a7116a2fcc3ea8047009216d462982f30ac2036c33242f3849e646c213843f088a164c59984790d6e0d6498e8a21143e268c1798c2d0d9e1b345e6800f18251656127991b294e31bc5fc85b518b2165421f844516722c0c42a86ed088230ca332cbcd0b62537c5d14659966629ec23c45958b2a036c5e84595849e011c02485610b62537c5d444dd8472093cc8d859509b9195e033806500d201ac2bd8a8a8b2b112c249857b916a2a1a249c06700ca01a4035844b1515036e026804701b65cca11cc15d047111e69918afc847319641b381ab10c2006400b801b003a128411c8b11141e2f045d987d3323e298cc8d8bcd0f5611e4127857a88f3218432c8bc110a61c2c38287070d6e1b4435586a7176e2e045d785e102f25fa442397bd023a0f5cbf04461968a298c2508bb310c22f044298b1115ba4d441308359026e499435b8723176d08e64b7823908f211845404479894208e423c991f0926093cc8d89968927218453e84df0e0a1c1c35b86d10cfe1aac539994516aa297a23cd91f14d908e625088610472124c604423986ce535c36886b7094206ac24981cf002e00640cc886100920b4c61081790a561784b2789b7137a268c48b84790471164e0e7806700ca011c024806900d61c0c4d080088a6f30345a888bb1825128602680490dae1922249c96f092630342268b511176646c609449390b225bc22687ef24ca646c24994ff0e65124e61387df18590d9e22b80db0c2220fa11cc8612af22bba0d5c42712dd05760ae82390356259c02680470b262f4406d86110c0e210c5a2842d162106ae0ae8967047205740d58047009a164c5e841ab8cae08e4026804706ce16543f18a390d6e00b445b804d02d61a4402399070a6e06ac3a384a109261b5433244a1809a05ac45b857d0cca12845ab465784720574026804709de1a621b3cbd10cae0d9a34ccbcd0b27036cc83423982ba012411c85930d3213bc9b08afc8d3313bc5b986970fca2a4406d8611108620345628b330e8e447c4ad941317c2190234bc04d02d6314a320c02b182518065b9842d16650c96033806500d201ac5458a5b01b61844421842d14a908e60ae89670472180431083248c03259c43d806700ca0134034806b0c0e419c0b594670e161f6c3208a8b01e208fc5d4841f0f6e062c3008c328c83259c303804d02d6519c3ed870b20ce21ec45b8a5b01e208fc20f8b3f03161edc5ab86018d0a2ae415b8600847305744b38239064b181c141c02b20cd08e60e7815d12ce15e4026801d008e012403586210d8e05ac303946709be08e456691c1224a1bcc0ec81e501e21a54afb8aa923f61364265819b033e067444982828473012c023823916f610bc2158b03265a2ce211cc04b008e22dc21c843b16124cb4569415d847205743f080f124ea005c00e85790a7e22140258047064a0c344008b988a931a144a14239847205742138641116e164c01580f10fba01340b5806700ca0074034806b16ca2cfc5a885270d8a615c26f8a23143e26349d18585294a2d5cafb86951522132c46785488c8301340b5823902ba019c032801d00d201ac62c859316f603c40158ba9182e137c3f28a91005a2b2c4678c47099a100c4229941186657dc34a8bf90a9212e495a45a3809a05ac629870b01e200ac5d18c130c82288cc2b4239847201340b5815d084e019c032801d00d201ac2778c5318de1f6c078802b1746304c29384df0d8a615c5118a1f131a4e8c2c287e5152200b446784cd0a921a9c34a8628847305742bc87e1005a168c11c8c408b471f840ae85790472168c8658b328b4715e43f0844d047221642488afd009a05ac62987db16e61c242d18a91061a2b1415c87b5223e256c3ca98ab185a24845d144918096012424845a38fc2012c023832484731efc409878d002e0074a54987d0d4214fc281415d8472109c2d1836717a21f84016801d00d605745c08697099a1a4a34bc7e1005a2ef442c8baf24ea0a945db448f8972013402586830a2a4adc39a925686cf01340b58bc1069e287c9d18367179a22dc5a280f10056093c5c08bb3294a2edc220c6950e0d0d9e195987d08822eba11cc04d02d6168c213801d008e01ac0d58a3927e2641c3a3875f0a4a1e8c29b84cd09de196401586dd047231bc6168c5306ce304c543834f0d4e287c30f87770e0e4e8c0cd81b107ee593c0bc8b328473168c023804d03561d1c3af99070a6e196400e806b27e2133424782390d271a9c278c12b0c3d123e01585a3008e01342ca81ab0e8e1d7c3f184f1320e14dc32c816b084e22dc348866516ae124c24794a68d23) (ReplayFast.packedGroup 6 0x2794ba68bb2814f00f40268049014e2c4458c8a4708e2615a053c03d009a012421688b7255a471c95188b90c56035a042c063000a1adc0ba803d003616b40268a5b0dba062c0c486d9168a2d5c5848b510fba5d34295845f137210dc4c68ad30b0a4b443284063800a006c37c803d113e02140ca81cf008e0124002866f03b6013423192d10ce6221c00d8067003201a43668063014e22e445b80d5148e035e60684ef01150356023804903b611ec241912122320194034830d0a061e9417d8354814f0134023804916ca2d445a28a4709be44bc0ec91ce810b073c002806700ca011c024806900d624c404281db07da029cc8d80c1807a227c00d809d16d6171c01586f2814f011c02481db08ce00f4026804908f622e445b8a4724f6022e609802b18bd021637a801a800b011c0248005010a13940d38049008e139401e804d0c920aa404586c9061600f4364801d008e012403586ad0d561a9c1ca84cb0c0a158a045c049008e139401e889f0d5a419c6094085800a00f40268049033e06843248085007a227c833889b1825021602680490d924764962862b259100160ba803d009a0124002822b033e066c0d0808b010a080c52d864914da035c53988b715da2a1a042c04d008e0124237916d2562471c9519129010a035408081550c5e160cad180c0811700140cf803d047e296c218842d14a253b452a4005807a227c032804b008e01a40458a5b000a109c218842d064a294452a832307e20d52002c08b14b600f444f806700ca01340258047009201a4035810514e6065434a822f08c60e1496880a714fa22dc92d91d9226a4b149218735150e055c00292cb24e21dc444b422f809a011c02492b1238e4a8c894862f0b0629b497b8a62820b022c0ba804d0092035c3248a6c81af00f400d884f0bc2117cc3987d514c6171c540408b82ea00f400d804d00925e6c0c58189084e022c58f86491632213c2f0845f30e61f5458885c71659022ebcd818b02ea1c043568427007a227c00d804d00920414324808b109e22bc2f0845f30e60d643ea80d728ea171c14b8afc820b04145ab415d8926006a083c03d16ae527c55894d3020b22dc61640d79fc22f32045d063182500f601e836701164ca4c8d80d7084204144328490820b0194034835510c2012c0238105020e314c62f8afd16662b1404d8429223e2fcc4ac991f297a0c8c4d189970a6e4f5c0078460820f0194034835510c2012c02388bb18962bdc5968abf08521ee415c911f12b61fbcc8f832327ae49942308795184d04164308b7316ca2dac5848ad310f6041a06bc08b26522184abc810510f6035c5b28b6b16122b4c083c2cb01360d645a593d7094221644378b4516a21d1c1bf41058036646c045957910c201940358c5318be2bf404d8bf327ae128442c886f0bb22f3460987470d561c5c9988a8681af646c994808b2af2647ca5e88bb0032005c0248af7165a2a0460683ff01ae04dc0cc8c2702f2460206bc04d009219f436886270a6d022ec8f92750116006c2e785c7110a006400b801d0a7e06644c2804b008e115c191408bac46006c2e7888500ce005c42c89c524ea5d3c37c86f50116072444e858c8117007400d96770032583c439886f0bee0db4496403db236006c08285cf18ce027401e9549182d00f600d81050b9e319c63788bb013a16fc5e8808b06562fe426e806700ca01a403585b518b200f43418c330da62a2c30987171606217c248403d89be214c00d86f50d6e29242d6806700ca0134025803d008e0124034806b148e4b0c89791cf24b2194c32a80d703b208bc54582950da613842958c32820b006c04586f518de13741958bf900ce019400e806900d6132c5d48687020a057454586dd020d05762ee8ba90f6e1a1c37a86b70b5a019c0328019008e0124034806b039e076c2cc8175020e15e42e386cf0b2e163c03185f118ce30cc1f7888908ce1c2c3e9848f266a1e2c3218c4705aa1f24565410797520194026806b17a217640b5872b18b2311c26f84b9256d04161958bf918de2ea4343801b01161bd426e806700ca006400b8047009201a40358c170d9a1b5436c85d915160a0c2cc8a830331022e0268049020a0cac5fc84dd0ac231bc04585771865022e1958bf909ba057400d806700ca01a4035808b0af216fc2f881070d7a11e2083cba90a52319c3e9870b06562fe434187ab0bba211c43d84dd003616b408e89d504724cd44dc89f507ae0b5459c84091595022e341815d18ce1eac423887b1492006c2d68065009a012c01e8047009201ac5e885d90fae14ac35c8c030d5652744dc897d0882496c8ec92c5214e27d40ab80d7046218c426d808b04b2246c08388c482bb006c2bb815d186515de033806500d201ac34a85e308822a2a2b0cc6f0036019c032804d008e0124034806b013a19246338c170b9e05745d48c330d0e1a542f184e5151513761958bf90036019c032804d00d201ac127823f0df21bec54580c5182e124c637809d18ce171c2e7816b17a22ea462c86c70d0e29c2249c06500d661f444b94a90b56176223cca8b09265e6a220c04700921394449841b12690cae00d857d182e57dc61980db18de057404d8c668473178443f806500d62ea42ec94a50af226dcbf385f082bb17842d6804d0b8e173c0b58bd11752316435c852b0d0a))) (q (ReplayFast.packedGroup 6 0x14127803d0096011c024801d00c6181c1918037184e2cb419e817508722afc53b89f70d9e5054513806880c7007400c803d00c6213c0268005049e109c2228065165a2bdc09b83590b6a312c1a78a21143e50c44ab838d32d20eccab78abe80d300f4031804d069e615c2da8bc0803b018c002803d003601a42e38607084e112c00e853914c501a600c801715021094613401d8032001401e844b088a2a0452a8a51013a65a45264019807a1f5400b991b000a22d46168425150e02145109431003a0cf44388018803b646c0028017185a5014599803d084a2a1c21c8063109e012c0238323088a2bf409b8359071a0ecc5934019807a1f5445a991b002e30b42128a87010a288c4e68005003616b419786130ff9005e01e806332360134002824f10fa012c0238019003a005c225979b06461b7419e8871116a01ac5998bcd158a16d415c963d18a5005e00c8017007a646c2bd401d8032005cc8d8005007a227c11e86568033005c0028047003208f452e8a808033018c2f0991b009a0014127803d0096011c00c844b2f36181c191841f0dba317c596833d02ea2f1c55f852b08020ae49a2843729b62bda00cc01700c6178401e884f3236006c5438a810b8e173c01c8a6314be1a14c3940178cbe018c002824f007a006400b80470092073c034801d00ce0664596803708da0bca033c1cf009a0014127803d008e012420594ed087e019c4cf8af6803b073c002824f003a00f444f801b0032005c02380490b8e29743798a3a80d3018cc8d804d000a00f43ea806900d6021450f93a32c9e05d40bc87cb16650216c8d85b518a6018c0268005007a01241a78a6f08721962035d91b003614ac2948bcd0b7e2e8a034c8b50079019e00e8005007a227c00d804b008e501421f82c90de6165c1964063803a646c609803d00c60196002841b25a9018e45a8c0c809b001400e803d00361adc02686bb018a171c2d58c0d046a22d4609404d8d6e001401e801b009a1b143648063176e171c2d58c27046a22d461640638d6e0074002803d0036178c06a85c70b562a0411a857a809b1adc002824f003a011c0248bff0d2a178c06a8a6d0b56139411a80a6807300142138606803b552400240098d625462002c005007a002445b991b0c820212004c005007a227cc8d808505062dca002c005007a006c03280090df2007401c84df00c62d94c8d804d02d60212031c065000a006c00486f9003a00e426f803d116e646c34b8084803b006c00486f9007a0194362801d000a011c024806700c622dc369821f084e615c50f93a3323602142e7862880cf006c00486f9007a019436287dd109e0074002804700922d2c52d85dd0da6087c5ab842729ba61cc59f868329522dca004c005008e01240338221001201a2033c23f00ce01a60318a5a80cf00f403286c500361bec00e800500ce011c0248069101e01ac1ca80850b7a022c2ff91d722660794905408b808e0124901912d03ca4732035c01b0df6124a032c03d003601940358b45116e2f34356849280d70194002803d0036171c04586fb0d5a01aa045c06502ba006c2e3803d010b1d7404588b516d501ae0238049044200240a5875c80cb1884032803d003601ac2e386dd32361d7445b80c080d700f45a288b732362f32032c005007a006c34a981b168a035406b8a6300ca1be401c88b9116e2f1c277808480cb001434a981b01ae298c00e8baf00360194023804900d6594c40785d917021a1cc3e8bcc81af011c024823f3009035601e86b70bc603fa042c04d005605ac0828c12803b006c04285cf0d4e04ac00e806b2ba6187c8b384cc8117022c01e408581b600f404580db01090296c3e81b927e9027615f83410fca5172042c09d16d5001600d808532362dcc00280d516d6173c59f868501490356c8d809d807a227c04e40a58d0e2d5cafb8b4a810b001433f808502ba0292062c6bb0d7e2eca052c085009a012405280d70c92304a053c03d003616fc05380fd01aa1a1c0628bff26262f5a06ac0d5007903f634280d5818a03f2053c0c51825029601e801b014e02940c4819502ea00f445b8621113e07045438c2d179a10cc08340a5807a213c310808502ea02942f180d501fe035c543860116662f343a68a1f12ae527c562842102aa00f45438b33109e2f343a68a23131a1f7431080ff113e006c2d6804d08c615cc9688ba3020a58ca0aac04d00924a948e4862b255d035604280a5009a011c2d5972f106d029601e81750036029c05281a6810b05d401e86b7010a1b740c581890db2055406a81a7834e10b445b8c2d020e2f320d3c8b71665055604282150c225252083c9b530ad04069d1964e810b05d40318085110e19cc0ca86cd0d9e646c00d803d01aa04042e7808a820b17bc5e64101807a213c219801b00ca01ac2ec80d716662f343a68a1f12ae527c4188ac481af22dc01e40d5916e304a042c01b007a227cc8d80850de6029e2e3808b917222dc62f4085b23600f431088b9116e022a031c0d50079001601e800500c6021405386d301ab22e445b8a8109de2a1a053c085000a006c37a806302ea00f40538a730dba062436c8bb7163e2ffc2168539020d029e0428063007a019c032806900d6029c49888b725fa2a1a053c0850036001437a86f902ea00f436e821503121b640538a1f2746) (q (ReplayFast.packedGroup 6 0x91416241658d02103cc3b4157adf205940ab93e6817f1f1c05f43d5819a1c1a1e0c5f500510e565708e6a86db0774383428b847e0b1213ac6bd32a9095e36a9634828b1144a9f95d28227176c2239524817f14b44314097a652646c08989c5017e025c70499531c85025e2a08113028a1fbcabc932910b221cc5cc82b52996060493286db0eae27143b2826b01ee025c39384f0812f1fbc442809704ae1e2c163812b047903de07b97990e0d095e254853f0962185a04bc7ef110a00847ea8096828b1fbca6586db24ca216444282bf04ae1f2420694eb04ea09ac0769672817f4ca43f792652af22164b8e94bd3236044c4e2836d29961b6c35b88850a8217e434085df13aa26dc4d18395108e0474c2a83fb10b25c74abc8885297a11443f794cb030249948b486db265234bc2db828b05a65f9c1ab80bf022a0f04126886f0eca05121e0d7d90b310a2e42c971d2af22214a5e84510fde532c0c088ad01561c84a5d8b17063e0a2c0ee8598872b21647278ca91c6e369c007937b05a50db67068e5311763952089d5790fde532c08981818dee004a089c7ef29961b6ca5e92650d6e2164b8e95790a8221bc3a38113162e0b4c0c083b9091506060c085151c92328c6d087171c6106066cf8e47072a3282089c11305de216443782b503b9044e2a0957910b25c743f79265297a532c36d83b9110a1c1c43782ef0a420ad408983750302071408a825b86da1de20c0c521110a060407a880504b60bb2089c3c13112044c0e343c180721f3407a811503910ee609583ab8c321a2430f439f84d601f411843958e2e38ba1b0c6b90d7a32721a2d77f1192186219dc6ab013a5124c2784c501620072160c2c123250c9636a8646861f55dc3338529005d0bcebe981c8844f0d6cbbf88d7073e0df20d6c3b904de001a0bec86b11c501b642d817c805f0cec017806d0359061e0de870680db0c9401788b526463b6a017c2271cde061c1138e6f1db20c3c76b802b1da201b470d802f22623b746df87d9068a330c5378a23282610fc0b482f2868b089c737806d32c2386a036c2271cde3b640c781bd00563b441878ed700da330c22794db31f63b746df8ec7086e615c5119413169101b61138e6f00da0c969948edc80db3b641138e6f031e0c940368dbe864b0c3c76b8ed900563b443648439069e287c4ab8a212862214c1138e6f031e3b6c1ac81372a4e0e346a783b32add089e1928edb116e3b7411392751db10c9611381031db1089e76c8325044e0eac76e4227864a3b64b218226864b386c1928edd116e0ceec8d8eda864b3b6419284ef1db50c9600a830f1dae0c94768870b1db20ffcc8f9579198636fc01a8845138a3b52192c02b1db10c3e1148ed8861b063c383427388b608fc2e386dd01325e2c9e78185052d08de3b382730e59005600a830d0675005600a8f35061e08dc79b430d861e3cdc2fd8015861a0d1400a8f39061e2d7a00ac3251ad20c3c79b830d002a0d1620d8e90864b0c9479c832baaf2096e3e1966d0ed61d6412d4325861e3cdc186841d145d0c3e211830d861a3cdc187889a861b0cac748830d06c235a41a28015802a55e46ec4015864a38f415c8881223e256c4ac9431005603c47948ed3072a3cc438488b71e72647c9eb8ce11e06220c91382790fb600521cac9c506890d861b0830d0f860cac74888b71e724f5c3f0991f2b060d0415f95ad143662b4c62436186563a4445b8360861b0cac1864361aaf23ce2195c32b06774ca479c4015802a3cca195d32307920cec79b430f861e3a4435693291e723cdc0de818f0bf50c3e1878f39116e3cdc45c832a861f0d840de86f72e9e0c3a1b3c2bf01150d863568f36868b22dc79c433b859617ea195d3f51e690c961958e91064a4c8c79b88b51e6a063c5414325864a11cc79c432ba1963ce497e8b5e864b105c79b840b1d2222dc79c88bb08ae259c79a430f91763cd2186c2371e690c2e20894ec85f7216c43742f38692628440a844910110b8e37b81bc800b00141b041ef800a07ba16cc00508090b2e002847e858b001416c4251800a09420a3c005028d0aa6002846a852f00142744141800a050214ac0050abd033600280cc8027001400941bd800a06f2141c0050ec509ae0028b0a84b30014187423d800a241211cc00512a508d6002949a84630014520422f800a27ea110c0050689045e0028116843f001419d4087800a021a101c0052f210776002861c83b300141ea41a7800a12220ccc0050cb905a60028168831f00143074189800a0b8a02ac00500a905ae00288b2828b00140a2415d800a09aa027c005009d0556002851282a700140a9414b800a2a62083c00515090416002853281ff001497740fd800a1a72020c00500810266002809881b700144f340d7800a130206ac005097d031600289d28183001452740a7800a292a04ec0051401022e00289d0810b00143054081800a276a035c005139501a600289b280cf00141624065800a063a031c00512e101360028932809700149f64049800a24a2023c005078100f6002890c807300149ae4037800a23ca014c0050051007600280808037001447740198b7e1bca00bc1dd2215001600d803d32360064002801718be2ccc2e3809d00722f3456282b90b45001600c8005008e08f452e80671501005e00c8017009a) (ReplayFast.packedGroup 6 0x6840dc8301062a60e41fa85b703a618e41128937060501960228171049a052cb8185c7102a0ac428b907d007a139c27587e30422398402a93d705d608fc052818f000200e4078802b16b61adc2cf81d301d6017c213832d00ca039e073935b267d03ae6678cbf190e33ec68784030239017e02f849301d622dc6838a3d19f103ae65a8a3d1971019619680e726b6045c1de85b7267a074c062893700ca0d8c66740c5996a32f408e8cac80cb22dc49b83631999017e65988b719e10006000804580ca061a000c16f0366015c0a5886f02de06cc02b814b2e0606c411f80a50312066c07881af005604240c780390fe620d442f885b10b23754000839b08fe2054ca48999042200f433d85012c160ddc37980c50af203ac2db80df0b3e0c4c022852309a2128c098817d03ae038409785bb00be26544c989ad206e05cc16e829b26ca483a0b9c40b0cb64942097c17d03ae0384097817324a104c685a91cf23a6476c8d380e10e6a138a097c17d03ae0b7407083a728ee04c4097858083af43340f390b882fb481c0f392a882e7056ca3b85b32df503ae925929325324a548de90c901c216ec14d8416818b1f0c1844039800600e407594a6807300e406280030cfe175c2ea880b046a129a075c0c50072000c33f803d02e204ac14b403982e6123c01c80c502e6063c00182290cfe21bc5cc9985106a217cae9819b047e06c41fb839b03bd00e6062817302e2000c33f80f101d6052c118881514d617542e38039099a08fcbc94173818a000c33f80f10e0e1c042eb85d500720eac0b78153046223eccc28a6b099a008c3f293d9064e0874b7b40398f7a459cb5f80392ba50316001867f10e621dcae9876b018a049c03440c5800621dc3b4848b294d000e11480c510ee12a4062867f30fa00ac1e780031e5a3cfc078802f0b5a171c784852702e63d1436294bf138505ce2e380c500060f3c33f987d0056216493a9939297e2e32062c065079e031433f987d000600ac0b98f4510b24f5cc9c94ff171905ce07883cf005e031400a85290cfe61f401580031e5a1aec44f80fb1d320ef46ef843107f2287c9d1964f02ea255c5118f3f0fb21c2c5488d6f0f76447c02897471c8503161de8003079e19fcc3e92751e8a11e47848f3f0fb200ac79684df018a03ec74c8ddf0aa2288ca098a030e8e064a062c0f1079e00bc293867f30fa00ac79686c501f63a642d685d70baa1614023898d1bbe288c2a8400380060314032c5d50bae08ba001c67f079e03c40178685002a11e40628065164e000a032c0f10e5e21da001c87700560f3c078802f0d0a005493a867f08f205cc06285ad06da175424594750fca5b8c22484fd0f1a201403287a30a7a2824162800330065bdc1a881d7038a05f4163436d9d3639fc7478e950a4e1b144e140c58cfe03143b4876b06d90b1e37788b719d1031643b867f28ea1222032c8050fca1ffc22380c5058e0192254c7690ed607740c341738e8e60e4a5f867f0e8e05cc244c3cf01e200bc3428015032720541588211133211e43f28707047e5c0c33d820f0326067c0cd881d280105ce2ea85d70e8e05ca23cc6cf16b50f3e09e867f069203ec59342f18e121c2c77740fb879e03ea09ed4750cfe04f437e85d50bae1c04124814b02e708bc43b413d87a217e433f987d01e200ac09e85c727ae1b3c36e81871522110c115824900ae052c43b8815007a13ac23c85f91276110c855943d02e61a0427c82f11e9237bc6c088490fb21774c0996251cc639520b9c0c91dd6372477c846d0fb2389c7319624827b17e433f813d02e6015c250802b0de608a402b87e5079661341e6846300d2052c244818704225c2c0cd819f11d505ce43b87690ed6077401580f10bf204f433f87070bae21dc40284a924ea1dac03487e50f1a0d4448c812502e64efc0e2435186a2620c23144b1997a1a1c65644a98de6128642c839e827b19fcc3e80f10da608fc221870700ae175411788770e5e052c09e821b024a05ca249cccd116e32b2245c48b10ed124643b848f8ed2122e3b581dc8913061c0b88489106621b454a448980ae08c21e8c75f10ee1f9401640fb87a201a4186402dadc600b407d847f8baa08ba23cc8b73091089e113810e88e711cc23c86c30d9235ca23ccd830d7a35ea239cc8718fe1aec63e44718bc21712237d22d232a18ac914446b847e1b641f744678df60332230c7452eae1d0222bccb51b6604dc74e444f9c2628dc7614449ac26614c40a44478be612ca0aac7b70a52152207ac0f502a911061ac800a8677220454b42d98f8e0cea14bc07905b1026604c8296887f081c31242a987a62c4a0ffc79103fd020e04182a882db08fc0b6442d849e3662030c68700c110969d9889088470d342b5441f90662b02043c887010d084eb64821286070c0c941441d8eca21da0f4c1e9237e47e40f3928483d307a48fb81f523010e4642b8390882f5cec4ca440f8c7e5b02199c47b23790a4614883328817468c928862b249d102659d8e8c821351d408444058af214620bed77f02fa54fa1f7c0cd0e010bc617880150d0e3d8a178c6810d0a3cfa094c7f3025107fe3cc82f105d904360ff810c86bf1fd41af43eda2de45140f391408607585c93f426f8faa1f5c793421f843e0afc3e78983060602cc137801c86730ce44a3946c848b))))) (q (q (q (ReplayFast.packedGroup 6 0x386288857902c20d4435e865b135626bc47b89770b76038417490b686a347cc1a2c179299e037a189c1eb0386045c360926f23e616c40bc956101bd033618994d70dee0332189c2e32e9d0c2610480a0827704ec02941bb8c3e07342b281ba86070ae41f3882726890b7636882c4858f20ccc9042b184ea4c34cb742098d7a215c43d8209111a0ab20c1c359085e178435e81792a5a244416b410d821617fc304914a80a7060cacd802b0d2a1b34b1692f72c620434029948a855b0d6421a85e10efe09d42f098a4854f10840d6914f0f9e02d404e82a38582080a122cc8301ae33fa0c0c52b09be1ae427d964e820754fc08140ed81da0bfa07fc0ff0cf1040ea8b834480df01bc6f18103005637d2037c1031bea13bc0378c91048a1b4c6f585e10dbe37e442781031bea1b746e981811bee0a8c6da82a71b8a1a14c398427069203ec46a42a7820603c46fa42a380de324412286df054d09161228db500de32440818df5054616446fc42a3820637d445b82a2854f22dc6fc424580de0914648406f820637d403782a389de37da037c1031bea01bc6fc80f12652259cba792751b8a36d421386b71bd60a6c8658da085370ffc0aa4103820637e49948db51176646c6fb4103917236d445a93231bed01be015803901e2378c6e286c9020637ac2f094a311a228940378df7264608a46da876d1be501be0158de30d9203c46e28039020637ac2f094a3137a505445b8db50692063c0de806f1b4203ec21c817913ee55bc17b4103820637dc45b8db5116a106c96a8df480ff01fc03b84f7046b00740a98b7c8463004c38341df83be061a117c9d91d490876092801c8433171c379421185c64f6a0f4c19b267e0ab41be41df83be079e1e681252a25077e51f806883af0ad45be41d5854e0a8c1bd41d385620e6204cc099279d05c60a58814811f546c047405f80be32ec01685f90d4e015c000819302e2049c0a5417380020bba02fc09b005b07546568cb1005a32dc25c991b197a211c25881d3195e149c0eb802b196616bc0b98cbf0d8a017c0ef984d0de5077e0158cb3195e07546568cb1005a32dc25c8229032632e4aea961328f905ce0ea8cad196200b465b84b9323605cc65e41d783aa32b4658802d196e12e4c8d8cbd03d605ce0b994d683a7646c9eb81eb0b8e04e601e818680bf32640168cb71962646c65e884703aa12c46568c750b6e0a7c7258af3191500b6016991b03a500b60168011196900b602f802d110a07543f79854818b1adca6b405f805a06ac01681d5195a14a4c8d8cbd1962017c0628a0d278e5e744ea81750d6e4f42062c3db092d017e63a865f03aa646c65e8cb1108e12c464c85b7001603141ac86b703cd00b6c8d802d027216dcaff81ea805b32fc0168cb103aa646c65e865f116a54ac65d84270056017a016d91b197a32fc3f588b5197600b41c341399962646c65e8cbf03aa32b43db8139195e125c5098a15108e086465985350a52177c43d8c9903ae611465c41d78e161f6442683df13e9075665894a9197a211c0ea8cbf03ae32bc0ef86b705c61b440b98cb5096a1a0c60188d1142e07a464c881118ea1f3c1088cbb0f56219c1fd80b500ce02b42b786f905e5084605a88fe83d307548658cbe83bf075465f81df03cf4b3c64541df870a4f9413041d783aa4f5c65f41d5a95203c444f81ea83a70f440f54193800221da0b9ccb1108e1b4436d86d7196a32bc659983b1372273ca09885902e632dc5cc87470eae2f8465c41738f6251fa0b8c8cb196104c61b29890825f07dc0fa90f082371faca01411782120194744410982123c8c45c8f26821322ec45b8f2481d73c545738f1281cf4ac40f9912881bf39a44588e66819f351c6c988b71b2102963418685005d019674588b51d19011628684951a1d00f60008490804b0d7c49b8c8a800300ac000804502e208fc126814b004a0194052885f10b60f2c034803d0dfa064c379403d82e209340a583cb00d22054108885b10be20d411f818f007902960228171049a08c2032c045049a128201ec1a10372533c1c0881d07361f945489401005a0084cca4025808a05c4126814b2e0608fc052818f000200e4078802b0fe615e42e382eb27ae015473088151332084401e850109d60194c83852f0a4603a418983150d6e0b8c30c84d1004a009c251963f332a04c4c1c839f2aae20d40ea838107f6033c0eb817d01c216ec4ca88f9135a046c8bd850722e9033e0e980eb018a24dc02f4065808a08fc0158065077a55ca032c04502e209340a585c7102a00f427587e3042201549eb82eb047e00e403280cf01be04240228171049a052c2e38815007a14044cc800116b60c040d0831507da2a3c0b08898819f01940228171049a052c2e388150562145c0678065008a05c4126814b0b8e205401e84eb0fc6084402a93d705d608fc01c80df85c6167c15880df3072083ca678b6881bf0cb407380de819f042402285c702e209340a58211133220549eb823f031e00045ad8301034206e418a81e930720fd406788fd06be11a46de4109808a171c0b8824d0296266440a97031cc201549eb823f014a063c01586b7044a14342398b5b0602100c0d081b9062a07a2032c04502e209340a597030b8e2054158851720fa08444cc8e6100aa4f5c11f80a5031e0004015806505c6) (q (ReplayFast.packedGroup 6 0x4f419584791c72149c30644c784060ffc45b8e4487b7080c1ff846501bd0dce101840307fe22dc69c420387fe080c160c0970655080e1b983fb0f9e02d404282c107b6041c355888510b2532c45e81c903961be4090820287b7021436f94ca86e722ec20183ff1a6e0dcc078832a86e70ffc04b436b8dba0fba141c70906d507ce21b853926fd030e03e8075050502ce43983cd057e09ac19f80b3043e0dcc061416b90e607cc0b54327814212fc6728cef06da60b2142ccf70d0a332a12bc41103bd001644387e50f8620c415f8341152209f429d853d23c20c9c12b8463050a0012195c3db05ea38a445b8e0508360f6c17a8e2925aa22d471242f5898e03241ed88592652381417a8e25138a388442287b127ae26c401c8e191c3e65144688a17112a100c1958d2a898f1b5c17a974f1c490bd61ed84c726520bd22cbc24f07a9131e45d8e0484e359841388619098e049c00e40d5b14e03522cad8032fda101c0c585f5307d164e35381c4800705fc75884170b1e395c1ff94751be20d940c4800300560054c168f4a8b1f1044164952b299e05fc10781de843300ac0c382190e010e561ca84ba83e7575c383401783e6005a2c1c24f04611606343801488832114220425990e60964437457d805611aa2bdd5d704d50d1e22483590945050e1a383ff02850e0642085f72e460e021e0c0971c49001644383c100090dbe3c9836f14cd05fec8d817e82c3646c0b040e1b23603820d9d91b03650116c8d80448213646c0844117b236045a067d91b019d070ec8d81c280cb646c03240ebb23603aa117d91b045d15dec8d943c84df646c13742a1b2360a82243d91b090d15a6c8d8568893f646c24f4207b236081a21fd91b087d07aec8d81ea8ae7646cccf456db2362e320dfd91b037d0aa6c8d82a88ad7646cbcf4393b2360e4a221d91b08851596c8d893a8ac7646c4854561b23666da2afd91b208d156ec8d98da8aa3646cacc4547b236563229fd91b215514dec8d91688a67646c883452fb23650ea296d91b286d148ec8d94588a33646c75b4517b2362db228ad91b18d9144ec8d8f708a23646c634450db2363522283d91b1cf51416c8d8b708a03646c6fe44fdb23636ea27dd91b1b4d13e6c8d8dee89ef646c6f444f5b23633c2278d91b19b513bec8d8c9489d7646c67c44e9b2363d22273d91b1ec51396c8d8f4489c7646c67344e1b2363af226ed91b1bad1346c8d8e02899b646c65444cbb236341a262d91b1c291306c8d8e8a897f646c68544bbb2363d62259d91b1d4912c6c8d8e6a8953646c7bb44a7b2363d52251d91b1bfd1286c8d8f6c893b646c7914495b2363b12249d91b1e4d1246c8d8efe8917646c7bc4489b2363b0223fd91b1b291126c8d8e66888f646c78d4417b2363da2205d91b1ec90ff6c8d8eae87f3646c7b943f7b2363b321fad91b1df50fb6c8d8ccc87cf646c77543dfb23637221edd91b1c4d0f3ec8d8ef88757646c64243a7b23636421d2d91b1eb90e86c8d8d00873f646c7a7439bb236377a1ccd91b1e810d26c8d8e98863b646c796430db236390a165c2cb061a4a7c3019164861b18142ff916c859729d495640dfb236058406f4257905e0c841d240f5ab0659b407a8a90845b0d6c9fe977f2fed06e6aa3977f27f905a6c8d8d8107fa3aba041d91b0ade08b40e1403392ba2834468803280e307240e681150f99006e00d8083073e006c03880838072348a038d91b1a4a4ca41cc401bb23634940388d27003622d4691401bb23601c46938d250036020a0a4c257276e13d436a8148803701c4693801b0fba345c2e387d91a420d243ac88148037646c0388d271a4a00ac68d88b71a26126403781b90baa175c0b4801b084e112c1658c7107f6127446d41b9b23634940388d27116e344c0c781b90619020e45b8d1280e301c4689808329723472041c0831a4601c468987e125ca31c412781bd063a345c8658d1102f2622c4dc94132c46346c226941d15423482041d91b00e2344c1278d250f560b740418d1d1a2e1fbc22694bd283a346c2c58d2080e30e6cc8d90cb1a2234941ff96231a3649d4ba78d1d0d6e646c69280f1138a3454038806e873f344c3f9839bb236348c45d8d24873322d46934343b2360d0ccdb4395b236343c09b8e0286ff0ff415c940686db156c050435f968e3a9a012c35f004a23f46d4842b1b790dae2ee884906750d961d08e5714323ac20fec1370c6e07f426a80b913210d8e43f82ac861f05e43619485283e0c3a1a8c74906fd0d1635d805a864b08ac0c3410d8fae1f54746410b821a042c91a8603228d033617180cc86272a4407440cd819a064c0008769091606f2174c24f037327fc00940e181c2169c78d89391e4d038667c85051a1d033623383d50d2a1ab4066824f01c205fe0bf81b30ada3da20d9c8b50b5105fe7b38ac91ec9038635380cd08ce1aac356824f047e06e40d0831303d6070c0db824d04921fc4070817f02c205e431697010a8d05fe6ea95e9106a0dac5d0886f097605fa0b0c395116a2b52070c6a7019a119c35586ad049e08fc0d083130fe207ac0e181b701c21e8c16485a101be5ba40bc854681c31a9c06684670d561ab4127823f0366068418981eb087e06dc34a816105d20384302926f24ce0a3cb74970110ba5c0c19242e9868a47ba0b0c3452285) (ReplayFast.packedGroup 6 0x3fe1ad885f12460ef42ed8aa50759020642f8445077e04c4040408f81fe023c46184be81ff08f41fa8201011e129c00e80fe83171b4c16240ff897e122c128823f070a112421b834710ae122407f840b115e05d40c5849d0dba088c0969503073227543408b15136e016c2b4885b103d062e21b98cd0fba287ca6e89570732447c97f8421074d03fe21b86950b36062c20380ff07321274250985705062882128c6bb0d8a102c203849c847b0e141008449091610dc1a3808f097e129cbf7840b115e05d411e8a1f12ae0074244911f2ef20e9a11ed8572f5e1272100c08f323e12fa0aec85910ae21e430d861f0bd212bc33f9757328a5f8c43a89b704f20eccc3d408f870a073c04782010915023e0ae8449070a10ec0e7808f047a129c510846d0816615c24e86cf04a20a542444251870a073c047815d089208f44ac843b094e1b2444f813708ca118c88f83a70842043c8e4423d934609420aec4a7011e0e642ee843b0d9204dc0e78857070a0d74a708489309a1044ab0840b021e079c0ba85cb02021274115847b090646ac0e9819907a9023eafb84a7081611b422482c90bc210ec364885706ba533c208812b329605d40c885cb0202127411587f102ba0fcc353812b0c321a4c11e84230bd209b404741018d92580cb1289110ef60402128d431097e02841cc84a70bba04dc42b843506b20a0c441838d094209e41d98251093a1b1c1564251897e028421a83d3094e04dc42b93d709161b242368637081613543678387060e0fe48e489bb08c61d9c3b28250855b50c44418279134604dc42b85dd001e0a0c31b83f909421354c354201a7ae216424e84a7014212fc1009771081508064b784270a56432c43f813710ae1124156820104e90a5612782950b2d098e36a83ee8053098c0144307a77e232469a428990be571c1448b2304710b360898342858f044c2008d46855f052c0c9424b807a07aa0aac15508fd00f60c9848f007a00e400e805f000206f4024403d832600f4405818680930b34911848324c1007695f801d0ed214842cb401d879221dc5d0841b09360dec09282af003a012412542a389da1932128c25105890a6e3ab8b988423215c4f44173aaf2432c27787ef099a0a6c9da84f509c61774994805f02e612fc10883ed0f5a1fbc9eb926529ae063c27585650d6e16c4ca29335137226f44c694150afe447c0b3429b82e6026c25f4211a7ae05cc25f809b02e612fc4b790cb089a11743f793b509ea063c10884eb0d72133402f84ef10b214ac44284e305360eac3cd80670f9e02d415f84f5031e1ae429587d70bc20d6442b8881084e0e8438487a910920a0c1a89621136e132cb2784ad07b20c442a2838306090a6e3eb888109de1ebc15c911f0bfa58f44ad8265099620a439883a084230b1cb0a41d990de21cc0ec836f0de507ce15c81f283bf1eac1c485b8831f13c40ef8cdd116e063c02f41df83be05cc66c41df89e222ec994805e831f13c445a8cd92e7a00e40c783c913fe1264a1c8369191e3354213844118f1039e07391c681ff1b4c07f980282ab077c01a8189323e05520efc8bb006a077c0788155297a35b46bb82110de20f1c22c8d61003634dc35c83c483bf22dc45d80350226077c0aa94bd1ada35dc6aa82110de2211cca08d6083bf16446b8829b1aad00d60898465054600d400888bb116e033c0788d5703be35c414dc1930e8e1d7c47841df805635ec01c93130d1e08a46b28d8f166e299c00084df10e65dfc42f91cf026e006a01ac465006a077c45b800283bf00d445b81df1ae2044c1838473023a355c078815483bf00d40c48154806b00d40ef829b21964f5cabc801b29ae1adc45d8d6d1a6e0f146b0429ba7ae588c01a81df0546044c14d8d591ab6211c35e881701e2353214dc1df006a25bc21382a30d82432c1b98d2d053603c4017437383be044c45189c512f50c1e015815588ca22ec0674111aa2e53042f2851f02a6076438385d1022100d635390cb05de2e640ec86b702e600d44b7842703be0a8c08988bb1a6e05546aa40358d460bcc15181df022622ec4b78b990d460bbc0ec88a90e8e05cca5e84bd10b235846bb87331b16535423082f7072e1c24422801b006a432c69b42f38db665da151c8b7190e05cc15141df8022077a151c8bb19050846c9781dfa8ea006c4428113117635fc015803910b227142c88d7308a2084417b8c7f026e236c8de8a130312104400a82831a6101fe03f87d0827b544c1e58380822704f486582a3027a100c1fd8465112622ec45b888f05e6036c2c781df2ec6034477e81751ede057421f81132f661a3425c89b704ca2674bf9930682bb1a9c0ae42f39b26077e0ef93630592083ca6742a3827a0fec035413d916e04f2101c1750b9504f609e809b04060ffc0c48e68827b04f410183ff08ca000406f41ef8332217436a81ef047e48f40ee413d827a08fc151889308f611d491142a3827a08fc0de413d84060ffc23280df027a0dcc1fd87c30546208c0db86fb060d0a8e1a08372827b0fecafe8469027a0dcc10183ff07b60a8c263847508ed02b605682f288ef0fec232927308c60d04ac193fd24c206bc23b42a38f8602d42e786ab0545131e19580a50b0111e634a8427004a1b4c11f8594827b0dcc10183ff08ca0f6c2638847116e57fc72f92010d2a))) (q (ReplayFast.packedGroup 6 0x26243c192e6811b023c43d885b2eb21fac439844f1b721d141d983592e81020611f8053003a05bc35b86df294e16b4ca1802d0a56023c06781c30f6e1a1404087dd15661784a5293351372263431d4081805a023c7618f570226650442280d71edd014e029801d011a023c3dc802d0a5615e443d8081020e51d408098df016233bc0f58ca701420db43f782ef10b20ae442b940906b20ecc4ad895902566004a18815d1a0a54a41c540b1a8ea0b44016852b0af2197cc8f8f571cd2380405886a702565464349823f0bc20ae421497031412061c9a282b5079a09740ba8592820f009c672991f1e85040686588c31a19020602f991f1d85014e04788b7003a00b435f87dd0102023404787b90a5615e4013887b1d2e017c75186a7047e230ca8c80531c2617a415c81f311b236e422d841f16350236168808f07f6044c163805f2f42384a040c01d31be00d2029c6a7005a023c384881b1d6a010473c881707f6529c09581ba8067009c7a18efd00823dba016c02d309a0202016c02d00220202016c01d00660e140468a650102221c0298027011e118c21f81eb01be1a3c9899341028a045c43c82b306b2023c43d8857026e47148e091c71fc6136c31184df11262234a2b89fd12b228844a694112a421d34441838d05760af40bb8c6100590236040859b003a0204013808f1d2e22dcc978f42810300740bf8081323e33da040c081052a05fa040c0812196394a040d3d71e32009c00a8b990e8e0bbc1d9896f084e014c7a38033026e215c047887b06b20e344a8894d139e504c4ab8be12a4e3d846bf8a9f0d4e3d6c38487b1108a1c742e089fc80a752f40138053002a21747b385e500660e140478ac916fe2e1412781bd08d605ac1318111069a0204a60405380a600ca040d53f0119014e1c28052806700cc6f694db006637b4abc817e806700cc2cd80330142179c4438922806700cc0138ddd006a009c01dd5791e8500d60138205011d00ce01994db014100ce01380810b363772016c29304fd009e047802d039e009c0848035006617744279475014210ec00e88b71592082c341846d30e60fec7098e8906ba37540ba810108be08ac3ec83d51d76172442d857a806b6134a3a80348067009c0848033011e00745594035804e00b40e78a6501420424019808f108e1a5400e846301be22dc1ac8ea30bba1b2409b95511d76041c73c803b32062564cb48034820f1a1cc9a91c707f6043a01dc1cf0142614409b8fe3067500d604780351a8d009e019808f0246432c0af816d1ca6065c08386d10d2a009ca64993d00761f1427f82d31c6a137c962868705ea14c4b8a416d82be048c4b7802d0022177421381cf011e211c226845d1d5a02840898857026e0d643c0894d071a0ecc177415f824600cc0088f468247048c019815f003a3a8a0afc08f005a073c423815f0ba655ea0afd0cb024625bc2268e1282474f5c047802d0246211c01990cb1c9a044c35e881705ea073c71a88a302be1ec401a80671cb50426047802d02123d9c0b681231cd200cc7ab827b108e044c40b8efd039e036c18c80348247044c091416d803a3b0a084d84d1cd200b400e8ec3085604247ba8e69005a073c7619537011e044c38580331eae177401681cf108e64d4c098efd006a054e042883c8213221c0198f57005a073c047801d1d86044c08480350842216c22981530142118cb174153877a08b2084c01d1d8639a444380331eae177401681cf011e211c42d845302120d6c1de97f68213073c0508463324500ce09d947502da52f47b3808f02a6044c01681cf014210bc0848e6902f2548499380328213054ca5e808f02da3d9c089802d039e22240848efd023a1adc162824d049218f428d410990ba21cc1e5803702da52f47b38153005a073c04786b70daa04240af80db006905b604788b702a751d4a5e802d039e023c05080532a923ab476186830bbe082c21d88512a760fecc3980df022e55840f3835d04c607a40f7402d803a00b40a9947502d905be11f83ee82db08fc0b686d307dd05b60bf816f1d8636e44288203047a05b4744423d8bbe023c3419873084e54ca101c16f1b723b0c428817f0bbe023c34188471c26113c1ac829f30e6351c744975508d639e41a28ea282df023c0bf8683118605bc1008e69050e11ac7ab4201916e023a0b7c08f116e38020a9d91f005b07ac01694bd19dd00b62fc802d02a607ac8658ca7011e044c3109579064d054e047868319ee00440f5404180821324351861e81632cf4bca8f248083257c26486a314d621cca59815302de02c402041e590ba200c06085db2555023ea3a808e826321ac124824d04725c0c43b804709da0a8c1ce8742811f023c42e80c316fe21cc15a813103de1272098c08f10ba21cc5bf82b503ca52f424584a3047a122421888510262102cc668a1f04020774c6f875b0eca0e64250853f0e75080625184890862080a0f2c08f297a122c251823d091210c4428885d040204c4205826307de0f5424e86d90b5a1f7429598cd097e263c5118a21131a50c42c284d503ca553c101c4a310a20804098840b011e20ac1a38203018108f6aa4808e83cb04b40f2864d0bb6172a100c1310816023c100849d0d7e52f424542018262102c100848b0d8612fc235808e84031bac04741318276023e04794750945) (q (ReplayFast.packedGroup 6 0x24f414182e50a261cc4254870b0fa6150c2b997ef2f5e000c3ca8116819b00f402f84d1007a017c013857d0976215c23f849506621ebc04d826d084e11540b0856106b20ae488f85fd12b625649878265127a50c4141896505ca144c39884a9019a0ecc242838d07160374099972b04d103363e9845502c2220438589f50a4a08fc0668873105e20cc281980300061f1c0288572819b0334024405f807a109c01388bb116a112c22a845b068636f470b809b0afa3a6c753982d116a1a1c34185732fde000a02ec3c900b900f6c8f8027807a009c0b9805e83f71fbc1b3417382e622ec01e4007877a10440fd8007003357f4bbf8019148905ce0b9801d00bd05ce0b9846504950abe27e83490966174c2624009855e002201ec03d0011086610c800883df1fcc0f7425784ae0022002c00500110b1e3f9847881071fcc04140f581ea002215ec313001105fe3f9817e856b1fcc1f742b385d2002201cc039001103ee07d8008822f1fcc08b41c38fe6070a158d8d7001100060008008827304e4004417182e200220c9c19300110ab620c8008854f0f4400442a38a96002214bc9ff001102c63f980b0852b1fcc1ea427384e60022149c4cf001103c60788008805700ac004428f8fe6644213ec27d001105060a08008850b0c04004427f8fe628a213dca91001109b63f9843e84c71ffc004425f8fe6119a12ec25f001109465ac8008837f1fcc0df4245946a002211ed42b001108b6bc28008844308840044229abfe0022108d7830011083e3f9842c83130624004405780ae0022105d2750011081e1758008840b08a4004405580aa00220a7c14f0011080e10780088297052c0044201acda00220ffd583001107d6c93800883e763ec00441eb913a00220f4d6230011079ec70800883b3616c00441bb906200220dcd045001101a60348008834f5ddc0044197ae9e00220c7c7a5001106065dd800882ef1e340044111900e002207bc805001103ae3f2800881bf1f8c00440d78fc2002206ac7c30011033e3b5800881431da4004408f86820022029c5c7001101062eb8008807717540044033902a0022016d8871f5d009e3f9829480130024994800900a6073c047802d006652f406a802701be00ec184403782f2033a019c0092af2023c00494bd00663a8c089802d27ae03ac2958053039e028402090cb0d4e04ac726861902f2602c2ed98708067014c0e780a100120bbc5cc82b50e8e52f49eb885912de2214047802d0412009c71a93510d4e04ac39980d7097a044430f82d308c2077418d834b030d009e865800980a6073c0138009006e00cc33f812b31be0b7ca3a811110de21cc0ec826b056a0f340cc824d046100de013800900a6073c04783fb022603dc01b808f0226538407b416f8d7e172a0b6c439056105ae35582a682c71af4238408188fa02020afca430691005e0fa801681af0f0406b415d8372043a0a2c7db0301048ec248576822301f414b41098d4e2a32083c41103cd04063d081fe801300247a140f780123b0a06fc0271c81035e0048e6881ab009c79540cfa6560f943ba97fa8197217c02383a8816303dc1aa40a38f6e1522046c0a30929016e340805a8103058c19c4035910a1092019c00901023d5c01a800901023d5c02981cf005a197c14780271e861a9c019808f1d86023473480b1141a4f1c1708175034d02c6004808f005a014c01981cf0cbe02041478ec3011a39a40138f430d4e236c7b7812b0822546434993070e525c0a046c179085651ac3c2932e8103002401398df1e8500d601380091e86014c0e7802d011e00d473483b706110106029802d0d7a1b04789403b804e002401d40338012023c3db87b1006500de09586a7049e17ac30c4035804e002496e8f42801351d400e800880331f1c13680d4801300d4c6f8053039e0284428843b005a1b0c04786a70402002414a8ea31cf2178409b90cf136e23444d18a250c6e0d3c26a8ebb29760ee2004c053039e02841008009006e093c44f802d0cbe160c00c82c4806f014c0168e1308da3a8a004c201052a3a8c0208053039e028421d802d0d8600dc1a78009052a3ad201bc6a7097a036c444804106ba1044ca392dd0d260b7c1e595ab1d76130c135803701ee032c2078ad88013023c422870900a6073c0508137005a178406d804110a21b0c43d8a211346515c31b835709aa1044004869305be56acb8184c304d62b64ccd4053803a020411f836b011a014c08b408db23e0206029818f27ae00740f54053803a02040f5808f0102009c672802d0cbe0234142804119fe211438494bd19de17848658ca712de21ec02980b108ba0282058c3590421014e013808119ca2e64a5e8579005a197c047808d050a1a9c25e97570e8e21640208cff00a6320c05a87cf19de25bc4e794132eea2f841328d05057e0c5c182408d8102009c67294bd19de023c00e805f0226014c016994511a2285c46d8244810300740138081040e041a040c23f003a014c353994302de1adc36f94a70b5a020402085d1097a1734b77808f019e5d9406f808d1eae4d5c058884b10ae21cc0238e008163023c2a08033108a1c247ab802d10f602c47ba885b016502c62f0852b09be1f6c058408d81be00b42958579011e21ec3ee88b715663ad42f0884f0e121ec4422808d1d76137c058c1810b0a) (ReplayFast.packedGroup 6 0xbc013812100f2044c00788bb007215c411f802b1dda06f40f980c91d9e65144688a1711b60a9c77a402f824201e400781cf024e032445d803900ae00bc14394751b95015e35380570326092c06e8218824f048403c8465038600aa090c01f117601e2085c94d2ab901e603c8027001e647c00e8e7c80f3007403c40ff886a04dc8e140798216026c03c94751b5501e6017800f1cfa0e1407f8e7300f20b7207fcdab108e003c73e80ff0656174ca5e80c88217003c00f8e7c81ff003ca7090cb1cf903ae1d9955c801f003c16481210822533c9b1820304ad03560478415111206ec2b394ed058603540a782b0801f03ac093800f116a0a5c00788b7116a1adc0408e730056042a075c1270656003c0758027087203fc0bc88b7116a04a401c82a3006e4b5ccb18e7507f634ec4e481a681ff0cac07580270872049c00788b5116e04a4739802b030205dc05980c91cee39b4427985709be23345108279134603fa094c00f116a0a5c09340eb824e003c2b880eb116e536c73940eb824e003c07588b504e503ae093800f01d622dca6d8e6c81d7049c00780eb116a0602075c12708b6051ca6d80c9024e003c45a88b7054603ac01c8e771cea1ec42c540fb849e0acc07d956e824f007409381210312048400e832b086e0d64428800f10fa00bc42388b7005600e4064829f0bba34ec102822905e239dc4fe87d9143e229435b86bb010239ca093c00f116e36aa090c01d037d003e007947507bd045e1518a44801f003c08b80c88223217403f81ee801f04442188465113e0484364812728d228844d1838503860624017820503260f3c05080cf001e07741fb80530461049e3ea87d9040a0f3a090c3850222119444f8027024208fc0e1801303e50486013857107ce17840888465113e0fdc0d98242822f00ac45c8111803a141a085c6bb0191040644287ef0f3503de01e896e80ab014c36e824100a903b6131819281c705546a540dd8d2a033c533934100ae049c025407980f2065404080790ce21b340cd80b32e16029437b86f90da61b44443824f01ba070c08b826d10f216c4071892308c5038e0f08adb09b2180c9534079814a020437b86f90da202cc03c80e3049e03740d88249049e01e407180a501021bdc37c86d10166070c08b826d0b6203b206ec1c3022e09b42d880f680f301e405280810dee1be436980270da202cc443824f0386045c13685b10202037428f841d2e0621bc0e8962b10be46440d289548203093c03e80810dee1be407681b101ef143c07b91770c124aea07bc6030bfe45c2076c0810da61b34368806b004e221c0f09475044e06948e1817d253617fc95340e3a99a5e8cb1540ddaf565b2c33d40a581021be409c4081aa0a093c11f8695014a1534130886501010296a82824d04961a5437e80a500d65414127809b016608fc126869504b251d44198463004a0ed433b812903360b2c13640a5aa0a1a540cf80a50ced035e0e281c705fa1632059c0b30d9e035c15a805281af631c059c6cf0d2a3984052c8330101028e219842f09a1022645a8ebe8103096437e406f803e22ec008801f0136432c9eb8859004e52f4abc84fb09f213741cd84f70d8260744dc89bd28265054437837f0e8e006c5f08501153e0fac03780b3054a0f7a021c1790605007ec8f90cb003e00ee126824a8047009c0bc80970abd007e99481970db60b8c0c580dd038a56b40e3896f114e07a410580d7110a010c0dc801f01e60ab40808093031e061a00fc1b9004e00cc1168041007616341498023003e187c2fb825b066a1bbc22185988087065c171818b01ba071c1fd86db038a56b44b788a70d6e009c21381e90416035c442874701c607d407b82d105fe0bf410880ed0a4a4b6401d861f0b3a0444021815107461d1405280890092127c040802f002a028c70440818102042a052c61f08860294085848122a5029600a80a50ad9044617182de81ef221406b896f032e0b8c0c580dd01c61b6c0e295ad114e009c0f480f700ea235c16f40f783ea0bb407b818681c7071417c811101e603c417640dd8316065c171802703d225bc5b082df0242065c4b781e916c2062c36d82e3004e221444f95ad062a03740e480e306ea0de401c86b30532012445f89e1066d04860c5896f032e229c36d82e303d2082c44282e12b5a0c540e4803306e25bdc09581212f1d0b860cb896f03d22d840c582e3004e0b7e01c85988317064c4b78197114e221410580d705c61c1c07b88bc802f005c0c542cf80de12e46d542ad838a0be4bdf424b849200220f0d475004903362028408802f033400b90e903c24652107c833108201ec03f41f783a6083a0f8c1950885078e26085b10a0d062e0c58a76810302048a940d581aa0ab413d41b3838600e20c5c575059d05ce0ba97e5004d04be15f92d12b8e1cf4063876f2bd9039e073812f226a07c48ec413388c60e8c15840dd81ee0c82066c01703c607dc871405f9c1a1a0c704405d8f8e08dc04e403d804e017401e805f004e08fc066845b01ba062c0d940dd9172116c27e857d096614343ea809b04da109c59486bb037e51a45118a210f5e1154bd78161022e0ae414187950a324e3427040cd804e116c02f803d08fe125419887af004e15f425d809b04da1344066845502c2158444082b9223e17f44ad895904ca)))) (q (q (ReplayFast.packedGroup 6 0x26e4511964f114a0f74063963d09c1034e06482d1012e12cc2f08079092a008c42787d510fa14ac1d784e1018e53740b7800f02ea156cbf240c7884e031a064d765098a025c2598079092a008c42787d509fa14bc1ac88af02ea026c1a494dd2ef2003a04cc0b9012e12cc03c84950046213c3ea809901ca03244528a23139a1ff406997650989034e3a3983909fa032ca9c85188197288404b84b30506021a064c079092a109c97694750a5d026603c84950132032c21392ed0a5e034c06480c7ab8e031c3ad80470511032611f8097096601e424a802309c202b4260852b0192270a069c7470ea2571c27040cb8172025c2598079092a008c42787d5114a288c4e680cb0ffa1d1c3a882fb09c1032e11f80c8813308fc04c80c98b5a061a04cc1cf0466247405c823f00f2125404b84b30046213c3ea85170a0a5d9406588a50a5e2bcc3fe89f313e2268c4c381570192026426040cb8bc2288c51089cd13461ff40ab851d0a1218ca064c52b0e3102e63fc87fb065e0b4404b84b30bc201e424a8023109e1f5428b8505015a130429589c309c25d9415f84c5019222944c78a23144202e44c6943113464d2408d858504f213f426b835907160a7406c815929e1032621397670a5d02b611f8098812f01e424a809702760ff436180ac812f02b4a3a8096818b1aaccbc4097812e143403c84950faa13f498e8a1f2746255c09d83fd0c9e131442e81e5020e200c208820f0a5607bc2604097812e02b62be8026812f025c09d83fc812f073c03c84950cbe021c2fc85df012e02d43e786ab2eaa036c26084c5090e05e4c0e953d02de26f427e884d282a1384a4281312e220fec0564097810e01e424a86c30faa003c4ea88d1144a4c7427e8097278a13841d8834f098a109c1f8409780f2125436187d5001e27544688a25263a13f44dc89cd282626344c087ad0cbe17e422185df05a213040f180bb0b7212342bf8165266a12d426a85190dce4b44b3088e909c21d1c4a48a1105221ff2043c09b069101e600883fd2196131442c94bd0966647c01380790a1a0ae4a079579098213f4295809680f3647c01394bd01360d2400883fd113e432c00680670a322124abc82ae80471adc35d808107f9003601184b1001a1df43bd87d304de12a4059841700f251d426880870976025c013823f0dba61a4bc580c50445025e0bc8275283e053203cd47502ea026c01184b109a20d64006826f0166105c3e984a90efa003c27297b3137226f430a94150a260fa49cd82a8801b003403c801d0afa008c25882a9092a15c411f81cf0132105c25d85e109a20d6400787ad012e124a062c23f04360ad204cc6dd0569025e2d886b9012e026c2724097801e14a409189d5266a26e44de898d282a161c10b816681171c3c386900502f6408203cc023001a12c4007814706b601e4045801d092901e601184bb08b615c420b823f001e05d40c2807909261b74c498099027e170c2e481990502032a03cc52900f21ae424694af2c9d022e22d8571082e08fc44085110a2a1eb4bb6978b0976124c2f085b100f21ae4246898b1312261c4d19389274627c4ca289d50cfe139404584a910a6104c9598be1156a107c31b82b90a261d1c3a7875102b611fc13880d32869022e22d95c725a21d1c43c87fd02120cc4097847e801b51d4011800d0276009c25884d10116124c070809731be139204bc00f0b62008c25884170246177cbf491e713720ae44c0847f115616e428984b529d5022e42e802709a210d41ac813b082e05e400787ad0daa021c254870b0a46025c27297bd01160ae4289847f13c6030c0f740978d4e040c9e5408b90925f2a043c00f0276105c29498cb02925554c2284e50b5a1d1c2898123156d00360119475001a0074231400d801e008ca3a84bb09a2215c01384b1086a0d641ca808b001a105c294816302f2178413a836304f254b4ca889b9137a206c488894d01725054c7e81f9064611fc115833d012d0036007802328ea009c25884d1086a0e540598081092616c4064800d12a2256c062400d872a009c26884350102003c05984930b62032434a808b09762634246857f09aa137c05c84a90fd60374bbf93bf02a2003404340dd8fd6003c05984930b62149c21a88810f5a03fc7f1828f13ea63f415b847f065a0ca439f833f0a15032637c95732385031601184b109a20d640138435097655741d98b25012f13441ac8027086a12ecaae83b3072a125488f847f0842043c129408b8d6e0204022407989aa137c96884a8805f13cc028402392de52f4c8f800f2af200bc04b8027084e004429b844d0192008c27494d70d6e1b6c22387d70136154400a8079074a2e6414d87470e2e139a03cc85706b21c24424828311be2b0c31a89fd1316272432a8653129a02eca8e820d1105008e0628011297a647c011800f0a5225bc2138027012e55e4017844d01921fbc1ac888500f203744de941507c628742a382b70136022c18e866d073d03764b78427001e14a403c97e901360c7203cc857026e01e2064c4b3045e0ff442b852900f30d8c5038274805f01bc22684fc801f003c017849112de1134017800f0922432c008832b323e157c013896f084e0f9c283806f070a0d64c9280c90bc21af4a96894d01d60bba017c079117600bc195805784ae041c1268008805f) (q (ReplayFast.packedGroup 6 0x41c03f804f813a1aac5bf9475046209340ce804b0add001e00590cb008e036c0278e8d0a563a9c32f80cd00321eac43d809b1d361a0c60180ad000e26e408383af013a02ac75f404f801616fc35586fd0136002c86586dd2eaa011c2df80191d361a0c003d0cb1d4e002c355802706ba1044003810f1b7a04dc8e987f70ff6476c8d781d70161010e00c88470136382201fc059009e00fc00c87ab0136017403180431a7e647c45180268087006401f804f00b2026c02e806301ee14ac3eb86c10356010a031cd3d1cfe0ae4c8f896f0c8a009a02ec04f0cbe002c028c42100a10166027865f00160fec028804f0032026c4b7888f080234fc01e94bd1a8251d42e9801a80a31f3c05a8859110a0f4cc8f86ab010a040445e82ef2fba0ddc0e5404f803222d40288019007e002c746852b009e0fec04d8e9b00b226e4c1481732f3901660058051009e019c75c8019007e453c1fd8e8d0a561aac05a810d10f6273c41482b72caa087c13285cd2fb60b9a027c0190f5600fc746804f013609b2027c65f009d014601f801907a6197c3d5804706863a3404d8e9b009f228c43380270afa101201fc00b2f5e0f4c00580192eaa00bc01f88b5068500fe005802f0b7e5d54355809b004e05e400c88b504da352c3f686b70df900be35582f28017026c00593d700160144c8f8027009e0064031802f002a3a3ca3a82091b5d00be0058019009e018c42c805d0886003c423802f1d062d04755852705360162017c019108e002c02790cb00a2647c013806310b201744b7842708862214007947510e66474171802f071e3a02017c6b7004e5fa44de9415122e26e44c689810f5614a40bc835307f64b8456887d70b6216e405d949d091a00bc2aa84b7007e02f437382bb013e2394038896b118e08ac252813503f1018e00590cb058101760058051323e009c4b78427009e110c442800f0032017474e8e8f02f239649708e9f03f6350202ec0630fa61c2c005991f004e25bc213800f00321eac429806502f201740a28e7e80cb002c027800f1d06149c363950113850176423852902f20174bde40638fa61c2c00590cb00a2647c013896f084e013c00780190f5616c413f8b411cfe3a040bc8529108e5ef4429805d86a60f5cbe54051a97a002e0058019013622d474d400b80a20d74028883528ea013c0bf8019116a003c70b800b1d720a9472c86b70516009a005c019116a013c0bf9475001601441ab8835107636f42ef800f0d0e211c2fc887b00da53ac2068ebf096a5e8ca9a897f051a16e4032405180c6002c00c88b528ea36f4027817f001e014402e40638842002a02ec019116a385c1ac8b7916ea1a1c423887b00ba05d40bc8027047e15f40de81c71d4e022c08c88570cea12d425c94eb1d7101762ef852900321a1c4238e510cd23ae459089b680a3002c00c88b5009e05fc00794f302ea39440688eb8801751d4027817f003222d4007800b00a2399475c40518032003c02788b502fe51d40058d4b0bbe14a434387ab00ba0fec1ae8dd502ea19a44dc898100c601e402882d50aaa28b42d684b5030e06740fb808280f306840de40518032003c027817f116a352ca3a800b00ba1a1c2ef8529015a0fec1ae8dd502ea19a44dc898100c6009c44481070c7a01440e980b080c71fec16d855480a336f400c87ab209e46bc02881370fa6043475398450111017600c8e630a69002e6a58dbd0d0e211c70b834306b2503408e85350016009c0ba8427047e15f4bc580cc809f0064007809b116a020435b8571004e1a540598011027600647538e9b0d0e013c1fd80fd28ea36f41638463021e4fca027c0190d0e211c746849703be285425c898d1d72123426a94bb06bd011e45a801980320ff42b880270166130403c8495012e12cc011884f309a026c26283490e9a288c4e7898d008e14340a9800f091a13541c98b2b159e1d1ca178518808f00641fe8571004e01e424a80970966213c05984c1309a13143a68a211346288ca09809b0692177444380230572011c007804f0a324acc06584e109fa5d642f98922809f02cc25987c7046e0b641e681252dea0e1c09683930c6d011e4c6801907fa02cc2608079092a025c25980230faa21f4293848d105213541c994bb0a31006603c8495012e12cc011884f0faa011c013809b0692013c00c8889020e017400794dd084e0954150405d88220d7401384b30bc21254011884f000e13f41508dd5263a05d45108a2502de268c48a84c10b7e07f2003c6ab020e10444448227148a01740034019809e026c1a48047004e025c25985e100f2125442787d5098a121c0bc858908da2ca40b7845f07f613f400784c10cfe0ef4ac295690b7e0062027c09b0692011c0138097096601e424a87d500c61314243846d02da2ca4292800f09fa10841dd81ad009d018ebb18c9301b605d40f8842708bd011e043804700c61314056c1cf013300f4a994063808e143411f8097096601e424a8023109e1f541e9947509fa14bc1ac88a529ba22bc50f80cb001e05d44ab85190d565c9c4af87c707f608dc11d821d038d011e02387ad0ac6019c007404785a208fc0e780b90132032442f80ad0692529c43788730a420f0c0238063015e03bc85d8167220902b60649765098a01e424a80970966008c42787d510fa02b4260852b01a6) (ReplayFast.packedGroup 6 0x1c01c80490096081c269800b002a3a3c0d48e92801719847068ea9082212e4005404b96de39fa024c003008a011c0c480390056012400a82471d1d0126330849716023a72023c0030312084c21d94750cc236ca022c003039e0624015984d016601bc0228e0b1c12131470384970bba1f7450692df040a615c1698427158e0092022c003000a00ac059806f031210e41538043008a39fc7408e85326a392c5798dac808b000c01c85590f660624015882505760ae454d8d411a7e018417b40438f6621f425984c10a1a1464c2b85270fba0ae49744005800661340e78004802f076c1718016807f178433140358006000401c800701e2033c01a81dd00921cbc38340358006001c0ee81bc805b00b400182a6805b000c01680fb00060624032804f005a108401a803f0006076410081ff001e1d1c04f871a806b000c016800d02ee013c0238035106a210408281ba806b000c032802d006a2124a3a804d06b22204210806d0e1210f402588570cea04641be83cd01e900b600e804500ca010c3849475009a02040258083009e21242ee9813008e104403580471186000c01d802c8107000c0c44081800600aa03cc00301e101b6001803880cf01e4033401f8a5e01b40234019803e006203fc01f019901f600f80e280f7007c0994079803e0b32002c01f000901de00f8364804b007c0124075803e0232038c01f044901be00f81ec80db007c1544067803e1582032c01f0a25018e00f8ebe80bf007c6de405d803e118a02cc01f1c2d014600f8e8c809f007c272404d803e1342025c01f0975011e00f84b0808b007c24a4043803e11fa01fc01f082d00f600f8e9a806b12d425c9769001d007e01a801e800700740014035a652000a018c23f03e500be0a18168805b000c00f81bd043100a606f80e931e6097200cc1c10de6009c07389c712960254016401181da061a006c8c300060352005d28905c64a2a003c0a10325000e00388b90136002c01380071176003444490cb08220d7408384e500d6000c008800f02461eb4294830b2ac2134431e81752f6626e44de89cf1302273448b80190a26034423f8331005e00c425d8045072a00a416b825f066500c642e8b7f00fe1d1c0f7826f0ff900be00690cb00220c2c007810706ba104400388bb0b5a16c40148111092500a6008800f001a432c208806b0006001c45d809b09ca002c185956102ea5ecc4de891709a2009c25d8045064a0b5a00cc7ad097250bc3fb854e802351d400388bb001a432c06d847f0f5e026c272841100d6000c2ef8533020e0d74444800b004e028cab084d10c7a05d40c68191002212ec02288570032200c42d84a9005e124c2df8029122626940fe4029a19612a43e987af139e504c05f85130ad621242a993990e3e1cdc25a827904ca13540188028805f14ac1f097ba803310441ae810701b600440c686ab00d6432c04d802709565e5c026813d0336068c2b785cd0ba216fc04e894b046a1bcc0e980f880232dfc0eb804e801b001c45d800d002200640178007001601bc1c2885927ae1aac439886f07960f3404e80b1030e09340258239120e15bcad681b5035e2074492402f90b21f3c05a8101084200d4bee82ef06ee1aac0e540198022001c45d800d0136002c01384e502c2000c3558019018621745bf9475018a21cc26884930796607404e89bd030e5054126864f0096371c23f4019800e22ec005802702c20044001809b09ca177c25d8045003251d4268401982f210ac1ac81832a5a12040854011800e22ec00685410136002c013865f0d3e00440b0813b010251d421584bb072a614423184d11fc6471c34589bf1382249c473801905a202d403397692b3e42cc4b686f92aca11ba00cc09b09ca1774003800b004e10ac23f8561057217f4c098391109209a2005d91f000e22e42b88003005e15f4c8b8019097600fc005842109620034bf280672eaa05d40c28513092600f40b58709109214ac33584d1067626da01fd91f0032001c45c847f0afa15c411f8295056a1ebc25d853300061adc36e84930a5600fc021807d00ea002c25882b92c7a12a442d826a8087001c45c8019013a002c006403f917208fc15a86dd09261adc2b885330afa12ec23f87af00ee01ec00584b1057258f4254885b047221ba01ec52d092612ec35c8002805f00640e78007005e00f404d88b912de1392017c09b005e15c400a402f8032002c32f809b061a001c45c826d00a2003200cc8bb000d002e0e797650131001e00c90cb000e002c053817e8033006445a9475008615c4013803f02763a9c005869f003200946de985108c604dc8e38893236e00bc2108d4a805f010c2b8803f004a118c005813b30a23a9c0138dbd026e006434f91c7111a3f8c42b802f06b221eca9389590136515c2ee8e9a808700fc003817e807f00bc003800b003200444b78427323e52f40138e9d007e01446a1403fa8ea0bbc6d983b306b2253ca93402f800e38340088160800f026c01f80070016011c70b802f1c0e14ac4b786ab0086197c00c87ab10f6382402f85df297a647c705802706c2651445189b9136e23441fd83af05a60a6c707845d0e1253243f389a3004e52f4705885912de22146cb8857026e02ac416863706ae057426a8779162e1d1408a81dd063e1662003c41106ba002c003885d0182))) (q (ReplayFast.packedGroup 5 0x240008079000a0fec003800b024a0882005c2ab03ba2812003c003000d0026001800b000a0fec0ff40018006003400283fb0002002c004803b039900260018041024a0022006c0010df606f2000c003001a00045d0400d800600141fd8251006609140eb800702ee0774008400b800600141fd800d0776003c0d6800a801f000c00283fb001a0eec1ad8079001e5efc07981d30042047c0349739028209dc99e8186801f000c00283fb001a0eec00780a902e2000c00283fb001e01e404880e9001a0eec1ad806903aa0ac2007c00300f203a4006800507f6163405b8251049a095c007801500f6045a00ac00300f2163412880e90479003e00180790b1a0944074823d08b600360018079001e024c006855d2f7e0912006c003002e005400780930f3e01e400283fb001a006404781eb04f6159c09280d7042a0b1200cc003001e00141fd808f03ce053c2b34017802a004a006c003001e00343cf805d04f90056001800f001a024c3cf8079047e093402e827d016d003600187970f3e1e3c03c800d04ae0934176400f8006015c0018177002e005400f82a70376000c262850d057200ac259802303120d24282851700f2003c00280430a3202cc039802e802f000c0bb80050376019a00ac015002e01dc2b88024802f000c0bb8005002e009c2b881bb0285005e0018039005601e400283fb039e0174087801700a602cc15e828508ae0b8c8e340178006073c01c802b2b5a005c05281b7003100560018079001e1edc0bb8189013e001400a801b0376057a00dc003000a100403c800f0a521edc01c802b013e211c0148db100361aec01f822913720b3cbd44029800600ac0c48b430cbe00e403c800f06b2214421b953b00b6009c35b8b3b00a601540144015800601e40078529031200e40158e0b1c121aec01f89b913020a9c58e8556800b000c0788004801701a413d40058006003c0c4800b005a00f43db8497141a4c3c00a984d016615c402c8051004e149c002807d169a549c031818100bd00560018189001600f4015807500e201fc11f81bd0061002e00180390056003c00580270ae2230c00a83fd096614a435d803f11a2289410284e1069e51d400f40158006230c2b8823f031200ac0de803100fe00547058e09161a383200ac003031200e401580150a522d0c331811d11a2285c46d82a71d2500560018189007200ac74e801532e636cc151983915f23aa2005c003031200e4015800f039e0114038804d008e0124005803700963a7400a820732e63aa41338db2809b000c0078045009a062401c84c5061e0ff2026c00300ad002e001802b039e003c02280710312) (q (ReplayFast.packedGroup 1 0xc0c980050082052a002c0030271000600182490002061c029803503250006001800507f60004003813900061bec009835b0776074c03440078006) (ReplayFast.packedGroup 0 0x1d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40749 : (runProg 6 (evenMask 217) (s40749,get4 s40749 0) p40749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6571 := (m.poolC false [30, 33] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h64 h78 h87 h90 h108 h112 h124
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40749 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2892,Z6270,(R u1 Z7 1)⟩,⟨Z733,Z3839,Z7367,Z733⟩,⟨Z1509,Z4597,Z1509,Z1509⟩,⟨Z2148,Z5505,Z2148,Z2148⟩⟩,⟨⟨(R u68 Z174 68),(R u57 (R u53 Z3123 53) 57),Z6606,(R u68 Z174 68)⟩,⟨(R u87 Z948 87),Z4108,Z7735,(R u87 Z948 87)⟩,⟨(R u64 Z1625 64),Z4915,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2353,Z5599,Z2353,Z2353⟩⟩,⟨⟨(R u1 Z389 1),Z3422,Z6928,(R u1 Z389 1)⟩,⟨Z1123,Z4366,Z1123,Z1123⟩,⟨Z1818,Z5045,Z1818,Z1818⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),Z5708,(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩⟩,⟨⟨(R Z622 u14 14),Z3675,Z7178,(R Z622 u14 14)⟩,⟨(R (R u90 Z1339 90) u122 122),Z4472,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z1988,Z5170,Z1988,Z1988⟩,⟨(R u53 Z2732 53),Z5962,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z2920 57),Z6333,(R u65 Z29 65)⟩,⟨Z753,Z3883,Z7435,Z753⟩,⟨(R u90 (R u78 Z1543 78) 90),Z4632,(R u90 (R u78 Z1543 78) 90),(R u90 (R u78 Z1543 78) 90)⟩,⟨Z2189,Z5526,Z2189,Z2189⟩⟩,⟨⟨Z238,(R u64 Z3218 64),(R Z6674 u108 108),Z238⟩,⟨(R u4 Z990 4),Z4142,Z7773,(R u4 Z990 4)⟩,⟨(R Z1658 u128 128),Z4971,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u78 Z2384 78),Z5620,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),Z3473,Z6997,(R u90 (R u78 Z472 78) 90)⟩,⟨(R u87 Z1175 87),Z4397,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u68 Z1863 68),Z5097,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2583,Z5745,Z2583,Z2583⟩⟩,⟨⟨(R u78 Z682 78),Z3713,Z7200,(R u78 Z682 78)⟩,⟨Z1379,Z4506,Z1379,Z1379⟩,⟨Z2024,Z5425,Z2024,Z2024⟩,⟨(R u117 Z2750 117),Z6022,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u121 Z2944 121),Z6454,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u112 Z791 112),Z3951,(R Z7480 u108 108),(R u112 Z791 112)⟩,⟨Z1582,Z4688,Z1582,Z1582⟩,⟨Z2233,Z5547,Z2233,Z2233⟩⟩,⟨⟨Z303,(R u64 (R (R Z3290 u48 48) u60 60) 64),Z6821,Z303⟩,⟨(R u117 Z1056 117),Z4181,Z7819,(R u117 Z1056 117)⟩,⟨Z1746,Z4991,Z1746,Z1746⟩,⟨Z2416,Z5648,Z2416,Z2416⟩⟩,⟨⟨Z526,Z3534,Z7050,Z526⟩,⟨(R u87 Z1212 87),Z4425,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1924,Z5118,Z1924,Z1924⟩,⟨Z2661,Z5784,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z698 78),Z3746,Z7258,(R u78 Z698 78)⟩,⟨(R u124 Z1429 124),Z4536,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2059,Z5445,Z2059,Z2059⟩,⟨(R u117 Z2782 117),Z6114,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u121 Z3036 121),Z6546,(R u4 Z158 4)⟩,⟨(R u65 Z851 65),Z4077,Z7639,(R u65 Z851 65)⟩,⟨(R u87 Z1599 87),Z4717,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2299,Z5577,Z2299,Z2299⟩⟩,⟨⟨(R u4 Z347 4),Z3372,Z6901,(R u4 Z347 4)⟩,⟨Z1098,Z4334,Z1098,Z1098⟩,⟨Z1787,Z5013,Z1787,Z1787⟩,⟨Z2438,Z5675,Z2438,Z2438⟩⟩,⟨⟨(R u4 Z561 4),Z3599,Z7133,(R u4 Z561 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4450,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1961,Z5144,Z1961,Z1961⟩,⟨Z2704,Z5828,Z2704,Z2704⟩⟩,⟨⟨Z714,Z3799,Z7296,Z714⟩,⟨Z1469,Z4566,Z1469,Z1469⟩,⟨(R u57 Z2095 57),Z5472,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2834 117),Z6196,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2901,Z6286,(R u1 Z16 1)⟩,⟨Z739,Z3866,Z7386,Z739⟩,⟨Z1528,Z4604,Z1528,Z1528⟩,⟨Z2154,Z5511,Z2154,Z2154⟩⟩,⟨⟨(R u1 Z186 1),(R u121 (R u117 Z3149 117) 121),Z6622,(R u1 Z186 1)⟩,⟨(R u87 Z961 87),Z4117,Z7744,(R u87 Z961 87)⟩,⟨Z1634,Z4952,Z1634,Z1634⟩,⟨(R (R Z2370 u14 14) u48 48),Z5604,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R u65 Z415 65),Z3430,Z6936,(R u65 Z415 65)⟩,⟨Z1127,Z4372,Z1127,Z1127⟩,⟨(R u4 Z1828 4),Z5050,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5715,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z628 78),Z3682,Z7182,(R u78 Z628 78)⟩,⟨Z1358,Z4477,Z1358,Z1358⟩,⟨Z2002,Z5182,Z2002,Z2002⟩,⟨(R u117 Z2737 117),Z5978,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 Z2927 57),Z6350,(R u65 Z34 65)⟩,⟨Z757,Z3889,Z7454,Z757⟩,⟨Z1554,Z4641,Z1554,Z1554⟩,⟨Z2196,Z5531,Z2196,Z2196⟩⟩,⟨⟨(R u78 Z256 78),Z3257,Z6690,(R u78 Z256 78)⟩,⟨(R u68 Z1006 68),Z4154,Z7783,(R u68 Z1006 68)⟩,⟨(R u65 Z1692 65),Z4977,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2388 112),Z5626,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u90 Z482 90),Z3493,Z7005,(R u90 Z482 90)⟩,⟨(R u87 Z1179 87),Z4405,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u53 Z1879 53),Z5102,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2602,Z5753,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z686 78),Z3725,Z7224,(R u78 Z686 78)⟩,⟨Z1389,Z4512,Z1389,Z1389⟩,⟨Z2028,Z5430,Z2028,Z2028⟩,⟨(R u53 Z2754 53),Z6042,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u57 Z2954 57),Z6466,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u112 (R u78 Z797 78) 112),Z3970,Z7518,(R u112 (R u78 Z797 78) 112)⟩,⟨Z1586,Z4693,Z1586,Z1586⟩,⟨(R Z2237 u108 108),Z5553,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u87 Z317 87),Z3323,Z6844,(R u87 Z317 87)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4186,(R Z7843 u108 108),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1755,Z4996,Z1755,Z1755⟩,⟨Z2420,Z5654,Z2420,Z2420⟩⟩,⟨⟨Z540,Z3550,Z7076,Z540⟩,⟨(R u87 Z1217 87),Z4430,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1939,Z5125,Z1939,Z1939⟩,⟨Z2667,Z5794,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z702 78),Z3775,Z7262,(R u78 Z702 78)⟩,⟨(R u124 (R u90 Z1433 90) 124),Z4545,(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R u112 Z2065 112),Z5452,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u117 Z2786 117),Z6134,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u121 Z3040 121),Z6554,(R u68 Z162 68)⟩,⟨(R Z888 u26 26),Z4084,Z7663,(R Z888 u26 26)⟩,⟨(R u64 Z1610 64),Z4729,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2320,Z5583,Z2320,Z2320⟩⟩,⟨⟨(R u68 Z361 68),Z3378,Z6908,(R u68 Z361 68)⟩,⟨Z1102,Z4340,Z1102,Z1102⟩,⟨Z1796,Z5020,Z1796,Z1796⟩,⟨Z2442,Z5683,Z2442,Z2442⟩⟩,⟨⟨(R u68 Z574 68),Z3619,Z7139,(R u68 Z574 68)⟩,⟨(R u121 Z1279 121),Z4454,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1968,Z5149,Z1968,Z1968⟩,⟨(R u124 Z2709 124),Z5837,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z718,Z3805,Z7304,Z718⟩,⟨Z1473,Z4573,Z1473,Z1473⟩,⟨(R u121 Z2117 121),Z5479,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2844 117),Z6210,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2908,Z6306,(R u65 Z21 65)⟩,⟨Z745,Z3875,Z7402,Z745⟩,⟨(R u90 (R u78 Z1532 78) 90),Z4614,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨Z2161,Z5516,Z2161,Z2161⟩⟩,⟨⟨(R u65 Z207 65),(R u64 Z3172 64),(R Z6636 u108 108),(R u65 Z207 65)⟩,⟨(R u4 Z976 4),Z4133,Z7751,(R u4 Z976 4)⟩,⟨Z1643,Z4960,Z1643,Z1643⟩,⟨(R u112 Z2376 112),Z5609,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u65 Z428 65),Z3462,(R Z6941 u108 108),(R u65 Z428 65)⟩,⟨(R u87 Z1160 87),Z4380,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u4 Z1836 4),Z5088,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5720,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z633 78),Z3689,Z7191,(R u78 Z633 78)⟩,⟨Z1367,Z4484,Z1367,Z1367⟩,⟨Z2007,Z5188,Z2007,Z2007⟩,⟨(R u117 Z2741 117),Z5994,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u121 Z2936 121),(R Z6382 u108 108),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z780 u14 14) u48 48),Z3902,Z7458,(R (R Z780 u14 14) u48 48)⟩,⟨Z1560,Z4646,Z1560,Z1560⟩,⟨Z2209,Z5536,Z2209,Z2209⟩⟩,⟨⟨(R u78 Z269 78),(R Z3261 u128 128),Z6742,(R u78 Z269 78)⟩,⟨(R u68 Z1013 68),Z4160,Z7791,(R u68 Z1013 68)⟩,⟨(R u65 Z1703 65),Z4981,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u78 Z2392 78),Z5631,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨Z500,Z3501,Z7019,Z500⟩,⟨Z1197,Z4414,Z1197,Z1197⟩,⟨(R u117 Z1905 117),Z5107,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2610 u122 122),Z5762,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u78 Z690 78),Z3732,Z7235,(R u78 Z690 78)⟩,⟨Z1393,Z4517,Z1393,Z1393⟩,⟨Z2033,Z5434,Z2033,Z2033⟩,⟨(R u53 Z2758 53),Z6070,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R u57 Z3012 57),Z6478,(R u4 Z148 4)⟩,⟨(R u112 Z803 112),Z4064,(R Z7557 u108 108),(R u112 Z803 112)⟩,⟨(R u87 Z1590 87),Z4703,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2241,Z5561,Z2241,Z2241⟩⟩,⟨⟨Z329,Z3337,Z6856,Z329⟩,⟨Z1076,Z4318,Z1076,Z1076⟩,⟨Z1763,Z5003,Z1763,Z1763⟩,⟨(R u112 Z2430 112),Z5663,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z545,Z3577,Z7114,Z545⟩,⟨Z1226,Z4436,Z1226,Z1226⟩,⟨Z1946,Z5129,Z1946,Z1946⟩,⟨Z2673,Z5806,Z2673,Z2673⟩⟩,⟨⟨Z706,Z3782,Z7275,Z706⟩,⟨(R u124 Z1439 124),Z4552,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R u112 Z2071 112),Z5456,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2806,(R Z6150 u108 108),Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R u124 (R Z3100 u122 122) 124) u128 128),Z6578,(R u68 Z166 68)⟩,⟨Z903,Z4090,Z7682,Z903⟩,⟨(R u64 Z1616 64),Z4906,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2334,Z5589,Z2334,Z2334⟩⟩,⟨⟨(R u68 Z371 68),Z3385,Z6913,(R u68 Z371 68)⟩,⟨Z1110,Z4353,Z1110,Z1110⟩,⟨Z1803,Z5027,Z1803,Z1803⟩,⟨Z2447,Z5694,Z2447,Z2447⟩⟩,⟨⟨(R u68 Z589 68),Z3642,Z7146,(R u68 Z589 68)⟩,⟨(R u90 Z1320 90),Z4463,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z1973,Z5156,Z1973,Z1973⟩,⟨(R u53 Z2722 53),Z5862,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z722,Z3826,Z7339,Z722⟩,⟨Z1495,Z4582,Z1495,Z1495⟩,⟨(R u121 Z2125 121),Z5487,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6234,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2914 57),Z6318,(R u65 Z25 65)⟩,⟨Z749,Z3879,Z7428,Z749⟩,⟨(R u90 Z1537 90),Z4625,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5521,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z3206 u122 122) u128 128),(R Z6654 u108 108),(R u65 Z218 65)⟩,⟨(R u4 Z984 4),Z4138,Z7764,(R u4 Z984 4)⟩,⟨(R Z1654 u128 128),Z4966,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2380,Z5615,Z2380,Z2380⟩⟩,⟨⟨Z440,Z3469,Z6978,Z440⟩,⟨(R u87 Z1165 87),Z4388,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u68 Z1851 68),Z5092,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2560,Z5728,Z2560,Z2560⟩⟩,⟨⟨Z651,Z3707,Z7196,Z651⟩,⟨Z1373,Z4494,Z1373,Z1373⟩,⟨Z2012,Z5420,Z2012,Z2012⟩,⟨(R u117 Z2745 117),Z6006,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u121 Z2940 121),Z6418,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u78 Z785 78),Z3934,Z7465,(R u78 Z785 78)⟩,⟨Z1569,Z4676,Z1569,Z1569⟩,⟨Z2226,Z5541,Z2226,Z2226⟩⟩,⟨⟨Z281,(R u64 Z3273 64),Z6775,Z281⟩,⟨(R u53 Z1032 53),Z4169,Z7800,(R u53 Z1032 53)⟩,⟨Z1729,Z4986,Z1729,Z1729⟩,⟨Z2412,Z5642,Z2412,Z2412⟩⟩,⟨⟨Z514,Z3528,Z7037,Z514⟩,⟨Z1208,Z4420,Z1208,Z1208⟩,⟨(R u117 Z1913 117),Z5114,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2635,Z5767,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z694 78),Z3738,Z7250,(R u78 Z694 78)⟩,⟨(R u90 Z1422 90),Z4529,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2053,Z5439,Z2053,Z2053⟩,⟨(R u53 Z2762 53),Z6086,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u124 (R u121 Z3026 121) 124),Z6538,(R u4 Z152 4)⟩,⟨(R u1 Z823 1),Z4070,Z7614,(R u1 Z823 1)⟩,⟨Z1595,Z4708,Z1595,Z1595⟩,⟨(R Z2266 u60 60),Z5572,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u4 Z340 4),Z3352,Z6866,(R u4 Z340 4)⟩,⟨Z1088,Z4325,Z1088,Z1088⟩,⟨Z1773,Z5008,Z1773,Z1773⟩,⟨(R u112 Z2434 112),Z5668,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u4 Z554 4),Z3593,Z7128,(R u4 Z554 4)⟩,⟨(R u57 Z1248 57),Z4445,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1950,Z5138,Z1950,Z1950⟩,⟨(R u124 Z2697 124),Z5816,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z710,Z3787,Z7287,Z710⟩,⟨Z1455,Z4557,Z1455,Z1455⟩,⟨Z2079,Z5465,Z2079,Z2079⟩,⟨(R u53 Z2817 53),Z6174,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3105,Z6588,(R u68 Z170 68)⟩,⟨Z917,Z4100,Z7708,Z917⟩,⟨(R u64 Z1621 64),Z4910,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2345,Z5594,Z2345,Z2345⟩⟩,⟨⟨(R u68 Z378 68),Z3415,Z6920,(R u68 Z378 68)⟩,⟨Z1116,Z4361,Z1116,Z1116⟩,⟨Z1814,Z5034,Z1814,Z1814⟩,⟨(R u112 Z2489 112),Z5700,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨Z615,Z3651,Z7159,Z615⟩,⟨(R u90 Z1331 90),Z4467,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z1977,Z5163,Z1977,Z1977⟩,⟨(R u53 Z2727 53),Z5871,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z728,Z3831,Z7359,Z728⟩,⟨Z1499,Z4588,Z1499,Z1499⟩,⟨Z2136,Z5498,Z2136,Z2136⟩,⟨(R u64 Z2877 64),Z6258,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z2895,(R Z6274 u108 108),(R u1 Z12 1)⟩,⟨Z734,Z3840,Z7374,Z734⟩,⟨Z1515,Z4598,Z1515,Z1515⟩,⟨Z2149,Z5508,Z2149,Z2149⟩⟩,⟨⟨Z175,(R u121 (R u117 Z3136 117) 121),(R Z6610 u108 108),Z175⟩,⟨(R u87 Z950 87),Z4113,(R Z7736 u108 108),(R u87 Z950 87)⟩,⟨(R u64 Z1626 64),Z4917,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2354,Z5600,Z2354,Z2354⟩⟩,⟨⟨(R u1 Z392 1),Z3424,Z6929,(R u1 Z392 1)⟩,⟨Z1124,Z4368,Z1124,Z1124⟩,⟨(R u4 Z1822 4),Z5046,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u112 Z2504 112) u128 128),Z5709,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩⟩,⟨⟨(R Z623 u14 14),Z3677,Z7179,(R Z623 u14 14)⟩,⟨(R (R u90 Z1340 90) u122 122),Z4473,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z1995,Z5171,Z1995,Z1995⟩,⟨(R u53 Z2734 53),Z5966,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z2921 57),Z6334,(R u65 Z30 65)⟩,⟨Z754,Z3884,Z7440,Z754⟩,⟨(R u90 (R u78 Z1545 78) 90),Z4633,(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨Z2191,Z5527,Z2191,Z2191⟩⟩,⟨⟨(R Z249 u14 14),(R u64 Z3221 64),(R Z6678 u108 108),(R Z249 u14 14)⟩,⟨(R u68 Z999 68),Z4145,Z7778,(R u68 Z999 68)⟩,⟨Z1659,Z4973,Z1659,Z1659⟩,⟨(R u112 Z2385 112),Z5621,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u78 Z473 78),Z3488,Z6998,(R u78 Z473 78)⟩,⟨(R u87 Z1176 87),Z4398,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1865 u108 108),Z5098,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2584,Z5748,Z2584,Z2584⟩⟩,⟨⟨(R u78 Z683 78),Z3719,Z7211,(R u78 Z683 78)⟩,⟨Z1384,Z4508,Z1384,Z1384⟩,⟨Z2025,Z5426,Z2025,Z2025⟩,⟨(R u117 Z2751 117),Z6030,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R u121 Z2945 121) u122 122),Z6458,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u112 Z793 112),Z3954,Z7483,(R u112 Z793 112)⟩,⟨Z1583,Z4689,Z1583,Z1583⟩,⟨Z2234,Z5549,Z2234,Z2234⟩⟩,⟨⟨(R Z304 u23 23),Z3317,Z6823,(R Z304 u23 23)⟩,⟨(R u117 Z1058 117),Z4182,(R Z7823 u108 108),(R u117 Z1058 117)⟩,⟨Z1749,Z4992,Z1749,Z1749⟩,⟨Z2417,Z5649,Z2417,Z2417⟩⟩,⟨⟨Z531,Z3546,Z7056,Z531⟩,⟨(R u87 Z1213 87),Z4426,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z1933,Z5119,Z1933,Z1933⟩,⟨Z2663,Z5785,Z2663,Z2663⟩⟩,⟨⟨(R u78 Z699 78),Z3749,Z7259,(R u78 Z699 78)⟩,⟨(R u124 Z1430 124),Z4537,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u112 Z2061 112),Z5446,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u117 Z2783 117),Z6122,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R u121 Z3037 121),Z6548,(R u68 Z159 68)⟩,⟨Z859,Z4080,Z7644,Z859⟩,⟨Z1602,Z4718,Z1602,Z1602⟩,⟨Z2316,Z5579,Z2316,Z2316⟩⟩,⟨⟨(R u4 Z351 4),Z3373,Z6902,(R u4 Z351 4)⟩,⟨Z1099,Z4336,Z1099,Z1099⟩,⟨Z1788,Z5015,Z1788,Z1788⟩,⟨Z2439,Z5676,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z563 4),Z3613,Z7134,(R u4 Z563 4)⟩,⟨(R u121 Z1274 121),Z4451,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1962,Z5146,Z1962,Z1962⟩,⟨Z2705,Z5830,Z2705,Z2705⟩⟩,⟨⟨Z715,Z3800,Z7298,Z715⟩,⟨Z1470,Z4569,Z1470,Z1470⟩,⟨(R u57 Z2102 57),Z5475,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2835 117),Z6197,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2904,Z6294,(R u1 Z17 1)⟩,⟨Z740,Z3868,(R Z7389 u108 108),Z740⟩,⟨(R u78 Z1529 78),Z4605,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2156,Z5512,Z2156,Z2156⟩⟩,⟨⟨(R u1 Z187 1),Z3158,Z6630,(R u1 Z187 1)⟩,⟨Z967,Z4118,Z7745,Z967⟩,⟨Z1637,Z4953,Z1637,Z1637⟩,⟨(R (R Z2372 u14 14) u48 48),Z5606,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩⟩,⟨⟨(R u65 Z418 65),Z3441,Z6937,(R u65 Z418 65)⟩,⟨Z1128,Z4373,Z1128,Z1128⟩,⟨(R u4 Z1831 4),Z5052,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5716,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z629 78),Z3683,Z7184,(R u78 Z629 78)⟩,⟨Z1363,Z4480,Z1363,Z1363⟩,⟨Z2003,Z5183,Z2003,Z2003⟩,⟨(R u117 Z2738 117),Z5982,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z2928 57),Z6354,Z35⟩,⟨Z758,Z3891,Z7455,Z758⟩,⟨Z1556,Z4642,Z1556,Z1556⟩,⟨Z2198,Z5532,Z2198,Z2198⟩⟩,⟨⟨(R u78 Z262 78),(R Z3258 u128 128),Z6723,(R u78 Z262 78)⟩,⟨(R u68 Z1008 68),Z4156,Z7784,(R u68 Z1008 68)⟩,⟨(R u65 Z1694 65),Z4978,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z5627,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨(R u90 (R u78 Z485 78) 90),Z3495,Z7006,(R u90 (R u78 Z485 78) 90)⟩,⟨(R u87 Z1180 87),Z4406,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u53 Z1885 53),Z5103,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2607 u122 122),Z5757,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u78 Z687 78),Z3726,Z7228,(R u78 Z687 78)⟩,⟨Z1390,Z4513,Z1390,Z1390⟩,⟨Z2029,Z5431,Z2029,Z2029⟩,⟨(R u53 Z2755 53),Z6054,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z2999,Z6470,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u78 Z798 78),Z4050,Z7527,(R u78 Z798 78)⟩,⟨(R u87 Z1587 87),Z4696,(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨(R Z2238 u108 108),Z5554,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u87 Z321 87),Z3325,Z6848,(R u87 Z321 87)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4188,Z7849,(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1760,Z4998,Z1760,Z1760⟩,⟨Z2421,Z5659,Z2421,Z2421⟩⟩,⟨⟨Z541,Z3551,(R Z7077 u108 108),Z541⟩,⟨(R u87 Z1218 87),Z4432,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1942,Z5126,Z1942,Z1942⟩,⟨Z2669,Z5795,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z703 78),Z3776,Z7268,(R u78 Z703 78)⟩,⟨(R u124 (R u90 Z1435 90) 124),Z4546,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2066,Z5453,Z2066,Z2066⟩,⟨(R u117 Z2787 117),Z6138,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R u121 Z3041 121),Z6564,(R u68 Z163 68)⟩,⟨(R u90 Z895 90),Z4086,Z7670,(R u90 Z895 90)⟩,⟨(R u64 Z1613 64),Z4730,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2321,Z5586,Z2321,Z2321⟩⟩,⟨⟨(R u68 Z365 68),Z3380,Z6910,(R u68 Z365 68)⟩,⟨Z1103,Z4345,Z1103,Z1103⟩,⟨Z1797,Z5021,Z1797,Z1797⟩,⟨Z2444,Z5685,Z2444,Z2444⟩⟩,⟨⟨(R u68 Z577 68),Z3620,(R Z7140 u108 108),(R u68 Z577 68)⟩,⟨(R u121 Z1280 121),Z4456,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1969,Z5151,Z1969,Z1969⟩,⟨(R u124 Z2710 124),Z5855,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z719,Z3806,Z7335,Z719⟩,⟨Z1474,Z4574,Z1474,Z1474⟩,⟨(R u121 Z2119 121),Z5482,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6214 u108 108),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2909 u128 128),Z6310,(R u65 Z22 65)⟩,⟨Z746,Z3876,Z7423,Z746⟩,⟨(R u90 Z1533 90),Z4616,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2162,Z5517,Z2162,Z2162⟩⟩,⟨⟨(R u65 Z208 65),(R u64 Z3174 64),Z6638,(R u65 Z208 65)⟩,⟨(R u4 Z978 4),Z4134,Z7755,(R u4 Z978 4)⟩,⟨Z1644,Z4962,Z1644,Z1644⟩,⟨(R u112 Z2377 112),Z5611,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u65 Z430 65),Z3464,Z6942,(R u65 Z430 65)⟩,⟨(R u87 Z1161 87),Z4381,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u4 Z1837 4),Z5089,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5721,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z634 78),Z3690,Z7192,(R u78 Z634 78)⟩,⟨Z1369,Z4489,Z1369,Z1369⟩,⟨Z2008,Z5189,Z2008,Z2008⟩,⟨(R u117 Z2742 117),Z5996,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 Z2937 121),Z6402,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z781 u14 14) u48 48),Z3922,Z7461,(R (R Z781 u14 14) u48 48)⟩,⟨Z1563,Z4648,Z1563,Z1563⟩,⟨Z2210,Z5537,Z2210,Z2210⟩⟩,⟨⟨Z270,Z3263,Z6755,Z270⟩,⟨(R u68 Z1015 68),Z4165,Z7794,(R u68 Z1015 68)⟩,⟨Z1706,Z4982,Z1706,Z1706⟩,⟨(R u78 Z2393 78),Z5638,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨Z503,Z3503,(R Z7028 u108 108),Z503⟩,⟨(R Z1203 u23 23),Z4416,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u117 Z1907 117),Z5109,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2611 u122 122),Z5763,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u78 Z691 78),Z3733,Z7236,(R u78 Z691 78)⟩,⟨Z1394,Z4520,Z1394,Z1394⟩,⟨Z2034,Z5435,Z2034,Z2034⟩,⟨(R u53 Z2759 53),Z6074,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R u57 Z3013 57),Z6482,(R u4 Z149 4)⟩,⟨(R u112 Z804 112),Z4066,Z7574,(R u112 Z804 112)⟩,⟨Z1592,Z4704,Z1592,Z1592⟩,⟨Z2244,Z5562,Z2244,Z2244⟩⟩,⟨⟨Z334,Z3339,Z6859,Z334⟩,⟨Z1082,Z4320,Z1082,Z1082⟩,⟨Z1764,Z5004,Z1764,Z1764⟩,⟨(R u112 Z2431 112),Z5664,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z546,Z3585,Z7120,Z546⟩,⟨Z1228,Z4437,Z1228,Z1228⟩,⟨Z1947,Z5132,Z1947,Z1947⟩,⟨(R Z2691 u60 60),Z5809,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z707,Z3783,Z7279,Z707⟩,⟨Z1447,Z4553,Z1447,Z1447⟩,⟨Z2072,Z5458,Z2072,Z2072⟩,⟨(R u53 Z2807 53),Z6154,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128),Z6580,(R u68 Z167 68)⟩,⟨(R u90 Z905 90),Z4092,Z7701,(R u90 Z905 90)⟩,⟨Z1618,Z4907,Z1618,Z1618⟩,⟨Z2336,Z5590,Z2336,Z2336⟩⟩,⟨⟨(R u68 Z372 68),Z3388,Z6914,(R u68 Z372 68)⟩,⟨Z1113,Z4354,Z1113,Z1113⟩,⟨Z1805,Z5028,Z1805,Z1805⟩,⟨Z2453,Z5696,Z2453,Z2453⟩⟩,⟨⟨(R Z595 u108 108),Z3644,Z7148,(R Z595 u108 108)⟩,⟨(R u90 Z1325 90),Z4464,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z1974,Z5157,Z1974,Z1974⟩,⟨(R u53 Z2724 53),Z5864,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z723,Z3828,Z7340,Z723⟩,⟨Z1496,Z4584,Z1496,Z1496⟩,⟨(R u121 Z2126 121),Z5494,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2859,Z6238,Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2916 57),Z6322,(R u65 Z26 65)⟩,⟨Z750,Z3880,Z7430,Z750⟩,⟨(R u90 (R u78 Z1538 78) 90),Z4626,(R u90 (R u78 Z1538 78) 90),(R u90 (R u78 Z1538 78) 90)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5522,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3207 u122 122) u128 128),Z6658,(R u65 Z219 65)⟩,⟨(R u4 Z986 4),Z4139,Z7770,(R u4 Z986 4)⟩,⟨(R Z1655 u128 128),Z4967,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u78 Z2381 78),Z5616,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z3470,Z6979,(R (R Z461 u14 14) u26 26)⟩,⟨(R u87 Z1166 87),Z4389,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u68 Z1854 68),Z5093,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2576,Z5730,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z679 78),Z3708,(R Z7197 u108 108),(R u78 Z679 78)⟩,⟨Z1374,Z4496,Z1374,Z1374⟩,⟨Z2013,Z5421,Z2013,Z2013⟩,⟨(R u117 Z2747 117),(R Z6010 u108 108),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u121 Z2941 121),Z6422,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u78 Z786 78),Z3938,Z7470,(R u78 Z786 78)⟩,⟨Z1572,Z4677,Z1572,Z1572⟩,⟨Z2228,Z5542,Z2228,Z2228⟩⟩,⟨⟨Z290,(R u64 Z3279 64),Z6781,Z290⟩,⟨(R u53 Z1041 53),Z4172,(R Z7803 u108 108),(R u53 Z1041 53)⟩,⟨Z1734,Z4987,Z1734,Z1734⟩,⟨Z2413,Z5643,Z2413,Z2413⟩⟩,⟨⟨Z515,Z3530,Z7038,Z515⟩,⟨(R u87 Z1209 87),Z4421,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u117 Z1914 117),Z5115,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2639,Z5777,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z695 78),Z3739,(R Z7252 u108 108),(R u78 Z695 78)⟩,⟨(R u90 Z1423 90),Z4530,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2055 u48 48),Z5441,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2763 53),Z6102,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u124 (R u121 Z3027 121) 124),Z6540,(R u4 Z153 4)⟩,⟨(R u65 Z840 65),Z4072,Z7627,(R u65 Z840 65)⟩,⟨(R u87 Z1596 87),Z4713,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R (R Z2267 u48 48) u60 60),Z5573,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩⟩,⟨⟨(R u4 Z341 4),Z3353,Z6886,(R u4 Z341 4)⟩,⟨Z1090,Z4326,Z1090,Z1090⟩,⟨Z1776,Z5010,Z1776,Z1776⟩,⟨(R u112 Z2435 112),Z5670,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u4 Z555 4),Z3594,Z7129,(R u4 Z555 4)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4446,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1951,Z5139,Z1951,Z1951⟩,⟨(R u124 Z2700 124),Z5824,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z711,Z3789,Z7288,Z711⟩,⟨Z1459,Z4558,Z1459,Z1459⟩,⟨Z2083,Z5468,Z2083,Z2083⟩,⟨(R u53 Z2818 53),Z6182,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R u57 (R u53 Z3110 53) 57),Z6590,(R u68 Z171 68)⟩,⟨Z926,Z4101,Z7715,Z926⟩,⟨(R u64 Z1622 64),Z4911,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2346,Z5596,Z2346,Z2346⟩⟩,⟨⟨(R u68 Z379 68),Z3417,Z6923,(R u68 Z379 68)⟩,⟨Z1117,Z4362,Z1117,Z1117⟩,⟨Z1815,Z5035,Z1815,Z1815⟩,⟨(R u112 Z2495 112),Z5703,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨Z618,Z3671,(R Z7163 u108 108),Z618⟩,⟨(R (R u90 Z1336 90) u122 122),Z4468,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z1982,Z5164,Z1982,Z1982⟩,⟨(R u53 Z2728 53),Z5927,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z730,Z3833,Z7363,Z730⟩,⟨Z1500,Z4589,Z1500,Z1500⟩,⟨Z2138,Z5499,Z2138,Z2138⟩,⟨(R u64 Z2879 64),Z6260,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z2897,Z6277,(R u1 Z13 1)⟩,⟨Z737,Z3854,Z7379,Z737⟩,⟨(R (R Z1523 u14 14) u26 26),Z4600,(R (R Z1523 u14 14) u26 26),(R (R Z1523 u14 14) u26 26)⟩,⟨Z2151,Z5509,Z2151,Z2151⟩⟩,⟨⟨(R u1 Z176 1),(R u121 (R u117 Z3142 117) 121),Z6614,(R u1 Z176 1)⟩,⟨(R u87 Z954 87),Z4114,Z7738,(R u87 Z954 87)⟩,⟨Z1627,Z4919,Z1627,Z1627⟩,⟨Z2356,Z5602,Z2356,Z2356⟩⟩,⟨⟨(R u1 Z398 1),Z3425,Z6934,(R u1 Z398 1)⟩,⟨Z1125,Z4369,Z1125,Z1125⟩,⟨(R u4 Z1825 4),Z5047,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),Z5712,(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u78 Z626 78),Z3679,Z7180,(R u78 Z626 78)⟩,⟨Z1341,Z4474,Z1341,Z1341⟩,⟨Z1998,Z5179,Z1998,Z1998⟩,⟨(R u53 Z2735 53),Z5970,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2922 57),Z6338,(R u65 Z32 65)⟩,⟨Z755,Z3885,Z7449,Z755⟩,⟨(R u78 Z1546 78),Z4634,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2193,Z5528,Z2193,Z2193⟩⟩,⟨⟨(R Z250 u14 14),Z3237,(R Z6682 u108 108),(R Z250 u14 14)⟩,⟨(R u68 Z1002 68),Z4149,Z7779,(R u68 Z1002 68)⟩,⟨(R u1 Z1663 1),Z4974,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2386 112),Z5623,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),Z3489,Z7002,(R u90 (R u78 Z478 78) 90)⟩,⟨(R u87 Z1177 87),Z4402,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1871,Z5100,Z1871,Z1871⟩,⟨Z2585,Z5749,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z684 78),Z3721,Z7220,(R u78 Z684 78)⟩,⟨Z1385,Z4509,Z1385,Z1385⟩,⟨Z2026,Z5427,Z2026,Z2026⟩,⟨(R u117 Z2752 117),Z6034,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u57 Z2951 57),Z6460,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u112 Z794 112),Z3958,Z7486,(R u112 Z794 112)⟩,⟨(R u87 Z1584 87),Z4690,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2235,Z5550,Z2235,Z2235⟩⟩,⟨⟨(R Z307 u23 23),Z3319,Z6825,(R Z307 u23 23)⟩,⟨(R u117 Z1059 117),Z4184,Z7827,(R u117 Z1059 117)⟩,⟨Z1750,Z4993,Z1750,Z1750⟩,⟨Z2418,Z5652,Z2418,Z2418⟩⟩,⟨⟨Z532,Z3547,Z7065,Z532⟩,⟨(R u87 Z1215 87),Z4428,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1935,Z5121,Z1935,Z1935⟩,⟨Z2665,Z5788,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z700 78),Z3756,(R Z7260 u108 108),(R u78 Z700 78)⟩,⟨(R u90 Z1431 90),Z4538,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2062,Z5448,Z2062,Z2062⟩,⟨(R u117 Z2784 117),Z6130,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u121 Z3038 121),(R Z6550 u108 108),(R u68 Z160 68)⟩,⟨Z864,Z4081,Z7657,Z864⟩,⟨Z1606,Z4719,Z1606,Z1606⟩,⟨Z2318,Z5580,Z2318,Z2318⟩⟩,⟨⟨(R u4 Z352 4),Z3375,Z6905,(R u4 Z352 4)⟩,⟨Z1100,Z4337,Z1100,Z1100⟩,⟨Z1789,Z5017,Z1789,Z1789⟩,⟨Z2440,Z5678,Z2440,Z2440⟩⟩,⟨⟨(R u4 Z564 4),Z3614,Z7137,(R u4 Z564 4)⟩,⟨(R u121 Z1276 121),Z4452,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1963,Z5147,Z1963,Z1963⟩,⟨(R u124 Z2706 124),Z5833,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z716,Z3801,Z7300,Z716⟩,⟨Z1471,Z4570,Z1471,Z1471⟩,⟨(R u121 Z2112 121),Z5476,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6202,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2906 u128 128),Z6298,(R u1 Z18 1)⟩,⟨Z742,Z3873,Z7392,Z742⟩,⟨Z1530,Z4608,Z1530,Z1530⟩,⟨Z2157,Z5513,Z2157,Z2157⟩⟩,⟨⟨(R u65 Z202 65),(R u64 Z3170 64),Z6632,(R u65 Z202 65)⟩,⟨Z970,Z4120,(R Z7749 u108 108),Z970⟩,⟨Z1638,Z4954,Z1638,Z1638⟩,⟨(R (R Z2374 u14 14) u48 48),Z5607,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨(R u65 Z424 65),Z3445,Z6939,(R u65 Z424 65)⟩,⟨(R u87 Z1157 87),Z4374,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u4 Z1833 4),Z5053,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5717,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z631 78),Z3684,Z7185,(R u78 Z631 78)⟩,⟨Z1364,Z4481,Z1364,Z1364⟩,⟨Z2004,Z5185,Z2004,Z2004⟩,⟨(R u117 Z2739 117),Z5986,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 Z2929 57),Z6370,(R u4 (R u1 Z36 1) 4)⟩,⟨Z766,Z3892,(R Z7456 u108 108),Z766⟩,⟨Z1557,Z4644,Z1557,Z1557⟩,⟨Z2200,Z5533,Z2200,Z2200⟩⟩,⟨⟨(R u78 Z263 78),(R Z3259 u128 128),Z6733,(R u78 Z263 78)⟩,⟨(R u68 Z1010 68),Z4157,(R Z7787 u108 108),(R u68 Z1010 68)⟩,⟨(R u65 Z1698 65),Z4979,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z5628,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩⟩,⟨⟨Z493,Z3498,Z7013,Z493⟩,⟨(R u87 Z1181 87),Z4408,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u117 Z1900 117),Z5105,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2608 u122 122),Z5759,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u78 Z688 78),Z3727,Z7232,(R u78 Z688 78)⟩,⟨Z1391,Z4514,Z1391,Z1391⟩,⟨Z2030,Z5432,Z2030,Z2030⟩,⟨(R u53 Z2756 53),Z6062,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u57 Z3010 57),(R Z6474 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u112 (R u78 Z799 78) 112),Z4052,Z7536,(R u112 (R u78 Z799 78) 112)⟩,⟨(R u87 Z1588 87),Z4701,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R Z2239 u108 108),Z5555,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z322,Z3327,Z6852,Z322⟩,⟨(R u117 Z1067 117),Z4314,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1761,Z5000,Z1761,Z1761⟩,⟨(R u112 Z2428 112),Z5661,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z543,Z3574,Z7078,Z543⟩,⟨Z1223,Z4433,Z1223,Z1223⟩,⟨Z1944,Z5127,Z1944,Z1944⟩,⟨Z2670,Z5802,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z704 78),Z3778,Z7269,(R u78 Z704 78)⟩,⟨(R u124 (R u90 Z1436 90) 124),Z4548,(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨(R u112 Z2067 112),Z5454,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2788 117),Z6142,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u124 Z3087 124),Z6570,(R u68 Z164 68)⟩,⟨(R u90 Z899 90),Z4088,Z7674,(R u90 Z899 90)⟩,⟨Z1614,Z4731,Z1614,Z1614⟩,⟨Z2323,Z5587,Z2323,Z2323⟩⟩,⟨⟨(R u68 Z366 68),Z3382,Z6911,(R u68 Z366 68)⟩,⟨Z1104,Z4346,Z1104,Z1104⟩,⟨Z1799,Z5023,Z1799,Z1799⟩,⟨Z2445,Z5686,Z2445,Z2445⟩⟩,⟨⟨(R u68 Z580 68),Z3637,Z7141,(R u68 Z580 68)⟩,⟨(R u90 Z1315 90),Z4461,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z1971,Z5153,Z1971,Z1971⟩,⟨Z2715,Z5858,Z2715,Z2715⟩⟩,⟨⟨Z720,Z3808,Z7337,Z720⟩,⟨Z1476,Z4576,Z1476,Z1476⟩,⟨(R u121 Z2121 121),Z5484,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2846 117),Z6218,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2910 u128 128),Z6314,(R u65 Z23 65)⟩,⟨Z747,Z3877,Z7424,Z747⟩,⟨(R u78 Z1534 78),Z4617,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2180,Z5519,Z2180,Z2180⟩⟩,⟨⟨(R u65 Z212 65),Z3183,Z6642,(R u65 Z212 65)⟩,⟨(R u4 Z980 4),Z4136,(R Z7759 u108 108),(R u4 Z980 4)⟩,⟨Z1646,Z4964,Z1646,Z1646⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5612,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u65 Z431 65),Z3465,Z6943,(R u65 Z431 65)⟩,⟨(R u87 Z1163 87),Z4382,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u4 Z1838 4),Z5090,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5723,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z3691,Z7193,(R u78 Z635 78)⟩,⟨Z1370,Z4492,Z1370,Z1370⟩,⟨Z2010,Z5192,Z2010,Z2010⟩,⟨(R u117 Z2743 117),Z5998,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 Z2938 121),Z6410,(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z782 u14 14) u48 48),Z3926,(R Z7463 u108 108),(R (R Z782 u14 14) u48 48)⟩,⟨Z1565,Z4673,Z1565,Z1565⟩,⟨Z2212,Z5538,Z2212,Z2212⟩⟩,⟨⟨(R u78 Z274 78),(R u64 Z3266 64),Z6760,(R u78 Z274 78)⟩,⟨(R u68 Z1016 68),Z4166,Z7797,(R u68 Z1016 68)⟩,⟨Z1712,Z4983,Z1712,Z1712⟩,⟨(R u78 Z2394 78),Z5639,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨Z506,Z3505,Z7031,Z506⟩,⟨(R Z1206 u23 23),Z4417,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u117 Z1909 117),Z5110,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2623,Z5764,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z692 78),Z3735,Z7239,(R u78 Z692 78)⟩,⟨(R Z1419 u60 60),Z4521,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2046,Z5437,Z2046,Z2046⟩,⟨(R u53 Z2760 53),Z6078,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R u57 Z3014 57),Z6502,(R u4 Z150 4)⟩,⟨Z811,Z4068,Z7602,Z811⟩,⟨(R u87 Z1593 87),Z4705,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2246,Z5564,Z2246,Z2246⟩⟩,⟨⟨(R u4 Z335 4),Z3341,Z6860,(R u4 Z335 4)⟩,⟨Z1084,Z4321,Z1084,Z1084⟩,⟨Z1765,Z5006,Z1765,Z1765⟩,⟨(R u112 Z2432 112),Z5666,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u4 Z548 4),Z3589,(R Z7123 u108 108),(R u4 Z548 4)⟩,⟨Z1234,Z4438,Z1234,Z1234⟩,⟨Z1948,Z5134,Z1948,Z1948⟩,⟨(R Z2692 u60 60),Z5812,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z708,Z3784,Z7281,Z708⟩,⟨Z1450,Z4554,Z1450,Z1450⟩,⟨(R u112 Z2073 112),Z5460,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u53 Z2808 53),Z6158,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u124 (R (R Z3102 u108 108) u122 122) 124),(R Z6582 u108 108),(R u68 Z168 68)⟩,⟨(R u90 Z908 90),Z4097,Z7702,(R u90 Z908 90)⟩,⟨(R u64 Z1619 64),Z4908,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2342,Z5592,Z2342,Z2342⟩⟩,⟨⟨(R u68 Z373 68),Z3412,Z6915,(R u68 Z373 68)⟩,⟨Z1114,Z4355,Z1114,Z1114⟩,⟨Z1808,Z5030,Z1808,Z1808⟩,⟨(R u112 Z2482 112),Z5697,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z599,Z3645,Z7154,Z599⟩,⟨(R u90 Z1326 90),Z4465,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z1975,Z5159,Z1975,Z1975⟩,⟨(R u53 Z2725 53),Z5865,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z724,Z3829,Z7341,Z724⟩,⟨Z1497,Z4585,Z1497,Z1497⟩,⟨(R u121 Z2128 121),Z5495,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2865,Z6246,Z2865,Z2865⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2917 57),Z6326,(R u65 Z27 65)⟩,⟨Z751,Z3881,Z7431,Z751⟩,⟨(R u78 Z1540 78),Z4628,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2187 u122 122),Z5523,(R Z2187 u122 122),(R Z2187 u122 122)⟩⟩,⟨⟨Z225,(R Z3208 u128 128),Z6662,Z225⟩,⟨(R u4 Z987 4),Z4140,(R Z7771 u108 108),(R u4 Z987 4)⟩,⟨(R Z1656 u128 128),Z4968,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2382,Z5617,Z2382,Z2382⟩⟩,⟨⟨(R Z462 u14 14),Z3471,Z6992,(R Z462 u14 14)⟩,⟨(R u87 Z1169 87),Z4390,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u68 Z1857 68),Z5094,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2581,Z5731,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z680 78),Z3710,Z7198,(R u78 Z680 78)⟩,⟨Z1375,Z4497,Z1375,Z1375⟩,⟨Z2014,Z5422,Z2014,Z2014⟩,⟨(R u117 Z2748 117),Z6014,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩⟩,⟨⟨⟨Z88,(R u121 Z2942 121),Z6426,Z88⟩,⟨(R u78 Z787 78),Z3942,Z7471,(R u78 Z787 78)⟩,⟨Z1580,Z4685,Z1580,Z1580⟩,⟨Z2230,Z5543,Z2230,Z2230⟩⟩,⟨⟨Z296,(R u64 (R (R Z3285 u48 48) u60 60) 64),Z6787,Z296⟩,⟨(R u53 Z1043 53),Z4173,Z7804,(R u53 Z1043 53)⟩,⟨Z1743,Z4989,Z1743,Z1743⟩,⟨Z2414,Z5645,Z2414,Z2414⟩⟩,⟨⟨Z517,Z3531,Z7043,Z517⟩,⟨(R u87 Z1210 87),Z4422,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u117 Z1917 117),Z5116,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2649,Z5778,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z696 78),Z3741,Z7253,(R u78 Z696 78)⟩,⟨(R u124 (R u90 Z1424 90) 124),Z4532,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R Z2056 u48 48),Z5442,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2780 117),Z6106,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u124 (R u121 Z3028 121) 124),Z6542,(R u4 Z154 4)⟩,⟨(R u65 Z843 65),Z4073,Z7633,(R u65 Z843 65)⟩,⟨(R u87 Z1597 87),Z4714,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R (R Z2268 u48 48) u60 60),Z5575,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩⟩,⟨⟨(R u4 Z345 4),Z3355,Z6892,(R u4 Z345 4)⟩,⟨Z1093,Z4328,Z1093,Z1093⟩,⟨Z1779,Z5011,Z1779,Z1779⟩,⟨(R u112 Z2436 112),Z5671,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u4 Z557 4),Z3595,Z7130,(R u4 Z557 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4448,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z1954,Z5142,Z1954,Z1954⟩,⟨(R u124 Z2701 124),Z5826,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z712,Z3791,Z7290,Z712⟩,⟨Z1461,Z4560,Z1461,Z1461⟩,⟨(R u57 Z2086 57),Z5469,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2820 53),Z6186,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R u57 (R u53 Z3116 53) 57),Z6592,(R u68 Z172 68)⟩,⟨(R Z938 u23 23),Z4104,(R Z7723 u108 108),(R Z938 u23 23)⟩,⟨Z1623,Z4912,Z1623,Z1623⟩,⟨Z2347,Z5597,Z2347,Z2347⟩⟩,⟨⟨Z384,Z3418,Z6925,Z384⟩,⟨Z1119,Z4364,Z1119,Z1119⟩,⟨Z1816,Z5042,Z1816,Z1816⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),Z5704,(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩⟩,⟨⟨Z619,Z3672,Z7173,Z619⟩,⟨(R (R u90 Z1337 90) u122 122),Z4469,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z1984,Z5166,Z1984,Z1984⟩,⟨(R u53 Z2729 53),Z5954,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z731,Z3835,Z7364,Z731⟩,⟨Z1502,Z4590,Z1502,Z1502⟩,⟨Z2145,Z5501,Z2145,Z2145⟩,⟨Z2882,Z6262,Z2882,Z2882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2898,Z6278,(R u1 Z15 1)⟩,⟨Z738,Z3861,Z7384,Z738⟩,⟨(R u90 Z1527 90),Z4601,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2153,Z5510,Z2153,Z2153⟩⟩,⟨⟨(R u1 Z180 1),(R u121 (R u117 Z3148 117) 121),Z6618,(R u1 Z180 1)⟩,⟨(R u87 Z956 87),Z4116,(R Z7743 u108 108),(R u87 Z956 87)⟩,⟨Z1633,Z4920,Z1633,Z1633⟩,⟨Z2365,Z5603,Z2365,Z2365⟩⟩,⟨⟨(R u1 Z401 1),Z3427,Z6935,(R u1 Z401 1)⟩,⟨Z1126,Z4370,Z1126,Z1126⟩,⟨(R u4 Z1827 4),Z5049,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),Z5713,(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u78 Z627 78),Z3680,Z7181,(R u78 Z627 78)⟩,⟨Z1355,Z4476,Z1355,Z1355⟩,⟨Z2001,Z5181,Z2001,Z2001⟩,⟨(R u53 Z2736 53),Z5974,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2926 57),Z6342,(R u65 Z33 65)⟩,⟨Z756,Z3886,Z7450,Z756⟩,⟨Z1553,Z4636,Z1553,Z1553⟩,⟨Z2194,Z5530,Z2194,Z2194⟩⟩,⟨⟨(R Z254 u14 14),Z3256,Z6689,(R Z254 u14 14)⟩,⟨(R u68 Z1004 68),Z4150,(R Z7782 u108 108),(R u68 Z1004 68)⟩,⟨(R u65 Z1689 65),Z4975,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z5624,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩⟩,⟨⟨(R u78 Z479 78),Z3491,Z7003,(R u78 Z479 78)⟩,⟨(R u87 Z1178 87),Z4404,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u53 Z1874 53),Z5101,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2598,Z5752,Z2598,Z2598⟩⟩,⟨⟨(R u78 Z685 78),Z3722,Z7223,(R u78 Z685 78)⟩,⟨Z1388,Z4510,Z1388,Z1388⟩,⟨Z2027,Z5429,Z2027,Z2027⟩,⟨Z2753,Z6038,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u57 Z2952 57),Z6462,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u78 Z796 78),Z3966,Z7508,(R u78 Z796 78)⟩,⟨Z1585,Z4692,Z1585,Z1585⟩,⟨(R Z2236 u108 108),Z5551,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u87 Z315 87),Z3321,Z6839,(R u87 Z315 87)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4185,(R Z7833 u108 108),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1752,Z4994,Z1752,Z1752⟩,⟨Z2419,Z5653,Z2419,Z2419⟩⟩,⟨⟨Z538,Z3548,Z7074,Z538⟩,⟨(R u87 Z1216 87),Z4429,(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1937,Z5123,Z1937,Z1937⟩,⟨Z2666,Z5792,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z701 78),Z3763,Z7261,(R u78 Z701 78)⟩,⟨(R u90 Z1432 90),Z4540,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u112 Z2064 112),Z5450,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u117 Z2785 117),Z6132,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u121 Z3039 121),(R Z6552 u108 108),(R u68 Z161 68)⟩,⟨(R Z885 u26 26),Z4082,Z7661,(R Z885 u26 26)⟩,⟨Z1609,Z4720,Z1609,Z1609⟩,⟨Z2319,Z5582,Z2319,Z2319⟩⟩,⟨⟨(R u4 Z353 4),Z3376,Z6907,(R u4 Z353 4)⟩,⟨Z1101,Z4338,Z1101,Z1101⟩,⟨Z1792,Z5019,Z1792,Z1792⟩,⟨Z2441,Z5679,Z2441,Z2441⟩⟩,⟨⟨(R u4 Z566 4),Z3615,Z7138,(R u4 Z566 4)⟩,⟨(R u121 Z1277 121),Z4453,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1966,Z5148,Z1966,Z1966⟩,⟨(R u124 Z2707 124),Z5834,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z717,Z3803,Z7303,Z717⟩,⟨Z1472,Z4572,Z1472,Z1472⟩,⟨(R u121 Z2115 121),Z5477,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2843 117),Z6206,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2907 u128 128),Z6302,(R u65 Z20 65)⟩,⟨Z743,Z3874,Z7393,Z743⟩,⟨(R u90 Z1531 90),Z4613,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2160,Z5515,Z2160,Z2160⟩⟩,⟨⟨(R u65 Z206 65),(R u64 Z3171 64),(R Z6634 u108 108),(R u65 Z206 65)⟩,⟨(R u4 Z973 4),Z4130,Z7750,(R u4 Z973 4)⟩,⟨Z1640,Z4955,Z1640,Z1640⟩,⟨(R u112 Z2375 112),Z5608,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u65 Z427 65),Z3446,Z6940,(R u65 Z427 65)⟩,⟨(R u87 Z1158 87),Z4378,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u4 Z1834 4),Z5056,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5719,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z632 78),Z3686,Z7190,(R u78 Z632 78)⟩,⟨Z1366,Z4482,Z1366,Z1366⟩,⟨Z2005,Z5186,Z2005,Z2005⟩,⟨(R u117 Z2740 117),Z5990,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 Z2935 121),Z6378,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z779 u14 14),Z3898,Z7457,(R Z779 u14 14)⟩,⟨Z1559,Z4645,Z1559,Z1559⟩,⟨Z2207,Z5534,Z2207,Z2207⟩⟩,⟨⟨(R u78 Z268 78),(R Z3260 u128 128),Z6740,(R u78 Z268 78)⟩,⟨(R u68 Z1012 68),Z4158,(R Z7788 u108 108),(R u68 Z1012 68)⟩,⟨(R u65 Z1700 65),Z4980,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2391,Z5630,Z2391,Z2391⟩⟩,⟨⟨Z499,Z3500,Z7018,Z499⟩,⟨Z1182,Z4413,Z1182,Z1182⟩,⟨(R u117 Z1903 117),Z5106,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2609,Z5760,Z2609,Z2609⟩⟩,⟨⟨(R u78 Z689 78),Z3729,Z7234,(R u78 Z689 78)⟩,⟨Z1392,Z4516,Z1392,Z1392⟩,⟨Z2031,Z5433,Z2031,Z2031⟩,⟨(R u53 Z2757 53),Z6064,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u57 Z3011 57),Z6477,(R u4 Z144 4)⟩,⟨(R u112 (R u78 Z800 78) 112),Z4062,Z7548,(R u112 (R u78 Z800 78) 112)⟩,⟨Z1589,Z4702,Z1589,Z1589⟩,⟨(R Z2240 u108 108),Z5557,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u87 Z327 87),Z3331,Z6853,(R u87 Z327 87)⟩,⟨(R u117 Z1069 117),Z4317,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1762,Z5001,Z1762,Z1762⟩,⟨(R u112 Z2429 112),Z5662,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z544,Z3575,Z7079,Z544⟩,⟨Z1224,Z4434,Z1224,Z1224⟩,⟨Z1945,Z5128,Z1945,Z1945⟩,⟨Z2672,Z5805,Z2672,Z2672⟩⟩,⟨⟨Z705,Z3780,Z7274,Z705⟩,⟨(R u124 Z1438 124),Z4549,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u112 Z2070 112),Z5455,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 Z2789 117),Z6146,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128),Z6571,(R u68 Z165 68)⟩,⟨(R u90 Z901 90),Z4089,Z7675,(R u90 Z901 90)⟩,⟨(R u64 Z1615 64),Z4732,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2325,Z5588,Z2325,Z2325⟩⟩,⟨⟨(R u68 Z367 68),Z3384,(R Z6912 u108 108),(R u68 Z367 68)⟩,⟨Z1105,Z4352,Z1105,Z1105⟩,⟨Z1802,Z5025,Z1802,Z1802⟩,⟨Z2446,Z5693,Z2446,Z2446⟩⟩,⟨⟨(R u68 Z586 68),Z3641,Z7142,(R u68 Z586 68)⟩,⟨(R u90 Z1317 90),Z4462,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z1972,Z5155,Z1972,Z1972⟩,⟨(R u53 Z2721 53),Z5859,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z721,Z3823,(R Z7338 u108 108),Z721⟩,⟨Z1487,Z4581,Z1487,Z1487⟩,⟨(R u121 Z2123 121),Z5486,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6222,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2911 u128 128),Z6316,(R u65 Z24 65)⟩,⟨Z748,Z3878,Z7425,Z748⟩,⟨(R u78 Z1536 78),Z4620,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5520,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3205 u122 122) u128 128),Z6646,(R u65 Z214 65)⟩,⟨(R u4 Z982 4),Z4137,(R Z7760 u108 108),(R u4 Z982 4)⟩,⟨Z1649,Z4965,Z1649,Z1649⟩,⟨Z2379,Z5613,Z2379,Z2379⟩⟩,⟨⟨Z436,Z3467,Z6944,Z436⟩,⟨(R u87 Z1164 87),Z4386,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u68 Z1848 68),Z5091,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5724,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z641,Z3692,Z7195,Z641⟩,⟨Z1372,Z4493,Z1372,Z1372⟩,⟨Z2011,Z5418,Z2011,Z2011⟩,⟨(R u117 Z2744 117),Z6002,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u121 Z2939 121),Z6412,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z784 u14 14) u48 48),Z3930,Z7464,(R (R Z784 u14 14) u48 48)⟩,⟨Z1566,Z4674,Z1566,Z1566⟩,⟨Z2215,Z5540,Z2215,Z2215⟩⟩,⟨⟨Z277,(R u64 Z3268 64),Z6767,Z277⟩,⟨Z1023,Z4168,Z7799,Z1023⟩,⟨Z1717,Z4985,Z1717,Z1717⟩,⟨Z2401,Z5641,Z2401,Z2401⟩⟩,⟨⟨Z512,Z3527,Z7034,Z512⟩,⟨(R Z1207 u23 23),Z4418,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u117 Z1911 117),Z5111,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2634,Z5766,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z693 78),Z3737,Z7248,(R u78 Z693 78)⟩,⟨(R u90 Z1421 90),Z4524,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2052 u48 48),Z5438,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2761 53),(R Z6082 u108 108),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R u57 Z3015 57),Z6510,(R u4 Z151 4)⟩,⟨(R u1 Z814 1),Z4069,Z7608,(R u1 Z814 1)⟩,⟨(R u87 Z1594 87),Z4706,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R Z2264 u48 48),Z5565,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u4 Z339 4),Z3351,Z6865,(R u4 Z339 4)⟩,⟨Z1087,Z4324,Z1087,Z1087⟩,⟨Z1770,Z5007,Z1770,Z1770⟩,⟨(R u112 Z2433 112),Z5667,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u4 Z551 4),Z3591,Z7124,(R u4 Z551 4)⟩,⟨Z1235,Z4440,Z1235,Z1235⟩,⟨Z1949,Z5137,Z1949,Z1949⟩,⟨(R u124 Z2694 124),Z5813,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z709,Z3786,(R Z7284 u108 108),Z709⟩,⟨Z1452,Z4556,Z1452,Z1452⟩,⟨(R u112 Z2076 112),Z5462,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u53 Z2809 53),Z6170,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128),Z6586,(R u68 Z169 68)⟩,⟨Z913,Z4098,(R Z7707 u108 108),Z913⟩,⟨Z1620,Z4909,Z1620,Z1620⟩,⟨Z2344,Z5593,Z2344,Z2344⟩⟩,⟨⟨(R u68 Z377 68),Z3413,Z6917,(R u68 Z377 68)⟩,⟨Z1115,Z4356,Z1115,Z1115⟩,⟨Z1813,Z5032,Z1813,Z1813⟩,⟨(R u112 Z2484 112),Z5698,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z611,Z3647,(R Z7158 u108 108),Z611⟩,⟨(R u90 Z1328 90),Z4466,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z1976,Z5161,Z1976,Z1976⟩,⟨(R u53 Z2726 53),Z5868,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z725,Z3830,Z7353,Z725⟩,⟨Z1498,Z4586,Z1498,Z1498⟩,⟨Z2131,Z5497,Z2131,Z2131⟩,⟨(R u64 Z2876 64),Z6254,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u57 Z2918 57),(R Z6330 u108 108),(R u65 Z28 65)⟩,⟨Z752,Z3882,Z7434,Z752⟩,⟨(R u78 Z1542 78),Z4629,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5524,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩⟩,⟨⟨Z228,Z3211,Z6666,Z228⟩,⟨(R u4 Z989 4),Z4141,Z7772,(R u4 Z989 4)⟩,⟨(R Z1657 u128 128),Z4969,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u78 Z2383 78),Z5619,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z3472,Z6993,(R (R Z466 u14 14) u26 26)⟩,⟨(R u87 Z1172 87),Z4392,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u68 Z1860 68),Z5096,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2582,Z5741,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z681 78),Z3712,Z7199,(R u78 Z681 78)⟩,⟨Z1377,Z4505,Z1377,Z1377⟩,⟨Z2021,Z5423,Z2021,Z2021⟩,⟨(R u117 Z2749 117),Z6018,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u121 Z2943 121),(R Z6430 u108 108),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u112 (R u78 Z788 78) 112),Z3950,(R Z7479 u108 108),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u87 Z1581 87),Z4686,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2232,Z5546,Z2232,Z2232⟩⟩,⟨⟨(R Z302 u23 23),(R u64 (R (R Z3289 u48 48) u60 60) 64),Z6796,(R Z302 u23 23)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4176,Z7815,(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1744,Z4990,Z1744,Z1744⟩,⟨Z2415,Z5646,Z2415,Z2415⟩⟩,⟨⟨Z525,Z3533,(R Z7048 u108 108),Z525⟩,⟨(R u87 Z1211 87),Z4424,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1919,Z5117,Z1919,Z1919⟩,⟨Z2660,Z5781,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z697 78),Z3745,Z7254,(R u78 Z697 78)⟩,⟨(R u124 Z1427 124),Z4533,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u112 Z2058 112),Z5444,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u117 Z2781 117),Z6110,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u124 (R u121 Z3029 121) 124),Z6544,(R u4 Z155 4)⟩,⟨(R u65 Z849 65),Z4076,Z7634,(R u65 Z849 65)⟩,⟨Z1598,Z4716,Z1598,Z1598⟩,⟨Z2295,Z5576,Z2295,Z2295⟩⟩,⟨⟨(R u4 Z346 4),Z3357,Z6898,(R u4 Z346 4)⟩,⟨Z1097,Z4329,Z1097,Z1097⟩,⟨Z1782,Z5012,Z1782,Z1782⟩,⟨(R u112 Z2437 112),Z5672,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u4 Z560 4),Z3596,(R Z7132 u108 108),(R u4 Z560 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4449,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z1957,Z5143,Z1957,Z1957⟩,⟨(R u124 Z2703 124),Z5827,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z713,Z3792,Z7295,Z713⟩,⟨Z1464,Z4565,Z1464,Z1464⟩,⟨(R u57 Z2089 57),Z5471,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2833 117),Z6194,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R u57 (R u53 Z3122 53) 57),Z6602,(R u68 Z173 68)⟩,⟨(R Z940 u23 23),Z4105,Z7733,(R Z940 u23 23)⟩,⟨(R u64 Z1624 64),Z4913,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2348,Z5598,Z2348,Z2348⟩⟩,⟨⟨Z387,Z3420,Z6926,Z387⟩,⟨Z1122,Z4365,Z1122,Z1122⟩,⟨Z1817,Z5043,Z1817,Z1817⟩,⟨(R u112 (R Z2502 u108 108) 112),Z5707,(R u112 (R Z2502 u108 108) 112),(R u112 (R Z2502 u108 108) 112)⟩⟩,⟨⟨(R Z621 u14 14),Z3674,Z7176,(R Z621 u14 14)⟩,⟨(R (R u90 Z1338 90) u122 122),Z4470,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z1986,Z5168,Z1986,Z1986⟩,⟨(R u53 Z2731 53),Z5958,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z732,Z3837,Z7366,Z732⟩,⟨Z1504,Z4592,Z1504,Z1504⟩,⟨Z2147,Z5504,Z2147,Z2147⟩,⟨Z2891,Z6266,Z2891,Z2891⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40749 ok40749)
