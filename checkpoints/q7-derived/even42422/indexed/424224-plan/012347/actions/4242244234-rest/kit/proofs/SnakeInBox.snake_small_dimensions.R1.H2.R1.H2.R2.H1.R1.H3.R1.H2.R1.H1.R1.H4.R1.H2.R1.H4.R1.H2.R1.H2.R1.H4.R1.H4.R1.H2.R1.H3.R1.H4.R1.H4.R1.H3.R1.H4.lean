import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32901 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 202035) (lf 9023992073611324) (lf 3589)) (node (lf 32123999911) (lf 17347415701600) (lf 32123999911) (lf 32123999911)) (node (lf 6020121941324106766) (lf 17344989535276) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6597218146260130862) (lf 8316999112361992) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 46472841) (lf 197987) (lf 46472841) (lf 46472841)) (node (lf 16792832002196) (lf 7894101596861464) (lf 16792832002196) (lf 16792832002196)) (node (lf 108231) (lf 8740317266225206) (lf 108231) (lf 108231)) (node (lf 124531) (lf 8385584908751908) (lf 124531) (lf 124531))) (node (node (lf 96923) (lf 14594741413912) (lf 96923) (lf 96923)) (node (lf 25145726619) (lf 7471615056047134) (lf 25145726619) (lf 25145726619)) (node (lf 6345578553394901072) (lf 17349552955468) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 128635) (lf 7331290957248550) (lf 128635) (lf 128635))) (node (node (lf 14107824677) (lf 15416559452206) (lf 14107824677) (lf 14107824677)) (node (lf 13578310213) (lf 17067426214952) (lf 13578310213) (lf 13578310213)) (node (lf 60657319) (lf 16248963387475) (lf 60657319) (lf 60657319)) (node (lf 67494625) (lf 8386823469955120) (lf 67494625) (lf 67494625)))) (node (node (node (lf 18098693) (lf 219457) (lf 9023582441102416) (lf 18098693)) (node (lf 12869165) (lf 7892177451498520) (lf 12869165) (lf 12869165)) (node (lf 15187877453) (lf 8878992097569838) (lf 15187877453) (lf 15187877453)) (node (lf 17343766125) (lf 8174475721856014) (lf 17343766125) (lf 17343766125))) (node (node (lf 9716662359303172) (lf 207215) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 33201943223) (lf 17337741776920) (lf 33201943223) (lf 33201943223)) (node (lf 23368217) (lf 15418152491066) (lf 23368217) (lf 23368217)) (node (lf 66448115) (lf 8175440747327524) (lf 66448115) (lf 66448115))) (node (node (lf 49689) (lf 13425303909406) (lf 49689) (lf 49689)) (node (lf 66419387) (lf 8458014432464926) (lf 66419387) (lf 66419387)) (node (lf 120549) (lf 8883536441438320) (lf 120549) (lf 120549)) (node (lf 6849983639570143324) (lf 8315629286219818) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 16105367754402) (lf 16518894641206) (lf 16105367754402) (lf 16105367754402)) (node (lf 8106588688450694) (lf 17344989535272) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33481412297) (lf 6625950216243208) (lf 33481412297) (lf 33481412297)) (node (lf 211867) (lf 8389847126954032) (lf 211867) (lf 211867)))) (node (node (node (lf 70153) (lf 215373) (lf 70153) (lf 70153)) (node (lf 49114803) (lf 12527360038936) (lf 49114803) (lf 49114803)) (node (lf 59089609) (lf 8880641365023790) (lf 59089609) (lf 59089609)) (node (lf 15194169905) (lf 6625951826855956) (lf 15194169905) (lf 15194169905))) (node (node (lf 40185479) (lf 215971) (lf 40185479) (lf 40185479)) (node (lf 16255315497) (lf 21217955870) (lf 16255315497) (lf 16255315497)) (node (lf 38427) (lf 14183076239432) (lf 38427) (lf 38427)) (node (lf 65400551) (lf 8317002870458404) (lf 65400551) (lf 65400551))) (node (node (lf 10280714512909316) (lf 23396637736) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 25683648159) (lf 8741138678726686) (lf 25683648159) (lf 25683648159)) (node (lf 28627557) (lf 14522670142502) (lf 28627557) (lf 28627557)) (node (lf 9024618900871356) (lf 8597928898754602) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 89647) (lf 14595423774792) (lf 89647) (lf 89647)) (node (lf 31325523653) (lf 15416541862956) (lf 31325523653) (lf 31325523653)) (node (lf 62773995) (lf 6907837511914504) (lf 62773995) (lf 62773995)) (node (lf 218399) (lf 9020143246014520) (lf 218399) (lf 218399)))) (node (node (node (lf 9505146761122822) (lf 218453) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 64317093) (lf 8456226920750104) (lf 64317093) (lf 64317093)) (node (lf 29181184661) (lf 13768342933558) (lf 29181184661) (lf 29181184661)) (node (lf 34557254377) (lf 5992772710976548) (lf 34557254377) (lf 34557254377))) (node (node (lf 24870464137) (lf 21917356056) (lf 24870464137) (lf 24870464137)) (node (lf 16524801587) (lf 21226346526) (lf 16524801587) (lf 16524801587)) (node (lf 25475661) (lf 8881881805275208) (lf 25475661) (lf 25475661)) (node (lf 6777925769845846072) (lf 8174478943081510) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 15829951136902) (lf 26894700588) (lf 15829951136902) (lf 15829951136902)) (node (lf 31289) (lf 15416541862952) (lf 31289) (lf 31289)) (node (lf 62245541) (lf 15971284734000) (lf 62245541) (lf 62245541)) (node (lf 131713) (lf 9023439901874218) (lf 131713) (lf 131713))) (node (node (lf 14910508559) (lf 14596229081166) (lf 14910508559) (lf 14910508559)) (node (lf 20748875) (lf 26863505452) (lf 20748875) (lf 20748875)) (node (lf 16805829165) (lf 7331012052807688) (lf 16805829165) (lf 16805829165)) (node (lf 203051) (lf 8387374836385852) (lf 203051) (lf 203051))))) (node (node (node (node (lf 9735) (lf 213303) (lf 8317830993846334) (lf 9735)) (node (lf 25681546895) (lf 17349563185264) (lf 25681546895) (lf 25681546895)) (node (lf 32132931275) (lf 17345794844716) (lf 32132931275) (lf 32132931275)) (node (lf 63299303) (lf 8388192490790920) (lf 63299303) (lf 63299303))) (node (node (lf 107145) (lf 199017) (lf 107145) (lf 107145)) (node (lf 7664854567) (lf 13764316401688) (lf 7664854567) (lf 7664854567)) (node (lf 102039) (lf 8881879389356086) (lf 102039) (lf 102039)) (node (lf 8813030826419378) (lf 6626778608066596) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 29577262228) (lf 16518886776856) (lf 29577262228) (lf 29577262228)) (node (lf 8809175004832922) (lf 8878989950086174) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 34418833624) (lf 8741145121177678) (lf 34418833624) (lf 34418833624)) (node (lf 66451187) (lf 8597928361883686) (lf 66451187) (lf 66451187))) (node (node (lf 14105727497) (lf 17068648362030) (lf 14105727497) (lf 14105727497)) (node (lf 5840189336935760900) (lf 14595394670632) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 16270021193) (lf 17623916806252) (lf 16270021193) (lf 16270021193)) (node (lf 34559353569) (lf 7331429738380336) (lf 34559353569) (lf 34559353569)))) (node (node (node (lf 10228231) (lf 200005) (lf 9023997979191400) (lf 10228231)) (node (lf 15179471401) (lf 20412649496) (lf 15179471401) (lf 15179471401)) (node (lf 13040392777) (lf 8879266975478830) (lf 13040392777) (lf 13040392777)) (node (lf 15195755057) (lf 8175437794537486) (lf 15195755057) (lf 15195755057))) (node (node (lf 40184467) (lf 215409) (lf 40184467) (lf 40184467)) (node (lf 33199842983) (lf 8739900922829848) (lf 33199842983) (lf 33199842983)) (node (lf 65385173) (lf 7473268081597498) (lf 65385173) (lf 65385173)) (node (lf 65399525) (lf 9019865683750948) (lf 65399525) (lf 65399525))) (node (node (lf 26147) (lf 26213914654) (lf 26147) (lf 26147)) (node (lf 16545327) (lf 15414394394654) (lf 16545327) (lf 16545327)) (node (lf 120551) (lf 14527762571272) (lf 120551) (lf 120551)) (node (lf 6849877879488034876) (lf 6627329169190954) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 6588487205) (lf 15418152481827) (lf 6588487205) (lf 6588487205)) (node (lf 14112034313) (lf 16522768597032) (lf 14112034313) (lf 14112034313)) (node (lf 33483510473) (lf 8314800089090056) (lf 33483510473) (lf 33483510473)) (node (lf 206089) (lf 9023440707180592) (lf 206089) (lf 206089)))) (node (node (node (lf 9293627404848132) (lf 213327) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 63796915) (lf 14176633772056) (lf 63796915) (lf 63796915)) (node (lf 108115) (lf 8741140826210350) (lf 108115) (lf 108115)) (node (lf 6633810031208865840) (lf 6485626654315540) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 41758343) (lf 199555) (lf 41758343) (lf 41758343)) (node (lf 31748633) (lf 13765120643102) (lf 31748633) (lf 31748633)) (node (lf 113355) (lf 17069305272392) (lf 113355) (lf 113355)) (node (lf 126695) (lf 8319476771639332) (lf 126695) (lf 126695))) (node (node (lf 5298136284355380230) (lf 27691621416) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 13150432353438) (lf 8883525435584542) (lf 13150432353438) (lf 13150432353438)) (node (lf 30726757) (lf 14524550246442) (lf 30726757) (lf 30726757)) (node (lf 9024618093459644) (lf 7331841249937450) (lf 9024618093459644) (lf 9024618093459644))) (node (node (lf 8468586023) (lf 16519569137736) (lf 8468586023) (lf 8468586023)) (node (lf 31329718981) (lf 12806265531436) (lf 31329718981) (lf 31329718981)) (node (lf 65920747) (lf 6486037360566280) (lf 65920747) (lf 65920747)) (node (lf 204069) (lf 8177092699136056) (lf 204069) (lf 204069)))) (node (node (node (lf 45948551) (lf 218455) (lf 45948551) (lf 45948551)) (node (lf 64322233) (lf 7049401782529048) (lf 64322233) (lf 64322233)) (node (lf 8600134121530516) (lf 8458017653690422) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34557254321) (lf 7329778860313636) (lf 34557254321) (lf 34557254321))) (node (node (lf 14868143221908) (lf 11979106311192) (lf 14868143221908) (lf 14868143221908)) (node (lf 8471205403) (lf 16513910200350) (lf 8471205403) (lf 8471205403)) (node (lf 32815693) (lf 14596199980108) (lf 32815693) (lf 32815693)) (node (lf 34559355577) (lf 6626778876502054) (lf 34559355577) (lf 34559355577))) (node (node (lf 5513169417) (lf 30107549740) (lf 5513169417) (lf 5513169417)) (node (lf 29233) (lf 12806265531432) (lf 29233) (lf 29233)) (node (lf 8601235784829092) (lf 14318369022008) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 17346912865) (lf 6627329974497328) (lf 17346912865) (lf 17346912865))) (node (node (lf 23802500775) (lf 15421659725908) (lf 23802500775) (lf 23802500775)) (node (lf 14649955909) (lf 16519547359276) (lf 14649955909) (lf 14649955909)) (node (lf 17349582640356) (lf 9019861925654536) (lf 17349582640356) (lf 17349582640356)) (node (lf 212269) (lf 8317830725410876) (lf 212269) (lf 212269))))) (node (node (node (node (lf 75399) (lf 215355) (lf 8319481066606660) (lf 75399)) (node (lf 6697148857535630) (lf 10878089968664) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 16383207118022) (lf 17074673999916) (lf 16383207118022) (lf 16383207118022)) (node (lf 63299247) (lf 9023985094289416) (lf 63299247) (lf 63299247))) (node (node (lf 75283) (lf 209257) (lf 75283) (lf 75283)) (node (lf 8470160935) (lf 8458013627158552) (lf 8470160935) (lf 8470160935)) (node (lf 25473621) (lf 13768879804474) (lf 25473621) (lf 25473621)) (node (lf 16807938645) (lf 8174890991509540) (lf 16807938645) (lf 16807938645))) (node (node (lf 21381065870) (lf 21918928926) (lf 21381065870) (lf 21381065870)) (node (lf 96829) (lf 7894102402167838) (lf 96829) (lf 96829)) (node (lf 54885) (lf 8459670947676244) (lf 54885) (lf 54885)) (node (lf 128747) (lf 8317827772620838) (lf 128747) (lf 128747))) (node (node (lf 7931189803) (lf 13768365740086) (lf 7931189803) (lf 7931189803)) (node (lf 30657317570) (lf 28476217384) (lf 30657317570) (lf 30657317570)) (node (lf 6489413298765219912) (lf 5991532002289672) (lf 6489413298765219912) (lf 6489413298765219912)) (node (lf 201607) (lf 8598067143015472) (lf 201607) (lf 201607)))) (node (node (node (lf 39654023) (lf 209221) (lf 39654023) (lf 39654023)) (node (lf 63267503) (lf 13764315336728) (lf 63267503) (lf 63267503)) (node (lf 11829656495364168) (lf 8739491558756398) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 17343765097) (lf 8386818906552334) (lf 17343765097) (lf 17343765097))) (node (node (lf 55915157) (lf 199029) (lf 55915157) (lf 55915157)) (node (lf 8668436978558102) (lf 8740313239693336) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 59093657) (lf 8458842824288314) (lf 59093657) (lf 59093657)) (node (lf 8883537143515348) (lf 8175715625236516) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 91811) (lf 15419376713758) (lf 91811) (lf 91811)) (node (lf 16539167) (lf 7895476791712798) (lf 16539167) (lf 16539167)) (node (lf 124651) (lf 14522665423892) (lf 124651) (lf 124651)) (node (lf 34023009005) (lf 8597654020845610) (lf 34023009005) (lf 34023009005))) (node (node (lf 14641550885) (lf 17067437518906) (lf 14641550885) (lf 14641550885)) (node (lf 14112033289) (lf 17349552955432) (lf 14112033289) (lf 14112033289)) (node (lf 17073763371208) (lf 6485350165793800) (lf 17073763371208) (lf 17073763371208)) (node (lf 206095) (lf 8316454993688626) (lf 206095) (lf 206095)))) (node (node (node (lf 52761223) (lf 221519) (lf 52761223) (lf 52761223)) (node (lf 49640115) (lf 17062862805016) (lf 49640115) (lf 49640115)) (node (lf 124627) (lf 8883527583068206) (lf 124627) (lf 124627)) (node (lf 32409246417) (lf 8174888844025876) (lf 32409246417) (lf 32409246417))) (node (node (lf 78361) (lf 213919) (lf 78361) (lf 78361)) (node (lf 33468804761) (lf 15414394376222) (lf 33468804761) (lf 33468804761)) (node (lf 128723) (lf 8458432386473032) (lf 128723) (lf 128723)) (node (lf 17345866345) (lf 8601226628356132) (lf 17345866345) (lf 17345866345))) (node (node (lf 5299825684776764422) (lf 30115938344) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 33848893) (lf 19945512) (lf 33848893) (lf 33848893)) (node (lf 30722597) (lf 14527771484202) (lf 30722597) (lf 30722597)) (node (lf 67493567) (lf 8177090820087850) (lf 67493567) (lf 67493567))) (node (node (lf 8468059687) (lf 28496930892) (lf 8468059687) (lf 8468059687)) (node (lf 31329718921) (lf 17066889341996) (lf 31329718921) (lf 31329718921)) (node (lf 61707947) (lf 7330462296989704) (lf 61707947) (lf 61707947)) (node (lf 200999) (lf 9023441780922424) (lf 200999) (lf 200999)))) (node (node (node (lf 54353551) (lf 207763) (lf 54353551) (lf 54353551)) (node (lf 49629845) (lf 7893826718952472) (lf 49629845) (lf 49629845)) (node (lf 45591) (lf 14592978753590) (lf 45591) (lf 45591)) (node (lf 32407659185) (lf 6204153822991396) (lf 32407659185) (lf 32407659185))) (node (node (lf 15482395) (lf 13425302336536) (lf 15482395) (lf 15482395)) (node (lf 5660817894048289818) (lf 6556271619103774) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 66435797) (lf 15421642156108) (lf 66435797) (lf 66435797)) (node (lf 34559341241) (lf 9019316196368422) (lf 34559341241) (lf 34559341241))) (node (node (lf 14105727527) (lf 33328787500) (lf 14105727527) (lf 14105727527)) (node (lf 11267803498704944) (lf 15417615608872) (lf 11267803498704944) (lf 11267803498704944)) (node (lf 29150759) (lf 15971287879740) (lf 29150759) (lf 29150759)) (node (lf 33878641) (lf 8175442357940272) (lf 33878641) (lf 33878641))) (node (node (lf 25682075303) (lf 17070935568468) (lf 25682075303) (lf 25682075303)) (node (lf 11687544482993220) (lf 30089975852) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 33885115620) (lf 8316449356544008) (lf 33885115620) (lf 33885115620)) (node (lf 216367) (lf 8319479992864828) (lf 216367) (lf 216367))))) (node (node (node (node (lf 5509637) (lf 211265) (lf 8389851421921360) (lf 5509637)) (node (lf 8386960926002318) (lf 7047752515075096) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 16383071587470) (lf 7049404735319086) (lf 16383071587470) (lf 16383071587470)) (node (lf 62758575) (lf 8174063404992526) (lf 62758575) (lf 62758575))) (node (node (lf 47001235) (lf 197999) (lf 47001235) (lf 47001235)) (node (lf 5588619561984085014) (lf 14588952221720) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 25473609) (lf 8458018190561338) (lf 25473609) (lf 25473609)) (node (lf 13097123769010260) (lf 6627328363884580) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 13078081645710) (lf 13423693290526) (lf 13078081645710) (lf 13078081645710)) (node (lf 32799277) (lf 13765121708062) (lf 32799277) (lf 32799277)) (node (lf 58983) (lf 8883532683341908) (lf 58983) (lf 58983)) (node (lf 129661) (lf 6697148158074922) (lf 129661) (lf 129661))) (node (node (lf 5372024290913567754) (lf 14594749278262) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 60658375) (lf 33855412264) (lf 60658375) (lf 60658375)) (node (lf 6489413298765205544) (lf 5851894024521736) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 208131) (lf 8177091625394224) (lf 208131) (lf 208131)))) (node (node (node (lf 43851399) (lf 216393) (lf 43851399) (lf 43851399)) (node (lf 10770410849977362) (lf 16513104891928) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 32405562063) (lf 15416541878318) (lf 32405562063) (lf 32405562063)) (node (lf 17343765041) (lf 8389842563551246) (lf 17343765041) (lf 17343765041))) (node (node (lf 14430743) (lf 203659) (lf 14430743) (lf 14430743)) (node (lf 94777) (lf 8881875362824216) (lf 94777) (lf 94777)) (node (lf 47691) (lf 8741142436823098) (lf 47691) (lf 47691)) (node (lf 31780407) (lf 8316590553594916) (lf 31780407) (lf 31780407))) (node (node (lf 10276865685341188) (lf 17339227109406) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 50165431) (lf 8458839066191902) (lf 50165431) (lf 50165431)) (node (lf 124579) (lf 14525085546532) (lf 124579) (lf 124579)) (node (lf 34560400061) (lf 7331291494119466) (lf 34560400061) (lf 34560400061))) (node (node (lf 14645748269) (lf 26894702664) (lf 14645748269) (lf 14645748269)) (node (lf 5911824443228325896) (lf 13767268129836) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29153899) (lf 8314937528044552) (lf 29153899) (lf 29153899)) (node (lf 205077) (lf 6697974670850104) (lf 205077) (lf 205077)))) (node (node (node (lf 11279883) (lf 211285) (lf 11279883) (lf 11279883)) (node (lf 49637029) (lf 7048852026711064) (lf 49637029) (lf 49637029)) (node (lf 15725791765) (lf 7894105623393334) (lf 15725791765) (lf 15725791765)) (node (lf 32409244337) (lf 8316450967156756) (lf 32409244337) (lf 32409244337))) (node (node (lf 7656974857) (lf 221565) (lf 7656974857) (lf 7656974857)) (node (lf 8471737907) (lf 11978407434270) (lf 8471737907) (lf 8471737907)) (node (lf 128667) (lf 8458844703336520) (lf 128667) (lf 128667)) (node (lf 6777925770117435480) (lf 6626366559638566) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 31052353159) (lf 33337176104) (lf 31052353159) (lf 31052353159)) (node (lf 32305) (lf 32241637416) (lf 32305) (lf 32305)) (node (lf 61196997) (lf 16795916888106) (lf 61196997) (lf 61196997)) (node (lf 34425400510) (lf 8600952555753514) (lf 34425400510) (lf 34425400510))) (node (node (lf 14914706987) (lf 32263430220) (lf 14914706987) (lf 14914706987)) (node (lf 8177644761352328) (lf 14593515615276) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16805844525) (lf 9019312169836552) (lf 16805844525) (lf 16805844525)) (node (lf 208167) (lf 9020281221839932) (lf 208167) (lf 208167)))) (node (node (node (lf 14179607584390) (lf 217441) (lf 14179607584390) (lf 14179607584390)) (node (lf 12944004434068) (lf 7049676660438040) (lf 12944004434068) (lf 12944004434068)) (node (lf 111315) (lf 17341768308790) (lf 111315) (lf 111315)) (node (lf 8495820645179568) (lf 6907841270010916) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 41760403) (lf 21917374488) (lf 41760403) (lf 41760403)) (node (lf 25684698795) (lf 8878440194268190) (lf 25684698795) (lf 25684698795)) (node (lf 48719) (lf 16522768597068) (lf 48719) (lf 48719)) (node (lf 9024343486083256) (lf 8175441015762982) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 7663276581) (lf 13767291998254) (lf 7663276581) (lf 7663276581)) (node (lf 102083) (lf 24984450088) (lf 102083) (lf 102083)) (node (lf 61197991) (lf 16383604743228) (lf 61197991) (lf 61197991)) (node (lf 67500785) (lf 6909079831214128) (lf 67500785) (lf 67500785))) (node (node (lf 32128197295) (lf 16522790363232) (lf 32128197295) (lf 32128197295)) (node (lf 106063) (lf 14596199980076) (lf 106063) (lf 106063)) (node (lf 14926257711) (lf 6909211901459464) (lf 14926257711) (lf 14926257711)) (node (lf 201009) (lf 8390123615475772) (lf 201009) (lf 201009)))))) (node (node (node (node (node (lf 9733) (lf 205107) (lf 7331843934292030) (lf 9733)) (node (lf 25681548943) (lf 17347405463619) (lf 25681548943) (lf 25681548943)) (node (lf 6020685853485732878) (lf 15421642156076) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12885122300288046) (lf 8387367857063944) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 54861449) (lf 200035) (lf 54861449) (lf 54861449)) (node (lf 16792833575060) (lf 8457051554477080) (lf 16792833575060) (lf 16792833575060)) (node (lf 126675) (lf 8881054755629110) (lf 126675) (lf 126675)) (node (lf 30729779) (lf 8596691142857764) (lf 30729779) (lf 30729779))) (node (node (lf 96917) (lf 15415080173592) (lf 96917) (lf 96917)) (node (lf 33737762475) (lf 7893827524258846) (lf 33737762475) (lf 33737762475)) (node (lf 34553049809) (lf 17350626701388) (lf 34553049809) (lf 34553049809)) (node (lf 32831083) (lf 8175715893671974) (lf 32831083) (lf 32831083))) (node (node (lf 14103628297) (lf 15419380908078) (lf 14103628297) (lf 14103628297)) (node (lf 11427678725) (lf 17342305170472) (lf 11427678725) (lf 11427678725)) (node (lf 8671741968485542) (lf 16248990390376) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 34560406257) (lf 8597929704060976) (lf 34560406257) (lf 34560406257)))) (node (node (node (lf 18106885) (lf 220481) (lf 8390129521055848) (lf 18106885)) (node (lf 12869161) (lf 8455127409114136) (lf 12869161) (lf 12869161)) (node (lf 13040393801) (lf 7471892081439790) (lf 13040393801) (lf 13040393801)) (node (lf 15195757137) (lf 8315213211259918) (lf 15195757137) (lf 15195757137))) (node (node (lf 18977855382532) (lf 209263) (lf 18977855382532) (lf 18977855382532)) (node (lf 24878337687) (lf 7473263518194712) (lf 24878337687) (lf 24878337687)) (node (lf 31765017) (lf 16517668313146) (lf 31765017) (lf 31765017)) (node (lf 34022484709) (lf 8316178236731428) (lf 34022484709) (lf 34022484709))) (node (node (lf 18979) (lf 13765814292510) (lf 18979) (lf 18979)) (node (lf 129725) (lf 8739489411272734) (lf 129725) (lf 129725)) (node (lf 124645) (lf 14522662278152) (lf 124645) (lf 124645)) (node (lf 6849983639570143292) (lf 8597104265027626) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 31452649122) (lf 13770116599866) (lf 31452649122) (lf 31452649122)) (node (lf 102985) (lf 15421642156072) (lf 102985) (lf 102985)) (node (lf 33483510501) (lf 6907425195051016) (lf 33483510501) (lf 33483510501)) (node (lf 198921) (lf 8600953361059888) (lf 198921) (lf 198921)))) (node (node (node (lf 9808654857) (lf 216397) (lf 9808654857) (lf 9808654857)) (node (lf 48064147) (lf 12802238994456) (lf 48064147) (lf 48064147)) (node (lf 63283913) (lf 7895891256059950) (lf 63283913) (lf 63283913)) (node (lf 17343750705) (lf 6203876797598740) (lf 17343750705) (lf 17343750705))) (node (node (lf 48050839) (lf 217465) (lf 48050839) (lf 48050839)) (node (lf 16255315481) (lf 11978407432222) (lf 16255315481) (lf 16255315481)) (node (lf 63003) (lf 14595394672712) (lf 63003) (lf 63003)) (node (lf 65400503) (lf 8177090014781476) (lf 65400503) (lf 65400503))) (node (node (lf 59853474) (lf 24470383656) (lf 59853474) (lf 59853474)) (node (lf 50163375) (lf 8881876168130590) (lf 50163375) (lf 50163375)) (node (lf 30724709) (lf 14525086070822) (lf 30724709) (lf 30724709)) (node (lf 9024618900863164) (lf 9020141366966314) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 6589011495) (lf 15420049113160) (lf 6589011495) (lf 6589011495)) (node (lf 27030030985) (lf 16516057685036) (lf 27030030985) (lf 27030030985)) (node (lf 65919723) (lf 7330049980126216) (lf 65919723) (lf 65919723)) (node (lf 198949) (lf 8316593237949496) (lf 198949) (lf 198949)))) (node (node (node (lf 9505146765057546) (lf 210263) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 64317077) (lf 8737701899557912) (lf 64317077) (lf 64317077)) (node (lf 32939281045) (lf 7261748993757238) (lf 32939281045) (lf 32939281045)) (node (lf 32408720081) (lf 6203878945082404) (lf 32408720081) (lf 32408720081))) (node (node (lf 29173822089) (lf 26212323352) (lf 29173822089) (lf 29173822089)) (node (lf 8202769947) (lf 14177439078430) (lf 8202769947) (lf 8202769947)) (node (lf 32817757) (lf 8742243827507272) (lf 32817757) (lf 32817757)) (node (lf 34559356601) (lf 8315216432485414) (lf 34559356601) (lf 34559356601))) (node (node (lf 8104935922943110) (lf 51157036) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 33847865) (lf 16516057685032) (lf 33847865) (lf 33847865)) (node (lf 64342725) (lf 16246162642992) (lf 64342725) (lf 64342725)) (node (lf 17346916977) (lf 9023989657692202) (lf 17346916977) (lf 17346916977))) (node (node (lf 14914706959) (lf 15420862808142) (lf 14914706959) (lf 14914706959)) (node (lf 61710027) (lf 14183076237356) (lf 61710027) (lf 61710027)) (node (lf 6561611630829422636) (lf 8175436989231112) (lf 6561611630829422636) (lf 6561611630829422636)) (node (lf 204075) (lf 8598481070491708) (lf 204075) (lf 204075))))) (node (node (node (node (lf 9739) (lf 214327) (lf 9023442586228798) (lf 9739)) (node (lf 32128196263) (lf 17349571573872) (lf 32128196263) (lf 32128196263)) (node (lf 32132404935) (lf 16522768597036) (lf 32132404935) (lf 32132404935)) (node (lf 32409243343) (lf 8599298724896776) (lf 32409243343) (lf 32409243343))) (node (node (lf 107185) (lf 201065) (lf 107185) (lf 107185)) (node (lf 8470687271) (lf 7261744967225368) (lf 8470687271) (lf 8470687271)) (node (lf 126615) (lf 8742241411588150) (lf 126615) (lf 126615)) (node (lf 125557) (lf 6697147352768548) (lf 125557) (lf 125557))) (node (node (lf 81439) (lf 17068642594840) (lf 81439) (lf 81439)) (node (lf 8809175004828826) (lf 7049677465744414) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 34418833616) (lf 8881882610581582) (lf 34418833616) (lf 34418833616)) (node (lf 66451179) (lf 9020140830095398) (lf 66451179) (lf 66451179))) (node (node (lf 14107824649) (lf 17340704815150) (lf 14107824649) (lf 14107824649)) (node (lf 28506688194) (lf 15420031537192) (lf 28506688194) (lf 28506688194)) (node (lf 16270021161) (lf 6624438387743752) (lf 16270021161) (lf 16270021161)) (node (lf 17694793523424) (lf 8175854674803760) (lf 17694793523424) (lf 17694793523424)))) (node (node (node (lf 10231303) (lf 202053) (lf 9023586199198828) (lf 10231303)) (node (lf 29647405) (lf 11977602125848) (lf 29647405) (lf 29647405)) (node (lf 15187876425) (lf 7261747920015406) (lf 15187876425) (lf 15187876425)) (node (lf 17343766097) (lf 6697969033705486) (lf 17343766097) (lf 17343766097))) (node (node (lf 76435) (lf 216433) (lf 76435) (lf 76435)) (node (lf 25683644055) (lf 8880638412233752) (lf 25683644055) (lf 25683644055)) (node (lf 56994457) (lf 7895480549809210) (lf 56994457) (lf 56994457)) (node (lf 65399509) (lf 6697971986495524) (lf 65399509) (lf 65399509))) (node (node (lf 84643) (lf 14182426123294) (lf 84643) (lf 84643)) (node (lf 16545311) (lf 16513910216734) (lf 16545311) (lf 16545311)) (node (lf 124647) (lf 14311929716744) (lf 124647) (lf 124647)) (node (lf 6849983638762731580) (lf 6908804147998762) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 8200149547) (lf 15418170064954) (lf 8200149547) (lf 8200149547)) (node (lf 14114132549) (lf 17072526508072) (lf 14114132549) (lf 14114132549)) (node (lf 8742248285587656) (lf 9018487536109576) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 208137) (lf 7331017689952306) (lf 208137) (lf 208137)))) (node (node (node (lf 9293627408781830) (lf 215375) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 32664022707) (lf 14588952205336) (lf 32664022707) (lf 32664022707)) (node (lf 43603) (lf 8881878315614254) (lf 43603) (lf 43603)) (node (lf 6633810030940430384) (lf 6626364143719444) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 48053911) (lf 201607) (lf 48053911) (lf 48053911)) (node (lf 16255308313) (lf 21226344478) (lf 16255308313) (lf 16255308313)) (node (lf 128733) (lf 17344184227912) (lf 128733) (lf 128733)) (node (lf 126647) (lf 8389845516341284) (lf 126647) (lf 126647))) (node (node (lf 5299825684777029154) (lf 30089957411) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 16546361) (lf 23365965864) (lf 16546361) (lf 16546361)) (node (lf 28625477) (lf 14525087119402) (lf 28625477) (lf 28625477)) (node (lf 67499759) (lf 8176266186360874) (lf 67499759) (lf 67499759))) (node (node (lf 6589009423) (lf 17069324955720) (lf 6589009423) (lf 6589009423)) (node (lf 29178038921) (lf 24447577132) (lf 29178038921) (lf 29178038921)) (node (lf 62772939) (lf 6626774849970184) (lf 62772939) (lf 62772939)) (node (lf 207141) (lf 8319479455993912) (lf 207141) (lf 207141)))) (node (node (node (lf 54337159) (lf 210267) (lf 54337159) (lf 54337159)) (node (lf 48581269) (lf 12527365811224) (lf 48581269) (lf 48581269)) (node (lf 8599858840176788) (lf 8739492632498230) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32408707761) (lf 8174203796737060) (lf 32408707761) (lf 32408707761))) (node (node (lf 7612489329617032) (lf 13423691717656) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 5658706694147429402) (lf 17063668111390) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 59095765) (lf 15420836846668) (lf 59095765) (lf 59095765)) (node (lf 33484559065) (lf 7330466323521574) (lf 33484559065) (lf 33484559065))) (node (node (lf 14103629349) (lf 30089971244) (lf 14103629349) (lf 14103629349)) (node (lf 33845809) (lf 13768341875752) (lf 33845809) (lf 33845809)) (node (lf 118375) (lf 16246164740152) (lf 118375) (lf 118375)) (node (lf 33880689) (lf 6697698719199280) (lf 33880689) (lf 33880689))) (node (node (lf 25682075307) (lf 15421642156099) (lf 25682075307) (lf 25682075307)) (node (lf 14651005509) (lf 17069305270316) (lf 14651005509) (lf 14651005509)) (node (lf 17349582640356) (lf 6909074462504968) (lf 17349582640356) (lf 17349582640356)) (node (lf 216365) (lf 8388199470112828) (lf 216365) (lf 216365))))) (node (node (node (node (lf 99975) (lf 220475) (lf 9023168513626180) (lf 99975)) (node (lf 8386960926004390) (lf 6132958833949720) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 14321487285390) (lf 17349552955436) (lf 14321487285390) (lf 14321487285390)) (node (lf 32409231023) (lf 5992632319232014) (lf 32409231023) (lf 32409231023))) (node (node (lf 13380115) (lf 199021) (lf 13380115) (lf 13380115)) (node (lf 5586648824694721558) (lf 8739488605966360) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 23374409) (lf 7261749530628154) (lf 23374409) (lf 23374409)) (node (lf 13097123769017444) (lf 8315628480913444) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 25543128214) (lf 26213896222) (lf 25543128214) (lf 25543128214)) (node (lf 16021037) (lf 8457052359783454) (lf 16021037) (lf 16021037)) (node (lf 58981) (lf 8741145926484052) (lf 58981) (lf 58981)) (node (lf 128699) (lf 8390120662685734) (lf 128699) (lf 128699))) (node (node (lf 5370334616419582986) (lf 13770115551286) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 101959) (lf 30089975848) (lf 101959) (lf 101959)) (node (lf 6489413298765219880) (lf 6624850704607240) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 203659) (lf 7331842055243824) (lf 203659) (lf 203659)))) (node (node (node (lf 43848327) (lf 211273) (lf 43848327) (lf 43848327)) (node (lf 63005358) (lf 20421038104) (lf 63005358) (lf 63005358)) (node (lf 11829658509417544) (lf 8880229048160302) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 15195230801) (lf 9020137608869902) (lf 15195230801) (lf 15195230801))) (node (node (lf 55915157) (lf 200053) (lf 55915157) (lf 55915157)) (node (lf 8668024526163094) (lf 8881050729097240) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 65385161) (lf 8740317803096122) (lf 65385161) (lf 65385161)) (node (lf 126583) (lf 8316453114640420) (lf 126583) (lf 126583))) (node (node (lf 84517) (lf 16514593382430) (lf 84517) (lf 84517)) (node (lf 8471207455) (lf 8458426749328414) (lf 8471207455) (lf 8471207455)) (node (lf 120515) (lf 14522669618212) (lf 120515) (lf 120515)) (node (lf 34560404205) (lf 9019866489057322) (lf 34560404205) (lf 34560404205))) (node (node (lf 14645746219) (lf 17068651507770) (lf 14645746219) (lf 14645746219)) (node (lf 14114132489) (lf 17350626701352) (lf 14114132489) (lf 14114132489)) (node (lf 17074703682760) (lf 6626087655197704) (lf 17074703682760) (lf 17074703682760)) (node (lf 208143) (lf 9020142440708146) (lf 208143) (lf 208143)))) (node (node (node (lf 27017941639) (lf 203089) (lf 27017941639) (lf 27017941639)) (node (lf 48588453) (lf 17337741760536) (lf 48588453) (lf 48588453)) (node (lf 108179) (lf 7049680686969910) (lf 108179) (lf 108179)) (node (lf 32409246385) (lf 6627326216400916) (lf 32409246385) (lf 32409246385))) (node (node (lf 6565385) (lf 215421) (lf 6565385) (lf 6565385)) (node (lf 65368729) (lf 16513910198302) (lf 65368729) (lf 65368729)) (node (lf 108187) (lf 8739907365280840) (lf 108187) (lf 108187)) (node (lf 17345866297) (lf 9023439096567844) (lf 17345866297) (lf 17345866297))) (node (node (lf 24607805063) (lf 32255041576) (lf 24607805063) (lf 24607805063)) (node (lf 16544305) (lf 27669321768) (lf 16544305) (lf 16544305)) (node (lf 26511909) (lf 15971283161130) (lf 26511909) (lf 26511909)) (node (lf 65920703) (lf 8317828309491754) (lf 65920703) (lf 65920703))) (node (node (lf 6319525391) (lf 28505319500) (lf 6319525391) (lf 6319525391)) (node (lf 8177645701663940) (lf 17341768297516) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 121453) (lf 8174887233413128) (lf 121453) (lf 121453)) (node (lf 202023) (lf 6909218880781372) (lf 202023) (lf 202023)))) (node (node (node (lf 23529856647) (lf 211297) (lf 23529856647) (lf 23529856647)) (node (lf 64322213) (lf 8456776676568088) (lf 64322213) (lf 64322213)) (node (lf 60999) (lf 15417615620150) (lf 60999) (lf 60999)) (node (lf 34557239985) (lf 6485628801799204) (lf 34557239985) (lf 34557239985))) (node (node (lf 81563) (lf 13765812719640) (lf 81563) (lf 81563)) (node (lf 25685227187) (lf 7048852832017438) (lf 25685227187) (lf 25685227187)) (node (lf 113365) (lf 16521157978188) (lf 113365) (lf 113365)) (node (lf 33481405113) (lf 6626916315456550) (lf 33481405113) (lf 33481405113))) (node (node (lf 7661178377) (lf 33337176108) (lf 7661178377) (lf 7661178377)) (node (lf 99907) (lf 17066889341992) (lf 99907) (lf 99907)) (node (lf 62771943) (lf 16243057796668) (lf 62771943) (lf 62771943)) (node (lf 33878625) (lf 8316179847344176) (lf 33878625) (lf 33878625))) (node (node (lf 23802498703) (lf 17345813477460) (lf 23802498703) (lf 23802498703)) (node (lf 11688643994620996) (lf 32241653804) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 33885903588) (lf 8386818101245960) (lf 33885903588) (lf 33885903588)) (node (lf 219439) (lf 8389848737566780) (lf 219439) (lf 219439))))) (node (node (node (node (lf 9703941) (lf 213313) (lf 9023170124238928) (lf 9703941)) (node (lf 8386960790473870) (lf 10878098357272) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 107089) (lf 12530318601262) (lf 107089) (lf 107089)) (node (lf 8460704723606702) (lf 8314800894396430) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 7400970914441363) (lf 201071) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25684176563) (lf 15413589088280) (lf 25684176563) (lf 25684176563)) (node (lf 31769177) (lf 8739493169369146) (lf 31769177) (lf 31769177)) (node (lf 34022484723) (lf 6697697108586532) (lf 34022484723) (lf 34022484723))) (node (node (lf 15897) (lf 12528863702046) (lf 15897) (lf 15897)) (node (lf 21732013667372) (lf 7261745772531742) (lf 21732013667372) (lf 21732013667372)) (node (lf 58987) (lf 8742247048732768) (lf 58987) (lf 58987)) (node (lf 17346914925) (lf 6908254392180778) (lf 17346914925) (lf 17346914925))) (node (node (lf 5372024291182003210) (lf 15417633194038) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 52792967) (lf 15420836846632) (lf 52792967) (lf 52792967)) (node (lf 6489413298764681256) (lf 5992631513925640) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 209815) (lf 8317829114798128) (lf 209815) (lf 209815)))) (node (node (node (lf 43855495) (lf 218441) (lf 43855495) (lf 43855495)) (node (lf 10774259678340642) (lf 17062862802968) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 59089615) (lf 17065815611438) (lf 59089615) (lf 59089615)) (node (lf 15195218481) (lf 5992633124538388) (lf 15195218481) (lf 15195218481))) (node (node (lf 14433815) (lf 211321) (lf 14433815) (lf 14433815)) (node (lf 14970409) (lf 8742237385056280) (lf 14970409) (lf 14970409)) (node (lf 63069) (lf 8881879926227002) (lf 63069) (lf 63069)) (node (lf 31254071) (lf 9020278000614436) (lf 31254071) (lf 31254071))) (node (node (lf 10280714513697314) (lf 17343522076702) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 25684696735) (lf 8740314044999710) (lf 25684696735) (lf 25684696735)) (node (lf 100003) (lf 14527769911332) (lf 100003) (lf 100003)) (node (lf 34021431997) (lf 8175716430542890) (lf 34021431997) (lf 34021431997))) (node (node (lf 14645746213) (lf 14183098522696) (lf 14645746213) (lf 14645746213)) (node (lf 5912387942937561096) (lf 23373831212) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 28628523) (lf 6204150064894984) (lf 28628523) (lf 28628523)) (node (lf 206101) (lf 8175718309591096) (lf 206101) (lf 206101)))) (node (node (node (lf 73231) (lf 212309) (lf 73231) (lf 73231)) (node (lf 49637013) (lf 11977609993240) (lf 49637013) (lf 49637013)) (node (lf 6128983214411523140) (lf 8457055581008950) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34557255377) (lf 9020138414176276) (lf 34557255377) (lf 34557255377))) (node (node (lf 14955017) (lf 211867) (lf 14955017) (lf 14955017)) (node (lf 8471737899) (lf 12528165345310) (lf 8471737899) (lf 8471737899)) (node (lf 17209452237978) (lf 8881057171548232) (lf 17209452237978) (lf 17209452237978)) (node (lf 6777925770117435448) (lf 6696735304340518) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 12530342511750) (lf 33865660456) (lf 12530342511750) (lf 12530342511750)) (node (lf 33848881) (lf 33317476392) (lf 33848881) (lf 33848881)) (node (lf 61196965) (lf 17620550615082) (lf 61196965) (lf 61196965)) (node (lf 34425396414) (lf 9023165023965226) (lf 34425396414) (lf 34425396414))) (node (node (lf 14910510607) (lf 33337176140) (lf 14910510607) (lf 14910510607)) (node (lf 8177645701663880) (lf 15418152481836) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16806894157) (lf 6626912288924680) (lf 16806894157) (lf 16806894157)) (node (lf 214313) (lf 7331843665856572) (lf 214313) (lf 214313)))) (node (node (node (lf 73353) (lf 218465) (lf 73353) (lf 73353)) (node (lf 16792833582244) (lf 12802243720216) (lf 16792833582244) (lf 16792833582244)) (node (lf 111303) (lf 8880642438765622) (lf 111303) (lf 111303)) (node (lf 9023792654426288) (lf 7330053738222628) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 49102491) (lf 20421051928) (lf 49102491) (lf 49102491)) (node (lf 33738815155) (lf 6556821374921758) (lf 33738815155) (lf 33738815155)) (node (lf 48671) (lf 17072526508108) (lf 48671) (lf 48671)) (node (lf 8777846451450040) (lf 9019865952186406) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 6587435529) (lf 13770113454126) (lf 6587435529) (lf 6587435529)) (node (lf 104131) (lf 14593515615272) (lf 104131) (lf 104131)) (node (lf 62770887) (lf 16795921606716) (lf 62770887) (lf 62770887)) (node (lf 67500769) (lf 7331292299425840) (lf 67500769) (lf 67500769))) (node (node (lf 32124526223) (lf 17072537792608) (lf 32124526223) (lf 32124526223)) (node (lf 14919441935) (lf 15420836846636) (lf 14919441935) (lf 14919441935)) (node (lf 14925209135) (lf 7331424369671176) (lf 14925209135) (lf 14925209135)) (node (lf 203057) (lf 8601229849581628) (lf 203057) (lf 203057)))))) (node (node (node (node (node (lf 34309) (lf 208179) (lf 8176268870715454) (lf 34309)) (node (lf 32128196267) (lf 17347424090208) (lf 32128196267) (lf 32128196267)) (node (lf 6020685853485730830) (lf 16521157978156) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 63299307) (lf 8177086256685064) (lf 63299307) (lf 63299307))) (node (node (lf 54878863) (lf 202083) (lf 54878863) (lf 54878863)) (node (lf 93751) (lf 8738526533284888) (lf 93751) (lf 93751)) (node (lf 108183) (lf 8459666921144374) (lf 108183) (lf 108183)) (node (lf 64349875) (lf 9018903611069476) (lf 64349875) (lf 64349875))) (node (node (lf 113301) (lf 15419375140888) (lf 113301) (lf 113301)) (node (lf 6697975103968410) (lf 8456777481874462) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 17622442815696) (lf 8458845508642894) (lf 17622442815696) (lf 17622442815696)) (node (lf 32831035) (lf 8316453383075878) (lf 32831035) (lf 32831035))) (node (node (lf 7663276553) (lf 16518892544046) (lf 7663276553) (lf 7663276553)) (node (lf 5840188786643076100) (lf 26863505448) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 119401) (lf 16799283079276) (lf 119401) (lf 119401)) (node (lf 34560406241) (lf 9020142172272688) (lf 34560406241) (lf 34560406241)))) (node (node (node (lf 69127) (lf 222127) (lf 8601235755161704) (lf 69127)) (node (lf 29647407) (lf 8736602387921944) (lf 29647407) (lf 29647407)) (node (lf 15187877449) (lf 7894104549651502) (lf 15187877449) (lf 15187877449)) (node (lf 15195757105) (lf 6626775655276558) (lf 15195757105) (lf 15195757105))) (node (node (lf 18977856170500) (lf 211313) (lf 18977856170500) (lf 18977856170500)) (node (lf 33200369319) (lf 7895475986406424) (lf 33200369319) (lf 33200369319)) (node (lf 59093717) (lf 17067426224186) (lf 59093717) (lf 59093717)) (node (lf 34022484693) (lf 8386546981433380) (lf 34022484693) (lf 34022484693))) (node (node (lf 20003) (lf 13770109259806) (lf 20003) (lf 20003)) (node (lf 97855) (lf 8880226900676638) (lf 97855) (lf 97855)) (node (lf 117443) (lf 14525078206472) (lf 117443) (lf 117443)) (node (lf 6849983639570135100) (lf 9019316733239338) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 31455794850) (lf 14182433463354) (lf 31455794850) (lf 31455794850)) (node (lf 14112034373) (lf 16521157978152) (lf 14112034373) (lf 14112034373)) (node (lf 32407669449) (lf 7329637663262728) (lf 32407669449) (lf 32407669449)) (node (lf 200969) (lf 8390122004863024) (lf 200969) (lf 200969)))) (node (node (node (lf 9291426234108932) (lf 218445) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 63794867) (lf 13764315338776) (lf 63794867) (lf 63794867)) (node (lf 63292113) (lf 8458841213675566) (lf 63292113) (lf 63292113)) (node (lf 6633810031209926736) (lf 6626089265810452) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 41758355) (lf 219513) (lf 41758355) (lf 41758355)) (node (lf 14963225) (lf 12528165343262) (lf 14963225) (lf 14963225)) (node (lf 6237280849675981850) (lf 15420031539272) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 126707) (lf 8317827504185380) (lf 126707) (lf 126707))) (node (node (lf 85543) (lf 26894700584) (lf 85543) (lf 85543)) (node (lf 50163359) (lf 8742238190362654) (lf 50163359) (lf 50163359)) (node (lf 27576901) (lf 14523476500522) (lf 27576901) (lf 27576901)) (node (lf 9024618898766012) (lf 8316591358901290) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 6589011471) (lf 15420057501768) (lf 6589011471) (lf 6589011471)) (node (lf 31325523593) (lf 17065815596076) (lf 31325523593) (lf 31325523593)) (node (lf 62248651) (lf 8174474916549640) (lf 62248651) (lf 62248651)) (node (lf 199973) (lf 8317005554812984) (lf 199973) (lf 199973)))) (node (node (node (lf 9505146765057542) (lf 213335) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 49640101) (lf 8878439388961816) (lf 49640101) (lf 49640101)) (node (lf 8600134121530564) (lf 7472855227863094) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32408720049) (lf 6485353923890212) (lf 32408720049) (lf 32408720049))) (node (node (lf 12664958429320) (lf 21917358104) (lf 12664958429320) (lf 12664958429320)) (node (lf 16524801579) (lf 14589757511710) (lf 16524801579) (lf 16524801579)) (node (lf 24422989) (lf 8882981316911176) (lf 24422989) (lf 24422989)) (node (lf 33485083321) (lf 9018903879504934) (lf 33485083321) (lf 33485083321))) (node (node (lf 6587436581) (lf 28496930860) (lf 6587436581) (lf 6587436581)) (node (lf 31281) (lf 17065815596072) (lf 31281) (lf 31281)) (node (lf 64342693) (lf 16246163167282) (lf 64342693) (lf 64342693)) (node (lf 17346916961) (lf 6626917657633840) (lf 17346916961) (lf 17346916961))) (node (node (lf 5442533085787212814) (lf 17070130262094) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 31461054146) (lf 14595394670636) (lf 31461054146) (lf 31461054146)) (node (lf 34020383467) (lf 8316174478635016) (lf 34020383467) (lf 34020383467)) (node (lf 207147) (lf 9020693538703420) (lf 207147) (lf 207147))))) (node (node (node (node (lf 34323) (lf 219447) (lf 8177094309748804) (lf 34323)) (node (lf 32123997839) (lf 17350645315704) (lf 32123997839) (lf 32123997839)) (node (lf 27836386959) (lf 17072526508076) (lf 27836386959) (lf 27836386959)) (node (lf 32409243311) (lf 9021511193108488) (lf 32409243311) (lf 32409243311))) (node (node (lf 54878857) (lf 202089) (lf 54878857) (lf 54878857)) (node (lf 7664848407) (lf 7472851201331224) (lf 7664848407) (lf 7664848407)) (node (lf 16934037458070) (lf 8882978900992054) (lf 16934037458070) (lf 16934037458070)) (node (lf 16807945813) (lf 6908253586874404) (lf 16807945813) (lf 16807945813))) (node (node (lf 16530959) (lf 17339225536536) (lf 16530959) (lf 16530959)) (node (lf 8809037429298330) (lf 12803049026590) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 34418831568) (lf 8882982122217550) (lf 34418831568) (lf 34418831568)) (node (lf 66451131) (lf 7331840713066534) (lf 66451131) (lf 66451131))) (node (node (lf 5334235587691431944) (lf 17343526271022) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 30654171842) (lf 16519547359272) (lf 30654171842) (lf 30654171842)) (node (lf 15194165801) (lf 7328125834763272) (lf 15194165801) (lf 15194165801)) (node (lf 197891) (lf 8316592164207664) (lf 197891) (lf 197891)))) (node (node (node (lf 10235399) (lf 204101) (lf 9023998516062316) (lf 10235399)) (node (lf 29647401) (lf 12527360036888) (lf 29647401) (lf 29647401)) (node (lf 15192072781) (lf 7472854154121262) (lf 15192072781) (lf 15192072781)) (node (lf 17343766065) (lf 8175712672446478) (lf 17343766065) (lf 17343766065))) (node (node (lf 55913107) (lf 218023) (lf 55913107) (lf 55913107)) (node (lf 6697699689188502) (lf 7895888303269912) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 59093705) (lf 8739905486232634) (lf 59093705) (lf 59093705)) (node (lf 66448101) (lf 6909078220601380) (lf 66448101) (lf 66448101))) (node (node (lf 85667) (lf 14594742986782) (lf 85667) (lf 85667)) (node (lf 16543279) (lf 17063668127774) (lf 16543279) (lf 16543279)) (node (lf 118467) (lf 14522663851022) (lf 118467) (lf 118467)) (node (lf 34560407285) (lf 8175441552633898) (lf 34560407285) (lf 34560407285))) (node (node (lf 14642600491) (lf 15418152486458) (lf 14642600491) (lf 14642600491)) (node (lf 10890807817) (lf 17347405463592) (lf 10890807817) (lf 10890807817)) (node (lf 17074703682788) (lf 5992768952880136) (lf 17074703682788) (lf 17074703682788)) (node (lf 197903) (lf 8316180115779634) (lf 197903) (lf 197903)))) (node (node (node (lf 9293627408781828) (lf 216399) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 32664020627) (lf 15413589071896) (lf 32664020627) (lf 32664020627)) (node (lf 109267) (lf 8742240337846318) (lf 109267) (lf 109267)) (node (lf 32409246441) (lf 6626776460582932) (lf 32409246441) (lf 32409246441))) (node (node (lf 48049799) (lf 211325) (lf 48049799) (lf 48049799)) (node (lf 48590489) (lf 14177439076382) (lf 48590489) (lf 48590489)) (node (lf 113307) (lf 7473269960645704) (lf 113307) (lf 113307)) (node (lf 127609) (lf 9023164218658852) (lf 127609) (lf 127609))) (node (node (lf 5299825134215644166) (lf 30107549736) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 16546353) (lf 24441804840) (lf 16546353) (lf 16546353)) (node (lf 28625445) (lf 14525355555882) (lf 28625445) (lf 28625445)) (node (lf 67499711) (lf 8317003675764778) (lf 67499711) (lf 67499711))) (node (node (lf 14911036967) (lf 17344202864712) (lf 14911036967) (lf 14911036967)) (node (lf 31325522569) (lf 15417615608876) (lf 31325522569) (lf 31325522569)) (node (lf 62772907) (lf 6697143594672136) (lf 62772907) (lf 62772907)) (node (lf 208165) (lf 9023166903013432) (lf 208165) (lf 208165)))) (node (node (node (lf 45956751) (lf 212315) (lf 45956751) (lf 45956751)) (node (lf 64320165) (lf 7260508016634904) (lf 64320165) (lf 64320165)) (node (lf 8600133718083732) (lf 8880230121902134) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34557252305) (lf 8314941286140964) (lf 34557252305) (lf 34557252305))) (node (node (lf 14868143221896) (lf 12528862129176) (lf 14868143221896) (lf 14868143221896)) (node (lf 5660817894048293930) (lf 17338547066910) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 66437853) (lf 16520352668748) (lf 66437853) (lf 66437853)) (node (lf 33484559033) (lf 8174891259944998) (lf 33484559033) (lf 33484559033))) (node (node (lf 7663276583) (lf 30115938348) (lf 7663276583) (lf 7663276583)) (node (lf 66105) (lf 24447577128) (lf 66105) (lf 66105)) (node (lf 29151847) (lf 14526165583932) (lf 29151847) (lf 29151847)) (node (lf 33880673) (lf 6908804953305136) (lf 33880673) (lf 33880673))) (node (node (lf 23802500751) (lf 15421668114516) (lf 23802500751) (lf 23802500751)) (node (lf 14654151237) (lf 17344184225836) (lf 14654151237) (lf 14654151237)) (node (lf 32274502884) (lf 7331286930716680) (lf 32274502884) (lf 32274502884)) (node (lf 210223) (lf 8599305704218684) (lf 210223) (lf 210223))))) (node (node (node (node (lf 99987) (lf 203069) (lf 9023443391535172) (lf 99987)) (node (lf 8385998717799566) (lf 6414433812757528) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 16383207117966) (lf 17350626701356) (lf 16383207117966) (lf 16383207117966)) (node (lf 62772911) (lf 6485213532145678) (lf 62772911) (lf 62772911))) (node (node (lf 39660179) (lf 203117) (lf 39660179) (lf 39660179)) (node (lf 5588619561984091174) (lf 8880226095370264) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 31765077) (lf 7472855764734010) (lf 31765077) (lf 31765077)) (node (lf 13096848487663700) (lf 8597103459721252) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 25543128206) (lf 21918930974) (lf 25543128206) (lf 25543128206)) (node (lf 32799291) (lf 8738527338591262) (lf 32799291) (lf 32799291)) (node (lf 51779) (lf 8881883415887956) (lf 51779) (lf 51779)) (node (lf 65922747) (lf 6486041923969066) (lf 65922747) (lf 65922747))) (node (node (lf 5372024291182269986) (lf 26220206134) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 20746823) (lf 32241653800) (lf 20746823) (lf 20746823)) (node (lf 6489131342348980264) (lf 7328538151626760) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 205711) (lf 8176266991667248) (lf 205711) (lf 205711)))) (node (node (node (lf 52236935) (lf 213321) (lf 52236935) (lf 52236935)) (node (lf 91699) (lf 14588952203288) (lf 91699) (lf 91699)) (node (lf 30253883081) (lf 14179586578478) (lf 30253883081) (lf 30253883081)) (node (lf 15195230769) (lf 8175850111400974) (lf 15195230769) (lf 15195230769))) (node (node (lf 109205) (lf 205173) (lf 109205) (lf 109205)) (node (lf 8668436978551958) (lf 8459662894612504) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 56988313) (lf 8881055292500026) (lf 56988313) (lf 56988313)) (node (lf 31780467) (lf 8386821859342372) (lf 31780467) (lf 31780467))) (node (node (lf 6050564613) (lf 16518888349726) (lf 6050564613) (lf 6050564613)) (node (lf 25684700847) (lf 8880639217540126) (lf 25684700847) (lf 25684700847)) (node (lf 120483) (lf 14523474927652) (lf 120483) (lf 120483)) (node (lf 34560404189) (lf 6697972791801898) (lf 34560404189) (lf 34560404189))) (node (node (lf 8200149541) (lf 17342315427898) (lf 8200149541) (lf 8200149541)) (node (lf 14116229641) (lf 12530312829996) (lf 14116229641) (lf 14116229641)) (node (lf 17074703681736) (lf 7329775102217224) (lf 17074703681736) (lf 17074703681736)) (node (lf 198933) (lf 8316592432643122) (lf 198933) (lf 198933)))) (node (node (node (lf 52769417) (lf 206161) (lf 52769417) (lf 52769417)) (node (lf 48588437) (lf 6415533324393496) (lf 48588437) (lf 48588437)) (node (lf 109141) (lf 12806270252086) (lf 109141) (lf 109141)) (node (lf 34557255401) (lf 8316176089247764) (lf 34557255401) (lf 34557255401))) (node (node (lf 6564361) (lf 217469) (lf 6564361) (lf 6564361)) (node (lf 33334586520) (lf 17063668109342) (lf 33334586520) (lf 33334586520)) (node (lf 128715) (lf 8880644854684744) (lf 128715) (lf 128715)) (node (lf 16271069753) (lf 6204154091426854) (lf 16271069753) (lf 16271069753))) (node (node (lf 31052357287) (lf 32263430184) (lf 31052357287) (lf 31052357287)) (node (lf 32313) (lf 28476201000) (lf 32313) (lf 32313)) (node (lf 62247653) (lf 16246161070122) (lf 62247653) (lf 62247653)) (node (lf 64872127) (lf 9021515756511274) (lf 64872127) (lf 64872127))) (node (node (lf 14910510631) (lf 30107549772) (lf 14910510631) (lf 14910510631)) (node (lf 7614145052117128) (lf 13768878748716) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16806894187) (lf 8315624722817032) (lf 16806894187) (lf 16806894187)) (node (lf 204071) (lf 7331431348993084) (lf 204071) (lf 204071)))) (node (node (node (lf 27829018247) (lf 213345) (lf 27829018247) (lf 27829018247)) (node (lf 64322197) (lf 8738251655375896) (lf 64322197) (lf 64322197)) (node (lf 60951) (lf 16517131442230) (lf 60951) (lf 60951)) (node (lf 9023792654438608) (lf 6626366291203108) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 79507) (lf 13770107686936) (lf 79507) (lf 79507)) (node (lf 25685227179) (lf 7893277768440862) (lf 25685227179) (lf 25685227179)) (node (lf 129757) (lf 17070915889228) (lf 129757) (lf 129757)) (node (lf 9024343486091480) (lf 6627328632320038) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 14107824679) (lf 33865660460) (lf 14107824679) (lf 14107824679)) (node (lf 35395) (lf 17341768297512) (lf 35395) (lf 35395)) (node (lf 64869095) (lf 16246165788732) (lf 64869095) (lf 64869095)) (node (lf 33874529) (lf 9019867294363696) (lf 33874529) (lf 33874529))) (node (node (lf 32124526247) (lf 16522781974624) (lf 32124526247) (lf 32124526247)) (node (lf 11688645606021706) (lf 33317492780) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 122479) (lf 8597924335351816) (lf 122479) (lf 122479)) (node (lf 220463) (lf 8600954971672636) (lf 220463) (lf 220463))))) (node (node (node (node (lf 18092549) (lf 215361) (lf 8390126299830352) (lf 18092549)) (node (lf 90673) (lf 7258858749180952) (lf 90673) (lf 90673)) (node (lf 10892384841) (lf 7893829671742510) (lf 10892384841) (lf 10892384841)) (node (lf 123505) (lf 6626088460504078) (lf 123505) (lf 123505))) (node (node (lf 76309) (lf 203119) (lf 76309) (lf 76309)) (node (lf 24878343847) (lf 16513104910360) (lf 24878343847) (lf 24878343847)) (node (lf 25473561) (lf 8880230658773050) (lf 25473561) (lf 25473561)) (node (lf 65399539) (lf 6908803342692388) (lf 65399539) (lf 65399539))) (node (node (lf 25443865) (lf 13424767036446) (lf 25443865) (lf 25443865)) (node (lf 96955) (lf 7472852006637598) (lf 96955) (lf 96955)) (node (lf 6381115388755739682) (lf 8882984538136672) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17346914877) (lf 7330466860392490) (lf 17346914877) (lf 17346914877))) (node (node (lf 31590276779) (lf 15419383005238) (lf 31590276779) (lf 31590276779)) (node (lf 60661447) (lf 16520352668712) (lf 60661447) (lf 60661447)) (node (lf 33483510503) (lf 6203737748031496) (lf 33483510503) (lf 33483510503)) (node (lf 215971) (lf 8388197859500080) (lf 215971) (lf 215971)))) (node (node (node (lf 52252295) (lf 211277) (lf 52252295) (lf 52252295)) (node (lf 10774259140674578) (lf 17337741758488) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 63283919) (lf 17340694566958) (lf 63283919) (lf 63283919)) (node (lf 17343763025) (lf 6203739358644244) (lf 17343763025) (lf 17343763025))) (node (node (lf 40185491) (lf 213369) (lf 40185491) (lf 40185491)) (node (lf 14970393) (lf 8882974874460184) (lf 14970393) (lf 14970393)) (node (lf 47643) (lf 8742241948459066) (lf 47643) (lf 47643)) (node (lf 31247927) (lf 7331840444631076) (lf 31247927) (lf 31247927))) (node (node (lf 5263725831013024772) (lf 42752040) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50165423) (lf 8881051534403614) (lf 50165423) (lf 50165423)) (node (lf 8530729332999330) (lf 16246159497252) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 34019326653) (lf 8316453919946794) (lf 34019326653) (lf 34019326653))) (node (node (lf 10562741395806762) (lf 14183106911304) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 5912387943877871624) (lf 14179586563116) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29152811) (lf 6485625043702792) (lf 29152811) (lf 29152811)) (node (lf 210207) (lf 8316455798995000) (lf 210207) (lf 210207)))) (node (node (node (lf 10615537167) (lf 214357) (lf 10615537167) (lf 10615537167)) (node (lf 64322227) (lf 7471064494922776) (lf 64322227) (lf 64322227)) (node (lf 6128138514200037396) (lf 8738530559816758) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34557255345) (lf 8317000722974740) (lf 34557255345) (lf 34557255345))) (node (node (lf 20574972553) (lf 11222520970264) (lf 20574972553) (lf 20574972553)) (node (lf 8202774059) (lf 12803044300830) (lf 8202774059) (lf 8202774059)) (node (lf 113245) (lf 8459669337063496) (lf 113245) (lf 113245)) (node (lf 6777925770117427256) (lf 6907841538446374) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 15829952974498) (lf 33874049064) (lf 15829952974498) (lf 15829952974498)) (node (lf 66111) (lf 33855395880) (lf 66111) (lf 66111)) (node (lf 64346853) (lf 14524551819312) (lf 64346853) (lf 64346853)) (node (lf 34424347838) (lf 8390121199556650) (lf 34424347838) (lf 34424347838))) (node (node (lf 8468057615) (lf 33865660492) (lf 8468057615) (lf 8468057615)) (node (lf 8177645701662856) (lf 16517668303916) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16806894125) (lf 7330599735944200) (lf 16806894125) (lf 16806894125)) (node (lf 197931) (lf 8176268602279996) (lf 197931) (lf 197931)))) (node (node (node (lf 90767) (lf 220075) (lf 90767) (lf 90767)) (node (lf 16792833582228) (lf 7260782894543896) (lf 16792833582228) (lf 16792833582228)) (node (lf 126681) (lf 7895892329801782) (lf 126681) (lf 126681)) (node (lf 9023792653377712) (lf 8174478674646052) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 49100435) (lf 26212341784) (lf 49100435) (lf 49100435)) (node (lf 25684694683) (lf 7049402587835422) (lf 25684694683) (lf 25684694683)) (node (lf 115297) (lf 17347405463628) (lf 115297) (lf 115297)) (node (lf 9024343482937528) (lf 6697972254930982) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 14105727525) (lf 26218108974) (lf 14105727525) (lf 14105727525)) (node (lf 100933) (lf 15418152481832) (lf 100933) (lf 100933)) (node (lf 62770855) (lf 17620555333692) (lf 62770855) (lf 62770855)) (node (lf 67498737) (lf 8175717235849264) (lf 67498737) (lf 67498737))) (node (node (lf 25681548967) (lf 17072526508099) (lf 25681548967) (lf 25681548967)) (node (lf 14918913551) (lf 16520352668716) (lf 14918913551) (lf 14918913551)) (node (lf 12885191691914318) (lf 8175849306094600) (lf 12885191691914318) (lf 12885191691914318)) (node (lf 197939) (lf 9023442317793340) (lf 197939) (lf 197939)))))) (node (node (node (node (node (lf 5639) (lf 210231) (lf 8177093504442430) (lf 5639)) (node (lf 32123999887) (lf 17074693664880) (lf 32123999887) (lf 32123999887)) (node (lf 6020685853350202382) (lf 17070915889196) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 32409245359) (lf 8317823746088968) (lf 32409245359) (lf 32409245359))) (node (node (lf 90761) (lf 209251) (lf 90761) (lf 90761)) (node (lf 8470687283) (lf 8879264022688792) (lf 8470687283) (lf 8470687283)) (node (lf 126663) (lf 8741141899952182) (lf 126663) (lf 126663)) (node (lf 64874163) (lf 6486041118662692) (lf 64874163) (lf 64874163))) (node (node (lf 113341) (lf 16514591809560) (lf 113341) (lf 113341)) (node (lf 8809175004832938) (lf 8738252460682270) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 30256771280) (lf 8459670142369870) (lf 30256771280) (lf 30256771280)) (node (lf 129787) (lf 8386822127777830) (lf 129787) (lf 129787))) (node (node (lf 14107828777) (lf 17065826906158) (lf 14107828777) (lf 14107828777)) (node (lf 5840189336398889988) (lf 14183076237352) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 15194181161) (lf 17623895038035) (lf 15194181161) (lf 15194181161)) (node (lf 34560402145) (lf 6909217270168624) (lf 34560402145) (lf 34560402145)))) (node (node (node (lf 3936775) (lf 198981) (lf 9023448223373416) (lf 3936775)) (node (lf 12868137) (lf 8877339877325848) (lf 12868137) (lf 12868137)) (node (lf 15192072783) (lf 8738529486074926) (lf 15192072783) (lf 15192072783)) (node (lf 15195755089) (lf 8174888038719502) (lf 15195755089) (lf 15195755089))) (node (node (lf 40184467) (lf 213361) (lf 40184467) (lf 40184467)) (node (lf 25683650215) (lf 8458425944022040) (lf 25683650215) (lf 25683650215)) (node (lf 56994505) (lf 17342305179706) (lf 56994505) (lf 56994505)) (node (lf 66450165) (lf 8597653215539236) (lf 66450165) (lf 66450165))) (node (node (lf 22051) (lf 21918947358) (lf 22051) (lf 22051)) (node (lf 16545335) (lf 14589757528094) (lf 16545335) (lf 16545335)) (node (lf 117411) (lf 14311926571016) (lf 117411) (lf 117411)) (node (lf 6849983639568037948) (lf 8315766725174314) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 16105367754402) (lf 14594750326842) (lf 16105367754402) (lf 16105367754402)) (node (lf 14114132551) (lf 17070915889192) (lf 14114132551) (lf 14114132551)) (node (lf 33481411273) (lf 8174062599686152) (lf 33481411273) (lf 33481411273)) (node (lf 201993) (lf 8601228238968880) (lf 201993) (lf 201993)))) (node (node (node (lf 9293625257364484) (lf 210255) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 49112723) (lf 20421040152) (lf 49112723) (lf 49112723)) (node (lf 16522794081480) (lf 8459665847402542) (lf 16522794081480) (lf 16522794081480)) (node (lf 6633810031209914416) (lf 6204151675507732) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 48049811) (lf 221561) (lf 48049811) (lf 48049811)) (node (lf 31748649) (lf 12803044298782) (lf 31748649) (lf 31748649)) (node (lf 113363) (lf 16519547361352) (lf 113363) (lf 113363)) (node (lf 64874167) (lf 9021514951204900) (lf 64874167) (lf 64874167))) (node (node (lf 7394316839) (lf 51157032) (lf 7394316839) (lf 7394316839)) (node (lf 50159263) (lf 8882975679766558) (lf 50159263) (lf 50159263)) (node (lf 27576869) (lf 14523744937002) (lf 27576869) (lf 27576869)) (node (lf 8918858818762940) (lf 9020278805920810) (lf 8918858818762940) (lf 8918858818762940))) (node (node (lf 14911036971) (lf 16519560749128) (lf 14911036971) (lf 14911036971)) (node (lf 31327621829) (lf 17340694551596) (lf 31327621829) (lf 31327621829)) (node (lf 62248619) (lf 8315212405953544) (lf 62248619) (lf 62248619)) (node (lf 202021) (lf 9020693001832504) (lf 202021) (lf 202021)))) (node (node (node (lf 41754247) (lf 214359) (lf 41754247) (lf 41754247)) (node (lf 49640085) (lf 6556820569615384) (lf 49640085) (lf 49640085)) (node (lf 7755433910044820) (lf 7895067696074806) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557254353) (lf 6626091413294116) (lf 34557254353) (lf 34557254353))) (node (node (lf 14863981684872) (lf 26212325400) (lf 14863981684872) (lf 14863981684872)) (node (lf 8471209515) (lf 15414394378270) (lf 8471209515) (lf 8471209515)) (node (lf 32815701) (lf 8883531072729160) (lf 32815701) (lf 32815701)) (node (lf 34559355625) (lf 6486041387098150) (lf 34559355625) (lf 34559355625))) (node (node (lf 7661178405) (lf 28505319468) (lf 7661178405) (lf 7661178405)) (node (lf 66109) (lf 17340694551592) (lf 66109) (lf 66109)) (node (lf 60132005) (lf 14525090789432) (lf 60132005) (lf 60132005)) (node (lf 33880697) (lf 6697286402335792) (lf 33880697) (lf 33880697))) (node (node (lf 5444222897855679502) (lf 17345008171086) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 10891859525) (lf 15420031537196) (lf 10891859525) (lf 10891859525)) (node (lf 34020383461) (lf 8597649457442824) (lf 34020383461) (lf 34020383461)) (node (lf 208171) (lf 8177093236006972) (lf 208171) (lf 208171))))) (node (node (node (node (lf 4650039322884967428) (lf 210235) (lf 8317831799152708) (lf 4650039322884967428)) (node (lf 32128196239) (lf 10878088920088) (lf 32128196239) (lf 32128196239)) (node (lf 32132404879) (lf 17347405463596) (lf 32132404879) (lf 32132404879)) (node (lf 63299279) (lf 8319473013542920) (lf 63299279) (lf 63299279))) (node (node (lf 27963497608) (lf 207209) (lf 27963497608) (lf 27963497608)) (node (lf 15986880039) (lf 7895063669542936) (lf 15986880039) (lf 15986880039)) (node (lf 111193) (lf 8883528656810038) (lf 111193) (lf 111193)) (node (lf 16808995413) (lf 7330466055086116) (lf 16808995413) (lf 16808995413))) (node (node (lf 5155429569463331854) (lf 17343520503832) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8809174868251802) (lf 7471889933956126) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 52837) (lf 8883531878035534) (lf 52837) (lf 52837)) (node (lf 128755) (lf 8177090283216934) (lf 128755) (lf 128755))) (node (node (lf 5335924988247821320) (lf 13425310200886) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 15696547384002) (lf 17069305270312) (lf 15696547384002) (lf 15696547384002)) (node (lf 16267907625) (lf 8383657005292552) (lf 16267907625) (lf 16267907625)) (node (lf 199555) (lf 8386960908909616) (lf 199555) (lf 199555)))) (node (node (node (lf 37556871) (lf 206149) (lf 37556871) (lf 37556871)) (node (lf 10703752285149224) (lf 12802238992408) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 15192072777) (lf 7895066622332974) (lf 15192072777) (lf 15192072777)) (node (lf 15195742769) (lf 8316450161850382) (lf 15195742769) (lf 15195742769))) (node (node (lf 78485) (lf 219505) (lf 78485) (lf 78485)) (node (lf 8668436978558118) (lf 8458838260885528) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 65389273) (lf 7895892866672698) (lf 65389273) (lf 65389273)) (node (lf 66448085) (lf 7331290688813092) (lf 66448085) (lf 66448085))) (node (node (lf 87715) (lf 15415081746462) (lf 87715) (lf 87715)) (node (lf 16543263) (lf 17338547083294) (lf 16543263) (lf 16543263)) (node (lf 118435) (lf 14525079779342) (lf 118435) (lf 118435)) (node (lf 34560407277) (lf 8316179042037802) (lf 34560407277) (lf 34560407277))) (node (node (lf 8199099941) (lf 15419384053818) (lf 8199099941) (lf 8199099941)) (node (lf 14116229701) (lf 17074673999912) (lf 14116229701) (lf 14116229701)) (node (lf 16524007557320) (lf 6203875186985992) (lf 16524007557320) (lf 16524007557320)) (node (lf 203023) (lf 8175717504284722) (lf 203023) (lf 203023)))) (node (node (node (lf 40178311) (lf 218447) (lf 40178311) (lf 40178311)) (node (lf 8527424342803602) (lf 16513104893976) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 108227) (lf 8882977827250222) (lf 108227) (lf 108227)) (node (lf 34557255405) (lf 6697145205284884) (lf 34557255405) (lf 34557255405))) (node (node (lf 6414433838244998) (lf 212349) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 65368759) (lf 14589757509662) (lf 65368759) (lf 65368759)) (node (lf 108235) (lf 7895482428857416) (lf 108235) (lf 108235)) (node (lf 16271600233) (lf 8390120394250276) (lf 16271600233) (lf 16271600233))) (node (node (lf 5299825683971458054) (lf 30089971240) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 32317) (lf 26862442536) (lf 32317) (lf 32317)) (node (lf 30722629) (lf 14526160865322) (lf 30722629) (lf 30722629)) (node (lf 67497663) (lf 9020691122784298) (lf 67497663) (lf 67497663))) (node (node (lf 14911036943) (lf 27700010060) (lf 14911036943) (lf 14911036943)) (node (lf 31327621769) (lf 16517131430956) (lf 31327621769) (lf 31327621769)) (node (lf 65918635) (lf 6908249828777992) (lf 65918635) (lf 65918635)) (node (lf 197927) (lf 8601229312710712) (lf 197927) (lf 197927)))) (node (node (node (lf 54345359) (lf 218459) (lf 54345359) (lf 54345359)) (node (lf 64320149) (lf 7471614250740760) (lf 64320149) (lf 64320149)) (node (lf 61017) (lf 14180660320310) (lf 61017) (lf 61017)) (node (lf 34557252273) (lf 9018628733160484) (lf 34557252273) (lf 34557252273))) (node (node (lf 14868143220872) (lf 13424765463576) (lf 14868143220872) (lf 14868143220872)) (node (lf 5660817894048293914) (lf 6415534129699870) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 115421) (lf 17344989535308) (lf 115421) (lf 115421)) (node (lf 34559349433) (lf 8315628749348902) (lf 34559349433) (lf 34559349433))) (node (node (lf 6587436553) (lf 32263430188) (lf 6587436553) (lf 6587436553)) (node (lf 66097) (lf 14592978742312) (lf 66097) (lf 66097)) (node (lf 27577895) (lf 14527776202812) (lf 27577895) (lf 27577895)) (node (lf 17345864289) (lf 7331017421516848) (lf 17345864289) (lf 17345864289))) (node (node (lf 32124526251) (lf 16521179750484) (lf 32124526251) (lf 32124526251)) (node (lf 5984586550283113540) (lf 27669338156) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 33885903594) (lf 8175711867140104) (lf 33885903594) (lf 33885903594)) (node (lf 215343) (lf 9021518172430396) (lf 215343) (lf 215343))))) (node (node (node (node (lf 26080781446) (lf 209815) (lf 8319482677219408) (lf 26080781446)) (node (lf 8386960926004366) (lf 6555171302161432) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 16383207115918) (lf 6556823522405422) (lf 16383207115918) (lf 16383207115918)) (node (lf 62770863) (lf 6625951021549582) (lf 62770863) (lf 62770863))) (node (node (lf 47000211) (lf 209261) (lf 47000211) (lf 47000211)) (node (lf 5588619561984091158) (lf 14176633788440) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 23374361) (lf 7895068232945722) (lf 23374361) (lf 23374361)) (node (lf 13097123365570644) (lf 9019315927932964) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 25543126158) (lf 26213898270) (lf 25543126158) (lf 25543126158)) (node (lf 16793237037) (lf 8879264827995166) (lf 16793237037) (lf 16793237037)) (node (lf 54887) (lf 8882982927523924) (lf 54887) (lf 54887)) (node (lf 65918651) (lf 6626779413372970) (lf 65918651) (lf 65918651))) (node (node (lf 5372023466279846922) (lf 14182432414774) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 54366919) (lf 33317492776) (lf 54366919) (lf 54366919)) (node (lf 6489412817325690920) (lf 8313700577454088) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 207763) (lf 8317004481071152) (lf 207763) (lf 207763)))) (node (node (node (lf 39657095) (lf 214345) (lf 39657095) (lf 39657095)) (node (lf 7933290003) (lf 15413589069848) (lf 7933290003) (lf 7933290003)) (node (lf 54894281) (lf 14591905011758) (lf 54894281) (lf 54894281)) (node (lf 17343765073) (lf 8387368662370318) (lf 17343765073) (lf 17343765073))) (node (node (lf 77335) (lf 207221) (lf 77335) (lf 77335)) (node (lf 8668436843023510) (lf 8741137873420312) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 65385113) (lf 8459667458015290) (lf 65385113) (lf 65385113)) (node (lf 31780455) (lf 9020140561659940) (lf 31780455) (lf 31780455))) (node (node (lf 13567808037) (lf 17068644167710) (lf 13567808037) (lf 13567808037)) (node (lf 25684700831) (lf 7895889108576286) (lf 25684700831) (lf 25684700831)) (node (lf 124611) (lf 14524548673572) (lf 124611) (lf 124611)) (node (lf 34560400093) (lf 6909079025907754) (lf 34560400093) (lf 34560400093))) (node (node (lf 14642600485) (lf 17343529416762) (lf 14642600485) (lf 14642600485)) (node (lf 5912387943877872708) (lf 12805191785516) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 120427) (lf 8174200038640648) (lf 120427) (lf 120427)) (node (lf 199957) (lf 9023166097707058) (lf 199957) (lf 199957)))) (node (node (node (lf 26883461766) (lf 209233) (lf 26883461766) (lf 26883461766)) (node (lf 64320179) (lf 6556270813797400) (lf 64320179) (lf 64320179)) (node (lf 15727897109) (lf 7471893155181622) (lf 15727897109) (lf 15727897109)) (node (lf 32409244369) (lf 8175713477752852) (lf 32409244369) (lf 32409244369))) (node (node (lf 14955029) (lf 219517) (lf 14955029) (lf 14955029)) (node (lf 95803) (lf 17338547064862) (lf 95803) (lf 95803)) (node (lf 104091) (lf 7895894745720904) (lf 104091) (lf 104091)) (node (lf 17345860153) (lf 6485629070234662) (lf 17345860153) (lf 17345860153))) (node (node (lf 31050256007) (lf 33328787496) (lf 31050256007) (lf 31050256007)) (node (lf 33848889) (lf 30089959464) (lf 33848889) (lf 33848889)) (node (lf 64344805) (lf 16383600024618) (lf 64344805) (lf 64344805)) (node (lf 34425400558) (lf 8319477576945706) (lf 34425400558) (lf 34425400558))) (node (node (lf 8468059663) (lf 30115938380) (lf 8468059663) (lf 8468059663)) (node (lf 8177095005538440) (lf 24984450092) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 15195231789) (lf 8597099701624840) (lf 15195231789) (lf 15195231789)) (node (lf 207143) (lf 8316593774820412) (lf 207143) (lf 207143)))) (node (node (node (lf 27829026447) (lf 215393) (lf 27829026447) (lf 27829026447)) (node (lf 64309909) (lf 8878989144779800) (lf 64309909) (lf 64309909)) (node (lf 6165082517612825622) (lf 17066889353270) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 9023792654438576) (lf 6696735035905060) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 95899) (lf 20421035544) (lf 95899) (lf 95899)) (node (lf 25416263339) (lf 8737702704864286) (lf 25416263339) (lf 25416263339)) (node (lf 49759) (lf 17345794844748) (lf 49759) (lf 49759)) (node (lf 9024343486091448) (lf 7331016079339558) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 14103629321) (lf 33874049068) (lf 14103629321) (lf 14103629321)) (node (lf 101059) (lf 13768878748712) (lf 101059) (lf 101059)) (node (lf 61198023) (lf 16243057802812) (lf 61198023) (lf 61198023)) (node (lf 67500793) (lf 6697973597108272) (lf 67500793) (lf 67500793))) (node (node (lf 25682075279) (lf 16522768597059) (lf 25682075279) (lf 25682075279)) (node (lf 11688645606021700) (lf 33855412268) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 15195741743) (lf 9020136803563528) (lf 15195741743) (lf 15195741743)) (node (lf 198961) (lf 9023167439884348) (lf 198961) (lf 198961))))) (node (node (node (node (lf 9710085) (lf 217409) (lf 9023445002147920) (lf 9710085)) (node (lf 6589012521) (lf 7469964983286808) (lf 6589012521) (lf 6589012521)) (node (lf 13040393805) (lf 8738254608165934) (lf 13040393805) (lf 13040393805)) (node (lf 15195757161) (lf 6626363338413070) (lf 15195757161) (lf 15195757161))) (node (node (lf 18969802318852) (lf 205711) (lf 18969802318852) (lf 18969802318852)) (node (lf 25684176551) (lf 17062862821400) (lf 25684176551) (lf 25684176551)) (node (lf 31765065) (lf 14593515624506) (lf 31765065) (lf 31765065)) (node (lf 34021435093) (lf 7331015810904100) (lf 34021435093) (lf 34021435093))) (node (node (lf 49695) (lf 12803741611038) (lf 49695) (lf 49695)) (node (lf 66419387) (lf 7895064474849310) (lf 66419387) (lf 66419387)) (node (lf 118501) (lf 8883534293954656) (lf 118501) (lf 118501)) (node (lf 16807942717) (lf 8174891796815914) (lf 16807942717) (lf 16807942717))) (node (node (lf 25010198178) (lf 16517144830006) (lf 25010198178) (lf 25010198178)) (node (lf 54365831) (lf 17070110579752) (lf 54365831) (lf 54365831)) (node (lf 32407670473) (lf 6485212726839304) (lf 32407670473) (lf 32407670473)) (node (lf 220075) (lf 8319478382252080) (lf 220075) (lf 220075)))) (node (node (node (lf 6977933276680327) (lf 212301) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 10774259677545490) (lf 11977602127896) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 32405562057) (lf 7895478939196462) (lf 32405562057) (lf 32405562057)) (node (lf 17343762993) (lf 6485214337452052) (lf 17343762993) (lf 17343762993))) (node (node (lf 41759383) (lf 214393) (lf 41759383) (lf 41759383)) (node (lf 31748663) (lf 8883524630278168) (lf 31748663) (lf 31748663)) (node (lf 63051) (lf 8883529193680954) (lf 63051) (lf 63051)) (node (lf 127735) (lf 8176265381054500) (lf 127735) (lf 127735))) (node (node (lf 10280713976038404) (lf 51140648) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 50165407) (lf 8459663699918878) (lf 50165407) (lf 50165407)) (node (lf 117349) (lf 17620549042212) (lf 117349) (lf 117349)) (node (lf 9024618900871388) (lf 8386822664648746) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 10562741395806756) (lf 14595415386184) (lf 10562741395806756) (lf 10562741395806756)) (node (lf 28104298181) (lf 14591904996396) (lf 28104298181) (lf 28104298181)) (node (lf 28087851) (lf 6626362533106696) (lf 28087851) (lf 28087851)) (node (lf 217375) (lf 8597930777802808) (lf 217375) (lf 217375)))) (node (node (node (lf 9502945590383622) (lf 217429) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 47008405) (lf 7893276963134488) (lf 47008405) (lf 47008405)) (node (lf 6128983214411523092) (lf 8879268049220662) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32409232049) (lf 9023162071175188) (lf 32409232049) (lf 32409232049))) (node (node (lf 24870465161) (lf 13421544225816) (lf 24870465161) (lf 24870465161)) (node (lf 8202774043) (lf 13765120645150) (lf 8202774043) (lf 8202774043)) (node (lf 25475669) (lf 8741144315871304) (lf 25475669) (lf 25475669)) (node (lf 6777925770114281528) (lf 7330054006658086) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 15828877395078) (lf 26886311980) (lf 15828877395078) (lf 15828877395078)) (node (lf 16020017) (lf 23373831208) (lf 16020017) (lf 16020017)) (node (lf 62245573) (lf 14525088692272) (lf 62245573) (lf 62245573)) (node (lf 33619041470) (lf 8601227433662506) (lf 33619041470) (lf 33619041470))) (node (node (lf 14914706983) (lf 33874049100) (lf 14914706983) (lf 14914706983)) (node (lf 104011) (lf 17067426214956) (lf 104011) (lf 104011)) (node (lf 15195216429) (lf 6627324605788168) (lf 15195216429) (lf 15195216429)) (node (lf 199979) (lf 8317006091683900) (lf 199979) (lf 199979)))) (node (node (node (lf 107151) (lf 221537) (lf 107151) (lf 107151)) (node (lf 16792295131284) (lf 7471889128649752) (lf 16792295131284) (lf 16792295131284)) (node (lf 111255) (lf 8458842287417398) (lf 111255) (lf 111255)) (node (lf 9023792384942256) (lf 8315216164049956) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 79509) (lf 14182424550424) (lf 79509) (lf 79509)) (node (lf 33738815147) (lf 12528171117598) (lf 33738815147) (lf 33738815147)) (node (lf 33866321) (lf 17074673999948) (lf 33866321) (lf 33866321)) (node (lf 9024343214502072) (lf 6909078489036838) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 7661177353) (lf 14594747181102) (lf 7661177353) (lf 7661177353)) (node (lf 11428729413) (lf 16517668303912) (lf 11428729413) (lf 11428729413)) (node (lf 64868007) (lf 16246171031632) (lf 64868007) (lf 64868007)) (node (lf 67498721) (lf 8316454725253168) (lf 67498721) (lf 67498721))) (node (node (lf 23533014671) (lf 17072546181216) (lf 23533014671) (lf 23533014671)) (node (lf 6020685853485732934) (lf 17070110579756) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 12885191691914286) (lf 7331836686534664) (lf 12885191691914286) (lf 12885191691914286)) (node (lf 199987) (lf 9023579756747836) (lf 199987) (lf 199987)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38f8a928619b2a0049ba2094812685b8f1e3fe847e16c9bf61468ab62b39c0a6ff8c6a1ba912685e4f2f34b81463cb916d85bc51e70581426f6a1527038e3e2a4a1866ca916285b8d2d854c25685451272dc8ada2f18a3a4499192440618784c84d66f061831059bf53a0ce822658e9185dc6ee1c8616301e8919857ce1e34461572b98b59416d05a850d13e45a61330049ba205086be6f641431479c160049ba20959a5213884ca6ca9bc20a1a12e2ad9bfe70288b20c38daa5aa81425ad611f01c82bd846d1923e75c072b98dce2d64f273c98fa53cdca3a3cd910d459e11e6e150cf2dd83293fbcea27064f432f48f3b2e18b8a26d4f2b3e791923fb4f2317b9111301cfa21a5d1963ef401300486966fd83e20958c060a146970048f3a3d08695301e1426ca8aca705801284b8ab61eba17684c9bc27028daa29f8a3e3dd9b863ce9bfe01086ea09582ba0af804a01c9b1a02c8f2a3019bf61539bba0498d060078d2a3c88f193cac50a8509b2a2b29c16004a12e2ad87ae85da1326f09c0a36a8a7e3ce86966fd854e3ca4f7709583d20a18a420d14f3b095824e0949b866ee83d20a18a3e29082ba1208f393d0c25616b8c066e183d20cf4c0716d85ce3014f3b0f48341301cf766ee46978509b2a84b9bfe1479c1622c8a9e84c9bc209582862ad9c0a36a8c061a59bda12c8f2b6ee8d062cb8d2a3fe8f2346491611a5c6966f04c0784c9bc21439bba12c86966f64b2f04984711f6ce762f547130e887126e1475f07b86111c4c3820efa119004c012705851f2b2851b0958285004db6a0958012146a162702451b8559bba84c9bc212c9bda0928ade0ba851a38c8e3e38e9c0e7068ac23348bd62db8b822e39c126e183aa03e9b1a02ca10e3e88f223ef833618b832d146e1326f082ea2b78daa2a1a1426ca91662cb874685d8d324588f1e3e7a1326f08daa2a1a1426ca82ea2b791662cb874685d8d3245a8f2a4168b26147851a1d287126ff474b1bb8ace1c647138509b2a1d1a17684c9bc20ba8daa2a18d166959a4e69486ea1be80421d7874a1c488ee43190ce3d08f3a4399096857a1823019c0e1f68bbe3188a026049c1a3c29805301d13230e8ade6958ac22f68b6e2e08b8e7049b86701a10e30187c2200618384c9bc20ba974d85fdc1a85ecea2704617722a88b26ffa1731bb8ace1c7516784c9bc236a8a868509b2a4458f224598d3285bc8aa22c9bfe819c6ee2b38721444cb8e0d240130049b693ddc4b26f6414325488d5004e1426caa1326f0a12e6ff86ea2a7804222ca1667028daa2b782ea85b8d3238c80123e78f1e41391121c48b2630e8bb62f79c0d004dbc20ba8ade0929b2a0a587ba0e080121198c3a2c991163c88f6e81981413cbcf2e3dd616f0ba8ade09291624598f1e3c88f9e44582962c9838285acc3a1196167095a1632ad8285857c9e6236615b4648fb9855c24a8509b2a84c9bc20498d06144847a3fe8f1e413916284b9bfe1ba8a9e01088b234a870e3668daa36987467029c1a3378b65850c2568509c0e854cac20a1614b3e891963ff614384c9bc209584e212f84ee6f69bba7058e3e0948d062a4828628f8a422ad9c0a36a8d264588f1e3e78ffa8509b6a852847616b85ba853c34a6e1614b142850e0ae83e26fd614309482ea144a141851c2066f661431ee801211e613f253a13b27988d1415d17241561370f5833d84ce12e6ff82560a184d612984da1328a4229f8ac26ca9bba7059bda703812622c82523418e3e34b91623c78ffa11f85ae16e85b26e19bf60f5834184bc2562b3828584ad1723e361272a6803e0a061232e88349847c5ee6f6611b704a1172e68345844c9d62528a0d2f7cbde2908be5843c24e01583a60a64f7b46d8f79842cae62d56107163857e164945983ecda283e61030148ade0a660ff5d8975e347974983ecc6238d9a41708cd0a2ab8d616f3dc226f48da26f35c2336b8daa70860f72e3834d83cd17e4609039569d5a656496462c5964183bd18683ad15a41c60e76da9ba20e19b85838c95a2208a0d837d4325118b1251260db033a0d1701e0da0ea9c121d59c05836db861d59b81569e0da56a8b1256960db2c68b1e5a24b6b3368b672da8a3e2d960d70b882ca6d360d30798221833c7921e08919832cb9a30d60c72e78345830ce2e38a8a791eecade0a747af1ee88f61eb60bf1bb88c62b1872182ecb962e489b582dc1ea00b60b325a81d982bd0ea2cdd1a242d4b332cd8a1e2cc60ab46890e9427c7c21f84f3f3cf909d829c72e20b60a33898eb5827ce1a3a3609b6d79b920ba9ba5825cb9a0d36093168860f25b81d9077c33e0d181ee2e78ba226d41cb07788fe072460b18389b2182608f2dd8bc5822cada2de8c01821c41a0b160832ab8b5581fca5228f8bd981ec1f60896077251858636e60733138c467f8606b81a968208d956d81bc1e6089606b090823e51260676ca81ae6f060637049c0e3129ba10ecc24e0ec85b60ca605f0918279) (ReplayFast.packedGroup 6 0x2a69c161729c0d38ec12e09880126d2849e3408d0a12d9c166f68aa21718e3a3e4a142349618702c83a60cb61830ea8ae2861617f09883e215382b90cccb6e0049b4a09183320cb85b60e09bf61539011459c9d623443bf09182ce0ef82952a4c0126d283d20f59b6a6fd82ce2a44d2f2778a151c4caba17bc9ea3a143b30049b4a0d782460ec832670480b20fd9b19048ca2e0a8405b04880126d28712703805a0dd8362459405b0049b4a34b80126d284ae7058aa204882460a0805a6e185ee17c9bda1a79bf5016cf864648fba1c49c0e0049b4a04885ae0168246853cb760cca08f02c9a5703e9b19693e15a3e1471304881ee1c4512b0f68345417e11a3e1502b0f8846534bc03e12a9b292f1c2460a0471301684a26f687122f789ea12a82111c4ccd21b39c190e4c2d66da412309880126d284a26f68122052c35e0dd9b864449c0d048c0126d284ae7058aa212a9b2a00f84a26f6805a09882460a08f864648f9e3ee814a048849e142853614e9bf66da83926e1834a0cf87122e683da7049b1a2b8863701582a10e4c3a216d832a0c98a2e00382a1048c0126d282462a8803e0a08f9244f8f720988122051802a22a88b26ff86360e49b8518dc34a29087210e4c8b26ff80126d282462a8803e0a08f8e45c902a44a8bc62ac8abe7029c0e38fa08e18d839231885b685f4bc722c9bfe22a802a1c8439330f8bc5052c05a12a9b2a1289bda12b9c160e48d9a12280126d282462a8803e0a08f9244f916a16a81a23408a6e2918f720528d2e22a88b21c89bfd3c8c73600b414b0049b4a00f8d1e05243933408a6229180126d282462a8803e0a08f9244f916a3498e3238e8e3e7069c0e3348bd1016c2620049b4a0919a526e8805a0b282fa6da9c0a14e8af20b0802201e80760e4849e12a84ae2918a623439b2a705a14e246803e2a882823798f962d890e21d1a0ce4179bfe22bc6ea22c870d0e4dba20049b4a01682ca6da853a09882fa7028af20b080726c680260ae838209185ae12484aa12884ae6ca9bda705803e2a883920da9b860a0833a3e18a7a4648aaa3eea1a67034393091835202c83263f091723e38281016dba2016839216b9a560e0a1826e188ae3c880126d28afa2bc9c127028a8e69361836e8805a0e49a560fea1a1695c53a09888ae0ad5a4f0049b4a09183520e38b7a45b832922bc5ae0049b4a01c9b1a1289bda22b8f864648fba86a9b860e280b2866516f3f091723e382750e4c05a14e82620e4916e29582b945bc26214e849e00882b5404c2622948a620b18fef008849d0e4dba2016853a0e49a4e45b80726c684a26f688ae3e191923ee8fee4049b85693dba2016853a0e482620049b4a0918a522bca14e70290121288a8e6e182766f6869a3e19bf646484123ee9b1a3fbc0b23fb516f016853a09882c13c8cf220049b4a0d4853a09888ae3e191923ee8fee02c9b1a82184127049bf60eccb7a0ec50136e8805a0fe9bf6128a19d3fbc0126d2836a091832e8668b7a16da18270443930e082620e482c600880721279b1a298838a86543930e08a522be834e704838e6e1405b6e882626da805a0e0a0e60e683927049bf62e685f20d3405b6e8805a4648f8622b8f231289bd9231c2620049b4a0d4836e6e18f2270348af0049b4a0da85c612b9c15172caba0049b4a011803e6ff9b2a1bb88c61c845c70918aa209d405b6da9ba215c846a09880126d282463e78fba12a84a212b9b2a6f69c1600f836a09c8f8e45c912a86c916e6e1a1ae17285b61719bf63fb805a38e9c1a3a89c122b88b7a861405b0049b4a091803e09c8f9244f916a2a89a56693a1b60cb8a2e28d8b7e0a5829a3498d2e0168d7222b852e262901246890d986dc0126d28aa2091800e0a68a322b78d2e7028aaa0504fef0049b4a2a89ba20da9c0e38fa08e8188c723fb516f0049b4a0919ba26f6836a00f82723e3917244a8aa20d28b9a2e3916e818dc0e704a0622f1cb722f161b30049b4a0919ba20da9b6a16ba1ae86a9b8586bcfba3e7832a0c98a2e003829986ac5f21a69bf5869c5ae0049b4a09190ce6e185f2868c5ee6fda19f1a69bd9853c0126d28352853619b09183520c961970d39b85864c94e246618f3769bc1446cc9a2d74dff01e82c137bcdee23e8dfd3fdcff645c9119862c2066ca61870938f9e3ee829a003832d85fe17e6fd617b704841e6c6616f46d917584ccb7a704516f38f9c0d3c6cf1a0074f1f0e08a920159bf63c78299449c9ea3a34ffb09283820a5829a14880566fd84066c64f1f2b8840a7044a930e0824a14582960a48ae20159c121039b19083c63a0838202848834a2e789b50a1c64608382023ce8be1050c8aa22ca1766ff4013095828605080126e882562908ac2703835a0dc9b866f6863a0d241430509bda1479c160049ba2095a1527038e3e2a49c1a3a08c720a18ab633f98252a4c51e705a1326f08a923418f1d2a4e1326f08a923c7c4a66ee4a93854851e70581426f69c0e)) (q (ReplayFast.packedGroup 6 0xa59b6a0f99b1a02c83363f091723e383ee0c082850fbc0126d28327091827d0a5c00a6fd805a6ee827270285ca0e080126d2824614882d60c982950d3c00a6fd83820169bba0049b4a09183da0f483de2e39b1a6da9c122f5805614882d630e87ba0cccfa645c913a2ff432b0029bf60169bba0049b4a091826e0d79b860f683d26c69b6a01585220b587ba0c9d05e09f42730029bf609aa1b509bc05a6ee80126d2800a6fd85b20e082460a08f864648f9e3ee832a86c9b866da83da14886366c6426b3328e762f741430a8800e0cd400b0e080126d2824605082726e1800a0d483620d7826e6e89c0e6f683e20fb83f26da9b1a70482ce0b580b22de8ae26f09c0a332826a0cd8fc245c910a134805a6ee80126d2824670583323418a3909ac0126d282726e1800a0d89c0e0d49ba205083e26da82d67028cca0fc9c122b88b7a0fb9b1a02c80560d79bda09b826a0e0805a6ee82460c99c16341833228e910e40b8fb23cc82a211b801d0cccaaa69486e61ba9bfe2f9871a1c88e7a1e48206234427305080126d283d60fe9ba20b29b69002c1420049b4a091800a45c8fc217d9ba20b29b6a1058412865400b050805a6ee80126d282463e3910a09c834e0f883f26da9c120b38b7a2b89bc20029c161078332703400b0918d060028281107c0126d28246145434f09c90023e381420049b4a0919ba20bc82ca6f09b6a10584127049b1a8618fce40b912e0d39c0e818841e7058517137a1266ca441f0049b4a0918e3e8499bda1339b290d3c05a6ee80126d282460d39c163418282001803e11f9b2a16ea1450d3c0126d282460ccc5ca0a0427340081420169bba0049b4a0918a262a89c1609c9b2a049847e16e9bda0c99ba20bc82850c9c1420049b4a0f89b6a0b382871349bc109cc0126d28aa27058aa682f9bfd050c0126d282460509b6a0f883fa10584126e89b867049b1a0d4a1863f091723e38271050c0126d281426e1828670383620c942870cc82866f643330509b860049b4a0d783250a1c2860c9c1426e180126d282722888f866c69192107a18270442870509b860169bba0049b4a09183526e883ee0fc9b1a7048b7a2b8a10e3e78fa246491963e191060a19c162a88d0609f800b0028a390a1da522ae8285050c05a6ee80126d2825e0f5840a6e89c122b88ffa3e791923e182720da836e6f69c0e17a9111016c0126d282460169bc20509ba20bc85e60cc8f864648f9e0c99b6a0d3a1aa6fd85166e184063c79b19145e1aa6fd834e0c99b6a17983323e191920169bc20049b4a0509ba20bca182288a1790d3c326179805a6f080126d281426e882f2145a0e65a543270c985e60cc8f864648fba09880126d2824686a9bf615386be40486a60d39b1a6e1a1867048afa0ae46bf86a9bf617983323e191923ee80126d282460fe8416104a1966e146a701c82b5179c1426e880126d2836a2319bd9145c326098833d0c9c05a6f081426e883261a99bf50efc5162b883bd12dcaba2f843330169bc20049b4a0509ba20bc82710c9c5e60169bc26f681421af9ba1052c3d683d414386b805a09880126d2832684d9b86050814a0d89bda7038d0e70686da6f04143098a1ae0c9a1366e187120049b4a05083e20fb9a4e6da414305084b6704414386b82620c9a1366e187120049b4a0509b6a2889a55050e1ae098832684d9b860cc9bda1c480126d28246153a19a2be9c0a0b18ea22a3a19e0089c1a09d8e3a1278f926ca8a463408d0a44f9c1645a814234a44b7098a1ae0c9a1366e183326f687120049b4a09180fa6c6a1863f091723e384b50ccc71209c8f864648fba86b833217dc3f284c9bcd0ccc0fa17d9c0e1c4832609c8f864648fba86b82620049b4a0919b1a02c8a226da854e0cca1867048afa32982c6008849e2918bd917dc71209c8f864648fba86b8b7617d9bcf0049b4a09183820fb832e02c9b1917dda562dd87120c982723e191923ee862286b82620049b4a09180b2288832e6da83b6153a19a7049c0a2be82c60089bcd0c9c71286b80126d2824616b85f21799b866f6835e09c8f864648fba0c9a14e703432786b85f26e180126d285e66f6835e16b871209c8f864648fba09185f682383251c4e1ae0169bc20049b4a0b383026daa19a70245f786b85f617c9b8617980fa6c683b61c48b8270447130ed9c123298bde2f68ea21c461bb2e3834586dc69e6f661b30e083d20ec9b853fbc9662464e7335f8919343ccd239c8bdd154c26234385523fb82c186bdbf686ac05a1aa9bc112dc0126d2824612e84b67059b2a2a8803e09f414b004814a6d261a73328aaa868caf22d6619f0169bc236a84ba705619b098854e2bc83e20ae61832dea181865dc126c6a1872de83b602c832d6f3c05a00482621278d0a3a885067069bce38e61430f98af284742730049b4a0918271693db1a288c0560e98246288829a2878a2e09d9a4e8614a230918f9e3e891924658f863ef8276288a18509cc2761718272) (ReplayFast.packedGroup 6 0x36f917646d908e20087fe02d8bee08a868e5a5527b2c096ae2779a525a68b2e5ad857e2848a1623f896283485aa22280da04296b25a5844a7ba4b036948b2e5ad927a49f89ee24d8242514817e289a0d202d80de5a98b02255896a5aa969e26f88461ca8a0243991b642388021f096a1694cb2e5ad8ec23b88ee65ac96ae693c9de45b56bb3838eb145bc88a285516b5ae8f0e5ac516719fa07944ecef644bc9da284511b24f910f2c48dbd1b9e0c21b9510b02a90f705781c9433c9322178a0142ec8a226d46e719a861218584961b950b72268e7541ac09e053501705781d1404c95e19b500721e882d400c89a4594fff46090153fec15a00b4fcf27a8e1a1908e853f1d1b6403852d3f0d0321b84fbf30788213eece223878a793eac8a28574fa72aa8b5d3e7c3b67c04f8f389867e3af4f8322688d13c9caaa2f548cb22688c93c7d0fa43d4e7b27a8e7d39dc1622344e3b2e08c9a0484dff1a38d0f3088eb911bcb4611b4d032b98aaa4464c0730a8c2e29e4be734e8d5229e4b2f2cb86ae5ab4b2f08f8b2e5604b6f382862a3924b2f49e927e09086be5144b030538ad703d81cd2a4c9ea3a24a373028c1229e4a3325b81d11f6c96e1f64a2f25b841d289c1928364a232778211231c9662d48df91f6c15e07487bb05e818200b472305782111c4c16208446e70ce8a791afc96e05fa0da05385a6074414f053802d1abc9de1a9c95e3bf8a1119bc9de28446371cb87b517dd1a246745e71de85cb42d85234689069145d18242e450f19b819681e43db25783d911ec17e07444772b98ead11ce0aa467446f35f8b3a29e8e223028ead107c18607443f734d8d4629e43ef43e8f810f6c9da3c28a110efd0f643e91890ecc18636585610d3c17e81e434b2548df109ec04609e432b25389e623342a3100a1150a5c0920a4cf9e4648f450a1cb022bf89190a0ce2609fcd963ac426f2a18da22c9426b0968b0237f400b29a8a5201982bd001c0066e8800a1ac9bf5050caaa2d641232aa8bd9006c25e0d240070029bf60e0805a6ee80126d2824609a9c162a88d0600685ce16c9b866f683da0f483de6c69b6a70480561488ae20a88f9e3e891924658f863ff847a001812609f9b2a0b384ce6f0401b0169bba09a9c1634180126d28aa20029bf60e08246694826e6e181226da825a0fa83e60a49c126c680b20cd8fc245c8f8e400910a11d847e142850e001801a6f0828228e83622b58ada70382c2702a1a601e80763728de6246412309b9b860169bba09a9c1634180126d2800a6fd8382091852211d900644f8faa3f181226c683f67048b7a2b88141048c0b201581220cd426f0169bba09a9c1634180126d2800a6fd838209183da0f483de6c69b6a70485220158ae211da14a0a8426b0049b4a0a5826e29f8a9a2a39c0e7028cca09a82732e38bd909ac29609b800a6fd805a6ee80126d29b8617382866c683e66da826a1488fc245c827109ac00a6fd805a6ee85ce0049b4a0a5826e2a39c0a2a69c0e0e083b209a9bd909cca2609182710a1c00a0ca80126d2829609b8a8e7028a9a70380b610da1a63768dce6f08286706432b0a5826e287800a6fd83820169bba0049b4a09183de0fa83f66e19b6a6c685ce148805602c82a230183350a5c00a6fd83820169bba0049b4a0918b6e28b82926da85220ca9c120f783f60a59b866c69c0e17380562ae8ca60a88fa24658fbe0ec87da6f6432b2db8b7a6e1825e0ca85ae0d2432b0e080126d282460a49b6a28b805a6ee800a6fd85222de9b860f69b1a01582a23e891963ff8a3611d42930f483ea84c9b8509bc00a6fd83820169bba0049b4a091826e0a485221439b6a6f083d20fa83e66e19c126c685ce2b680b270283363768fc286991727038f8e0d8841d0a4cad60029bf60e0805a6ee80126d282460ca9c120f783ea0fd9b866da9b1a1738ade01580b270283362ab8cb23f091723e982920b3a18e2d6432b28c800a6fd83820169bba0049b4a0918ae26da83d20f99b866c685ce02c83363f0917209cd00211d426f09c9c0e0a5826e70442970029bf60e0805a6ee80126d282460f783ea0fd9b866da9b1a0a585220158fc23c982a109bc272703800a6fd83820169bba0049b4a694826e4658f8a3ef8ffe0a59b86097832a16c820e6f6432b0169bba0029bf60f49b6a14880126d282460ca83766f68b2e862432b0169bba0029bf60f49b6a14880126d2824611c80060a0429709185ce0d890cd0a1c00a1ab9bf509bc272703838244d826e7068c422ff426f3e8800a6fd80126d282867028aae3378dce09b9bc20efa1a26da426f3738cde2ab8272703800a6fd83820169bba0049b4a0918b5a2bc9b6a14882a200080566c683da6e1836209b84d26f642873e8827270380126d282866f084d26f6832a00f84de6ca42870029bf60e0805a6ee80126d282462a483026e185ce0d8916e43342730029bf60e0805a6ee80126d282461728aba09c9c0a0ca9bda39d834e6e185ce))) (q (q (ReplayFast.packedGroup 6 0x1ff51972ac871d464c19a460c06a246517f2758a0945cc18e00b515b2108bb6451c7de1ff908e41e513f3bea1f544cc9c64675123869a1b1077c25e077510725aa1e911bcefa11b427b2a98279052c25e0525103097a11543ec2de835504b0bba10111fc25a8214253094847d0a6c24a0a6432f093832d0cdc24e0cd470b1ba87091c3c6ea1c342770918275200c9f220048bf22588bd22dc89622d4a0327b8a01087c9f6087480f27c880d202c9f220247ff27c87fd201c9f220150274129025262d0fa26248ef43e88ed41dd0fa41d4f4f45c8f4d435d196435505346590513dbd1963db4f8b4658f89421d15a4214fd74568fd53edd1823ed50e3460917d432d1a2432507f468907d3f4d1a23f450d346d90d1407d1b64074fdb46d8fd940bd02e45150df40b912142bd02e42b506340b906142ad0e242a4f634388f613d4d0e23d44f7344f8f7128ed19228e4f1b4648f19436d19244c4f5b4648f5928ed10228e50d74418a39262d0de26250d34358989432d0da26248ef43488ed3ccd0ca23b401f3cc801d0a7c24a0a750cf27b90cd873c1e605f822581dcd7281d61b725ba1b5871cf0e873613f25aa1c52bfce0e84f4a2f1688a2d0cac89a0ca45532bf8551861c24e861512b0979129847c25a84742a309782a1831c25e8316097097a0951c7c6ee1c74d132288d1104dc8a604d42c309682c10b1c25a0b1433f097833d0afc25a0af42bb09682b90adc25a0ad48db22688d9233c89a23348d722688d51f2c6f61f247171bb87151c6c6ee1c647431bc87410d0c25e0d0434709783456d2c0126d2449f098849d824c18682460e7383a0e53eacd8a3ea51130979111850c25a8506123097a1218a0c02e053817a073627f277a27b2568a1189dcec24046273277895a21f8a0d89bc9de2228f02285626b3888e1e304846e2f98ded1a0c1e6065868208c48d325489e6226816a234626728980f6898c02e897c18a834625b1cb886e1ed62571f087dd234cd56234625327a8d4e88e624f2d48de9892c0da07d867608a62470798a265a68211890c18a00b623f05c853111dcd9211d623b383a2371918e8588cce928898e8988bcd4228d622b2798ffa0845ba3279889a05a9ba1889cbca5a562232ba8b613a4cbce3568e91887c1e6289a21b5a68b01074c91607462171cb8919884c2ee733620f1e28919882d1ae422d0fa422620743091ad880c72a427a1ff1dc8523148907d87ecab62d761f737c8dfa34e846d87cc5ca1db61ef21f8a1987ac88602a81ce879c9121ed519f24d8eca46745831608d7236e519f4678e49705c59a70561e383c86e1877d0461b84e173858e1229e61db266a1d726c8e8d874d03a41bd18241b61cb2f3a1c9419d0661db61cf276916d872cbca29e61c705f80aa07361c320e97e186fce0e1a3a13d86ec9da3c38a1186dcd861688df986ccc1e3ab8eb62438d961a480e240161af160a1ab35c8dbd39dc95639d427f1a2827d869cc1e0378eae2439005868c7c220f893627b8b1e1bf872a1db8802419d08e41948bb22588b9867cc9645f9182454619b37e8aee24661973bba18f35f8df1862c6fe1db613319ca13139dcd5e39d61831188886047617b3458dc185bc91207350c343e90c1857c962284508f46d908d853c25e86e614b37a8faa11b614714c900e40c48e323888de14c613f3bc8c223ad5157456915584ec8fe2458df184cc4820ec61270b49b9183dcd5a3a360e73bba0db35f8eb10d3c67e0d34e7722689e239d609b77683168264feb4128fe93f8d15a3f843b316683b1467cdba157c55e46760ab17d9035823dbfe36e4563244890e158607b2788e8d818cc223c55c1b141853a140516b22689e605a9169157d1a245e455b15689161575c170588186704c9560745bcf265899a1845bbb2258d1e22f5ba335788d10a0c6720a056af2589017061859a4055583120859a13e545302aa0b1224dba2560889208d9451224dbce5ab9bba2588a0e224818605781120735bff2cd91796f3dba208f95816f0c09e00b5bbb6e89582277823e5ab5ba32249b6b0799b2b065868a0895b1b0798222289810605381cd695c89a84f5a5322586fe22d56ab5aa852d403d1b6403471327987115adcc2a5a556b32e08bd95aae16e40356a704381c95a8c15e5a7c1ee2c0569b055802d431d1b643188ed5a5cd8a3648a7949fce863a28b822ae8bd949ec89a84e516b25588d1411d04a4115073188813a0844b2f0578b0327a86460844893694969a2cb96b615f8d722c0958227d817608d823e51496ae25889de283a0e220d888a21d969e5ac96a624f8b121ca8dbe45d918646d915a431907223b876e22588921be96aa05888cd2c0da525a68b2e5ad857e2c096ae45a9279426d15a426516b27781e62cb96b65a68d72838969e24f927e8448a0e5aa88fe2588896834945203781725a989f21ca88ee43191b645da07636f8d1e2c4916949fcb2e5ad893e20d888a21d96b25a996a22c489f21ca87c2) (ReplayFast.packedGroup 6 0x3fccff21176547314a5432b68b2994fc0560f0a53594ec1b602265372b88299946c0b294665330a6a52f2caa52b4378fb123acafa847452b25b8df9149c52a23a8525949c96625b80ad948c3fe0d1651f0d4a05f00da05d44acb8e44a651b2de838e11786960cb4f2b0158f29103c40e0d14f2b2b783961178f2a0a6506302490623d565171ca884620065134e993a200b65072458eae3ac8afa10585560b159db941998e21199d9942c85a942650f210884a662650b213885e660650720f88526686503208810620c41bb01881ba02b64ff25489e235288c993ec6fe215a01d1e6c79a4654b4b02a91060738b4a244a4f785d87a993cc9322118a0193bc9322718a018c7c16227989562338f822b1871a02aa31d93acab21e68719939cb162c497150f7c3de0d164e305888cd937e4de7509cd60b99b4d937e4de0b382fe6db64df6f182d277c64a745590f1427c8524275b5f6d782fa0b883126cc5b5f92983060b59b5d929e4a66ce64db9369e7675883527be64db93683560da9cf9936dd220d79e3d935c506934c12e12764cf03e811620964ab24d885a92a64cb0b582e274464c732681412a4ce0e2a464c34ff8b124e264bf78c9d160d79eed92ee4ba92f9d720dc9d5592fc36a0db9fad92edd167c683767bb64b392ca4b64e4885a4dc64b721788524ec64b34fc938a21293c592bd26a49ba4ab3b7a3e9928e3ce2d65da30c89db574ac3229285d077419da20d69d290efc3be36f64a70bb9cc5928c43e738447f2be847d927c9d62528a11926c9c22806497270885a28064932708852280648f2968a6630d648b2908c35921c9e623264832e287c991fc94e1ed647b0d18b9a2e38cf591dca522d564734388dbd723db7606a9c8d88ae0b688a646707ca46608b646f5a58eb991ac0d200b6467064802d918ce0a392645f28981f200b645b3ee96b73ac96b63ad6457037a383899811d427c6fe1ca89be8e0909e420907e41b90ea1db8da2280645307d8229913c8fe24487b1089c36e73b41f307c818a08961b307ca1b1912cdba1578e55911c1e608464432caa43f024a43b3d4911d201c7c22016243064a24190dc0da08a643321d8a1590bc92a24f951923bc8ee36f642b3088ced909ce0a2ed8e4d87bc95a87b64232988bd9907c1ea906c7ca26d498b26291ad905cd728f864132f08e4d903c3520db836a79e640b0d783627bf640324da401901c0e2047640324a894655663ff2bb8aea246493b558893a68963cf2aba3cd8fec24e0d482798fdc35e0da9e498fcc6fe22e63ef27389d267a63eb36e83bf0ef8a018f9c87228563e324aa3df34789ce8c146971a58ff18f6d17a17d8e4a18882118ebc1ee8eb63d73478db98f4c9662d487a589acd7e3aca26a3ae62bf249a2bd007d06200763cf2aa8e818f2d6b23ab63c71bd89b58f0cc2282863bf0a9802d8eecfba3ab63b72e08a798ecc1ee120a3af38986118eac33a18563a70bd9ee98e8e3a2525893a60163a324b8922526639f2f190623e6639b258866d8e5cabe1c663932b1871a275a0e18e3c742246638b25891398e1d19a3906383272909e8ae88b56ffc8b66ff8db18dfce0a43448ef23b9189409d02646c629305889568a4637b3898ebd8ddc90e1ed6373438906e46d636f02081c98dac0aa07262272f3a2258d9c7c2434636323e8916073635f27a8d1688d635b2b1871d8d5c72a46740d7035802d039c0e600b635327aa1d511fc07211f61d72c08646875634f2c7a1ad8d2c96e169913d18fce1a18f8e8d44fcd7e44f6347289814d8d0ceee383a33f35f8ead8cec17e83463372638211708c4f27088505076c916076633342690f18cbc7aa1eda32b2aca1758c9c15e8c4632324189b58c7c1ce8c6c1828a05b1b05f9b1930acc2e30a83f58c5caaa5ac631316981c98c3c6fa34588c98c2c6463a245e71bf89ca17988b98c1e08e22f630305a88cd8bfe20639062fb41f87ed8bdc91608962f31fa897e39062ef13784d208462eb34588b58b9cd961a28ebd8b6c1ee1908e1a8b662e319fa2df3898eb18adc1ee389a2b580ac8aa1bf871680a4f7f4268f7d8b6ce8a3a189b62ae8b8a2f64d8f2e987ed122cd8e1228d1145fc94a45f460718189b5172cc3220a448717288b5063c18e121481f82e881e1f261ab161a1a98b5c72e20962d32b1a1758b3c72a20062cb2c990d64454f132578f1228662c7277a0e145cc19a45c60af82b88b58b0d07e1fa62bf1bf88ba1f7a2bb42190bd8adceae20489b58a7ca268a761f327286fe87c88b98acc94a44e62af1ff8c8a8aacf3e45762a705a8d618a8d07e42745231db85221f7629f03fa2618a6c8fe83462974698e49121c48604d629327988ce3e0a28f2b187198a2dbfe22d62872768ef628561f7257a1eb2778a0d7e4cb127e461b30628135170c5c243461a73838eb5443cede44360873bda085845cab21c651b746d8db1840cb9a00660d73b28d1e81d608736596b946dc8e61db51a33838ead467c7c2)) (q (ReplayFast.packedGroup 6 0x9a966f3112845651f66ef1b8a0aa25d66eb2fba6e68aa8c8d9b9cbee2015f6b8678dbd7d6c45a1158891793c6868215e43422915d5aecef65ae5c47097802d70ddd269029e41173df7a79785ba7d645b77179c360d79c4516cc5b27a29f6a16e9fad16cc5b679e85b279345b717385b67d866e37978daa7af66df1bc889e246641f229a41d9b6cbbe323628b24aa2899b5c3ea0f88ebd8c6c8fe8c665fb03482a697e66d3123a6c5888cc224328ef288866cf23c890a0735d07741a6ce0db83527af66cf7d3836279166cb2908a522d866c705e81359b0df2a1b29fb99afdef274683767cb41d323e81d19aec2ae0b066b7060807d9ace2f225a80aa8a08a4e297a1762d6a44d7eac26209685657e9c8b27265f137c486b21a79ef27bd87d67bf5f137e986ca7c49f1a1f59f0d7e9dfae7e987d67ea616f23da16d9abe6ae1b086d27c266af7ba86ca7e05ed77b586c21aa86d27bb5ed79ab9ed61b29f719abc6b21a79ed197ec73601f62f302aa2f297e622333e8cf62aaa2219aac67a176a0628de50cb3838c223bc8ead36dd6e21139799121c1ea098849e29ba0b5026c89627290c9025c93e27486fe34784861db4003025800202648df36d88de37045e72158b1217966a7272892a9a9507335c857e34790719a9cb121bfa28b8a28dc18dfc1e28df4e4724a8e459a7c65618aa69d9a8c50613c8d0a127669f90991b241186e29a2845a224523b48d923a00b40a706080a6073669b07b863a1c8669725889de0448a0d9a4c16249e4d8f363a3511dec8561de668f27981ee18ea2d705a8211461c86e8b5477b27286fe251911a2c4917a4618b3683a88ba06a87799a2c62611586e19a1c8421f08bb62c4a67599ccbb699c89758f8d55e54695462ed8b1221587c21caa2ad41cc92a91290728f8486b256886a28366832ed8bc2574667f27486fe823667b02887361eb87b221b88f290662fb272911a1bfa2fa45e667324f885646991aa438915699c667724f89d234786fe8dc90821f766732ed8b1237086d2325666b277a669881c9d234786fe2dba20622d666f21da0ee23d8a0d83bc0e230c882d3e0cf822618d161be8dc283b876d99ac94a05a8f81999c842323666318986e1997c87628388f623f882626b8221996c9ca8fc4193064812a00b66572c58b125184f2b0b88f29909c9d2909510f24c910d179c92617961f3249a1f1083c25e08342af09682ad676e50a676650f213a50d701caae701651f0bda51d902c352902493b900893986ac94686a6433277a431395c9be39564c72b9a4c5941c07694143df2e683dd90bc94690b63b319ca3b109ec24609e6137097a135261c94a26166531248fa9993c82e1cf802d217d0ce21790f2992d1563254d8b3648d8a3ee8a363ad6193226a191823cd1e82388b58ecc63a8ec481f20789b5451c7c2451515b1f089d2456664714184f23428d61990c1f6088663f1bba303279a301945c7c2945663b3b68ee65064e7322786f225b8e7198dc62a9096437079a43598cc832223662f3538e814b1d2c64bb93be2ef94158bcca5a2928b626d78b594b7c9d28bc52c74b18bb62f092dd4b1d3b22ee92c598ac15e28b6627347a059938c9e6938662325289d6232661f1bba61b25289d68c066171bb86f22968a4a25688822d687a5984cd1e814660f2c792a9982c6ee9384e473478e45875c9ea05a8d5e875603380b9f32312a031981ca662928bd9980c9b23a265ff3838e89976d2162c491e992ac9c292a64c393093f16d7c88697a50fb6d7a5da43e9cd60bd9b6d97ec6ee1bc896a1ec45fb17e89b5972cd9697265f727a86f6227939f07b8e1a26d537b4e7883e21493794e7d39e2119371938c95693865f338386f622789ea97bc1e626d65eb1bb86f202a896a1ea65e721ea5e12d2c96a2d265e31bd86f23ef65df009888602b65db6d79ba674882d277663d31bb86f28f465d71918e81894ceea89465d319185ed973c96e22786f2361a5cb061891915ac19615a625329e8ee24ff8ec23b5a25250265c708d9261865cd4e25b85a686562ff3bea33d786df2678682ca8599d79395c9222804e47273a2fe22f498727588cd176c67a8b745d717689861754977391897639565c32ee8c8d103cb9a10365bf2ab8dce2d865bb2afa17596dcc1a3038a794c5d3164c68a79412c2620978619092c24a41265b3294834596bc4d608465ab08d946d969c24250765a3097801a299802d967ca42146659b95f8325965c23e53865930909421963c23657345eb08d823e526414b17a8149962c53e961caf20ae42533418251960d2a24a69bc1427c93e427657f3d48f9595ecb5e2948bd995dc06695ccafa0b0656f33081410abca5a0ab802d861caf20b0615b3e1a15a861656b2bc8b7701982c10cbcb760cb65672be82b9958c0720ad655f1fda089956c0660af655701982b5954caf20af654f56880ba5cd505f0138091170d05e94f45bf16f85c1349caa23418d2594dc05294d654b2be82bd) (ReplayFast.packedGroup 6 0x451d54e55787c21ca89ca1bf87fe45190922e98b368ba8e798f8c4569b64f0f3c3a3e5559cf8246dcef690c4f8308d87be8b1952a89b957a3e08d1699a956646d86fe2158b1224f94a62ef84567da8c96239915e41d876d3e0c7be08da26e55e8f8246dc58e51e50bf22d90be2cda0ea45e91b53e0e2c654a88562c4893e277a6a6559894a406816a3e095558e1cb1623762c338986168a5cba21f247bf8b187bd41cc8422ed87c2274a81a2db47bf2748236277a26ea0d8bb626187be8a5951a545889634787c28e190718a5e42e2ed89d22c488562f7a2c29a186fe347a676524a37225f86328a562c390ba2c299b8bb638995468f894962fa8bee18c94ba19ea30618e94de1979fad99bd4fe9a194f98b0cbb6274a636881a83255147bf261a8362ed89d208d89de21da66ea0e87be546907353c81ee41ca3b253447bf2778a0e23c8bb62748b12215a67252e94fe11281ee3898c9626d914e1efa2c199ce6f634786c299c683b90b81e2195a83a52ca74e522683b274a63646a91562ed8b12215a206325844a52e683789b8236548a836261955da0dc93e27486fe34788b614591a69b0949d88bc9de88b68331f08856a06d1ae42287e99fecfd640f67b73bd8fce38989de1908e8a2ae8bda8b68b829ccc9063ab61ab2c4a1a98f0c67a8f04f231bc8f219b0c6329cc667b07b821191ccef6383a5d235689de1918e8a89b866e23ea3c9363d07e363630f438906e370a30e1db63f31bf99698c1cd961a18ebd8becd961a18d0d3e0c72a3e0622f3c0a3e5421cd963ab501b21da1113f4c35275b474f3f482369ed957238689ea18e81ee481920a27d969e9a3a21a04ea40255689ca8ec94e235c857e19781768c18d168d7863e2e9a5ba1d3956a8be951e028901a19e86160cea819406c17635c94be853861a11a852e406900e3cf917691c8dbe88b95491d3cba627288962f28cd2330a67a54786fe8fca6c242c90be43190861d387e59edc2365268bc208d86323f4a68e900955a34789768ec91a653890e29eccd7215f8db9446cb127da4fd308d95029fe9206482949aa0c9572383a82e55a8fd25388d7215fa68a40e90e2446951e9c3a4029ed8dbd3f4c236a0d8d9608d949a540a7faa0c95724829206383a82e55a84569a2903e4558fd21a18ebe2fa8c329b688425524fd308d95029fe949aa0c95724829206383a82e55aa68a40d8fd22ef8456189a7b1a0ce74a46c9046a0ca837163946da0cc6261b8844e51b674b274a749a01c656a01682f19189ea3bc8e8a3a4e2263a4682ba0a988e11696c1a0ac4461129751a09e3b265d4fc711a8fc5a08cd1e392681f5b08442224681b2f68aaa99e62333838ef288c90c988bcb0a21b87ad3a4ce0e19189ea3bc8e9288ba5d1a05cd5a3508c05818ceb28188ebd9d3ce0a274a74da04cbc2110a6eda03c6621979839a02c86e82966e72c488563244aff1a18afd91cc84202ea6e5322cc8a8ab9152239a471426d09a42f680719798b19dfcc1e9df6803195995d9ffc23654067fb19595019fdc23655a52df2ed92dd9efe7be68b67f30a182c19fbca4a2968b599f0ca3e9f067eb2928a5a2d567e72938a5e2d6409b27d81e23828099179c1ae06d85e59f8c11628567df3288ead9f6c6fe53f64a311da4a19f5ca422948b599f4cbbe7da67cf21ba405935e4d613d6773279a7719f2ca4e29a8bd99e7c28265d64230ad82ba01d8285261c16a261500307f89b5261c94a400a28e2615cab291a42125cc36a76947ef7de9ee60da9d451f9c7e625c87ed6cbdb2e72a67739e7a7715c4cb165c4664b99291a91e3c78e8455bbb24a9bb99f1e2c621d970d9cdc9b682ea7359f0ca522f467bf2f098099eeca422988d616f2df9675183066f25b2f06b81b66cb67b72c5946d9ecd4be9ebc3220de67ab3658eb98e1ce0a8dfa3859e9e12226da7a338880199e7caba2af88d972adcaa06a9bc98e4e66a8e4a6198dfc9f68df679b24a893e66b67977ea9bc19e4c7361ed678f2e383419e2cf1e8ef678705a966d9e0d5568efc83e92652bb09796ce4aea3bd88be22e3ab677f21e88299dede86792836a74267771cf88319dcda561c688d99dbc9e626d676b0c894bd9d9cc2603888299d8d92e2c796f99d7cb1e27286fe8a240eb03a802d9d6c9e623667570c89e859d4c7322c1674f9d2862e0c8a74d9d2ce0a9d2418f07a818d9b8e6e27ab674f40985e19d2c62e90467478d1a13d064c19281b6743037a0d19cfca2600b673b9c3a5ba1eb47d3057a739026c5f62cd89d224a8d1e22d87d202660af21486fe82b8a019cec9568a48712029a0b59cdcc321f267332f08975390c2aa3ee47d31f48e419cbc0aa25a80a68a0672b6f081c99acc96a02a80a69ac81cd9c9c25613c672334591699c7c506854a3519c6c7368cb67170a397519c4e0b6886670f2539ba19c2c322178670702887b59c0c55e23766ff11286522fb86e2324915640f62fb2158b128be88e687c66fb02ea6e99bdcd1e)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc953222589ce2db919a46b91a6407a37e43090e217885de2df88b622f8db21c087060498d6e35a8a3a3da63738b195122c4893e844a61a20d86fa8dc948e4548bba32563533458d1e99aa35199be66e5aba66e08f815e026841e11397e199be5c208d87be89ba3e6998c45a51965c308d823e960c09a54d63f300d8325653d93a8fc994d07ec1fa9b464137d697621139825322e59e0d143b31a1a3ea0ec8e0211a85dd142cd1e2db441f107896a705850a32297258facd961a1a06160bc66260b63e708d95398d7c09a62a4f6b3da813d107c59a1076357277a6998d4c09a54c62c30fa8465881c9de72a509b1bf909a6ee61d32438ead6eec83a8d55b03301a305682c9ce6ee59b71ca889623b596b87888dd641c9ce2db574b5d2998e2c797295d2cb162c497095c4c9c65bbc9368fa56df308a305446cc928aa880942fc4569704dbb2748e4e25f87dd2dac88a3c08a191fec85636e474f30793d1026c74e02689de1fea0e28a447fb1d3809a277a69a5ab87fa2588a0e20da39a366888221d888a2da96de8e289f65bb8d7205d971242f9f5a5d2a69e6048bbe446574b64a996a24f8bb67da57132f799b25d29a0a9ef893e2c7872a6c088ed5bbd90663fa69e62b56df163857e5b7511b66d990635c893e44650bf2c49711426d09a8b04dc31bfa2c11fec09a1d3a39a3bda3523708d1e1fe9073163857e5ba47fb1d3809a2778962283a39a3bd8f028d48dc29a68d1e24a889620d89f6881907221d9f5a42f8d7219781761fe8b127da88ee2ef872a60047fb1fe993942fc92a63698f662f97a61bf8b121ca86569a2a1d21db5073347892a22a889636689f664699ca35c817621d9a1a83f872a2c788ed370c09a1d3815e5bb874e02689de9a68962283883642f8dba24aa2068d78bb637090718d7e2061d3809a277a69a2588a0e20d90be36ea3528e68ef624a8896636993a35c865e05d88761fed9aa1fe97d9881e2c602650bf026874e05790be5bbc5729a581c942fc74e02689de9a6a3528e68f023bd89ca24a896228396ee8b190be9d7a2065bf50bf634971a64c865e05d90bd5bbc8828d750731d3809a25889de28396ee41ca7c5370c45a2c58dc18d7d9ca9d7976136ec9ca1bf8b1236e635302696ae1d362c324a89ca22d619f383a82d370e19e37062af8b089b58a2c6fe63e5583057863a560617b163857e5b85cab18ea6794f4cd9619ca37942fcd72163862a2db919a46991b240390e2411853223782e21b84f7b2af871d36ec93e42f4777347a75d026c74e0858d9a0268dba0578e7602a969e8daa36216687769ac47fb078884227da68a115903240f8f7a431915608787fa9b6517793886ee8c74dbb1d3815e36e510b11386e136ec74e8ab874e39da79a5a78b2e07a8dba44292de34591765f3992e6339716113a35e83c858145de75e45d52df191969e383a3529748ef272a849e854850145dce0e22492a24a696e2a0b8d725d48b122158bbe7d69f69442e79a38393d24f699ae60198fa5d1a82e2c7844e35c9a22215a7d136ecb2e07a86460618d96166a17a0729faa9c7a5826f08d169d7938936dcef244847773838ef243286923ac409b1d387760268572442409b1d3815e366874e45d80aa25a80a607381868a2892a8bc8db6026975a6449976607844e8d7903a438a1ae2c28b164419a3936dc96a02980aa07b8e2618e904a8a0409b34789ca24a874e25a80aa073818685ba80636d8d728238dba1be917a1ea907e17d809a20d88864b7996d36dd8b236d979a18a8bc29bb628b4f493da8a0517702a896a27981629a4a60a705a68e0728d16a0184d21f4935650092d28f992991ddc74e8a4877615f858e322e79a5d197165d696e2881a1325be47771d3815e9e6874e3668c8a8a28d1e5029402670975a1bf8b1e607844e1dd903a8d79976a0981ee644a6d235c865e05da1ae45d9bc2403a36214ca6aa0a398958d7c65699847772c790e241ba1ae36f9912239859a1dd628b9e69a2a66b98065d186321138b1e8a2a3b263e865e878a1ad8a2c632657a8029d2914782a86e1322e79a8d789ca451a3b28a29912670975a35c8c898a2c9ca8a297ce63386322f0a36f35ca4498a2c9ca99f86fe35ca28a2c796e1451e36e670914665d636f8db992e5f39716195a3e718a8bc2113a6ed8dbc9ca1bfa2069d8a2898d7e79a68a99ae601974618c8bc22c789761578dc1451c9ca88186fe45197591dde36e1dd62eb9ac88868cb62af15c858e07292a24a6809e9c4617b4f493da6ffc59a063a729559c9d218ca411322c6fe2c78c89451cb1e8a24f833568d4229e4c8b24a9bfd1d3c74e5598f8208d89de8b1a1c63838ef644ea49e28588fa24788363ab8bea32295224519515551e1c69ed514747991ea38386469748e8a2ae8d422e98c0652c844a9be4c8b4518b1232295461f0872a8ab8ba68c2554755186fe19187161b09fc9322cb128ba87c21ca8c8a1ff8ba64258e7a438a1798bad5468d7a6a5) (ReplayFast.packedGroup 6 0x272a0d202da836200615f5c0824251d57035c09756857823e56a615f5c09756a0ea8325cf57038e289de85795aa2588a0e20d97668388876222972e5c7973e5d789d21f08bb6a0b974e22586fe1f7907a8dfa69a5c0615f079896228388368578ec25d9817e08880b6a0c973e22280da5cb975e5b28bb6112a6e9a0fc1e62cb683b4ac92ae0909476a0b817e9d1974e834971e26f80b6211972e1f0a516a0dd0921f8d07e1f86833037976a5d58242a0c576b21d9769a0ce33a51d40cf06080ce08847d345a84d21f4682f4ab9175a09c12604f681f6fb87627f2657f1cc87b11f1c7c620c498b1f08896262427b95f82790efc9360ef681ba07844611397811f8c6fe1f86807277881da00ce0e3bc827d414ca822b787663198b293e8ca8a092870a4148fa18abce268ab50b725590b59f7c1e68f15f637de85127d867db2578a199f4c96e37c67c701583960a667bf01980ad9eddd0e75082e2732679b0798229997ce0e2768ef63a166232e783418c3c9ea38686423a257873658ebd5dac0de99789922668826454c91208850672aa8b61275ce263ab48835e19776220978e3bda38a44e8e0e276a49e89fa42e23e8a165df97723ab883621d8b121bf8bea5de9bba1ca9065220d7865dd89d22ed8ec69e6977e844894a275883621d88825de97725da872a1f0893e2c4947e14885921bea30e98891524698d1632586ca25d679b3b1977634787fa8b197719c8c88a3c464ab2e883455dacec638c831a56c9776274976a5df8d1e9e6917a17d8b6e0d3976d5dad776705976a9c88d7215f8bb62748ec638c831a56ca4aa5e089d60d3976e18aa44a24fa0e25dc679b3b18d1e8e188919e5c18636185a27ea4b432d38b423ee67732718ed22df448707b848598dced698d66a7248a6a59d8c9369e6665b249a659029c96a0295c0732a9c0580ac74680a62db27aa2d989acefa89a620320ea20198dc9d298d672b1e6871e2b18df59c9c67a8de671f308a2fd42fc84e42f485f2c6885d9c1c9c626f9a311b9cb521eb42ab19a82aa1b961d721ba1d58f1c89e8f16387163a3859bedff67a0835a7c166f7333a7dd9b4c2629c966b316494cd9a9c9be22d4b7f3828bba2df669f7e09fa20d99e650aac2aa10c66934149115063c15606350bb29ea0c242e4fbf21e8fbd9a1c46290a473b1ce900599fc646357816a9dc8e8199ec72e66d66772cf87ad787e33293c5c0b7029d860b49e1d99bcb1221761af8cc8a013eacfaa28d50f716690f5076c8fa0765097425906e4634db72c5a1ad054c17a05481cd1dece0e36d45e71798779362cd8a3ac60f785da5ba83d504b07b9049356c64627a969e084a71e07a8d5a350851a12784f1998cd169ec665300d8a9a0c965c31bf93ad8bac57e16494e160bc6fe55652df9bc94c2110949d446c65e60b458340b8fb1074c1d2446858208f809a8e297253a4c09a5c941d3160911a5a88e9208f911a160809a8e2858e0578b2e07a97e267c99424eb862619581d28d78d164b74e93160823e446a38a3bc8e0e27a86460268e8a4eb93aa3a4511b8ba858297089da8718ef628588763838ef644e88fa3ab8bea2768a1620d87463668b66994911a7e686c21919fed446e6521d18d9a2d98ef627e85aa7938236191809a7fb953a52d952e1b2872a02e9119994cb122c7823651c65fb9f694f58bae2ea160a38a97e41fb05481f98bae5fa9948582366896a02a8e76057a16e8ba665308f809a66265fb08da5c216089da83889fa8f9c09a54456bb44e88fa5ae63d70b7a5358dcdf5a11397518d7c45a2c599698d4cffa695634f2c5845a32461d71cba0ed066c0a2066a5f9182c262097860981ecd5e81e60eb08d951d677c16a357a77287559b70388c2640151f783a90f147bc9622da518f1ca883a1dc4f6b01c82c136cceae9948a3535bcabe2ae88c9074c59a06181ca074a79535acb122374b7f18b8e4d295cf1e43349f73378f151efcf229c14583160831a08f89f6277809a8b187be25896ae28397324ee999645d98f221d858e2c7893e67b8d7205d99b667747bf08f809a0c682365504703017802d160c31a08f809a67e441f24aa3d50c6c41e160831a08f89622778a0e026a3568b1888a8a4974a1ef857e1978d6a295972a5c89f5a1c04a572958b7d35ac62a18c97ad2dfc57e1b8996a40e8d1e43885e26614a57113845a5f947bf5b698ea8d798e21639f5a195870718a87033479969178c93e8d34583107831a08f809a5c998e64ea97e2163865e18c844e1b8903a4389176678892a3478581107c31a97087be970a2c608d823e53595128d4857e197893e89ba7b254e918e411a6621b8863252343b3347a7b10c6c5e25ab85e2057a66e16681ca027823e026818607480827058d9a84c841e650858e078865618a8e0a1b8903240e901e3ed83b2177846a159828a0af831a28f8a560998d6213f45e397087be99b823608fa3b289ba2c653d91ee47d95128f981e2195862a382893e2c4a352)) (q (ReplayFast.packedGroup 6 0x1c2ca8a1d58c4e1c2a6922c85f1f6238ee63b6989a8d0989d3f2d6ce3b696c10cdc0b20ed87f63f283357b3c3ea952502f2b782ee2caa52a8434f673118ae21fd80c2300902e3d95e9309380b20138f193e8c2ee2b7876200e8a963e8824a2efa52d22bc04222b429f0148ade0bb829d646c2d62b7805694c59170fa82bd094c126094590b2ac871a695a175048ccca04858ff2988be13cbc8b201081263418f2d446d11a9a258eb3b881d14cfd33e996579f6ca89b28b946830368681582cee202654e735fa149428cd7e3bea2fe37a4feb3fa90a14cfd0b24239bb9181cd7e8b74603180860530acc2a8d0518f1bf918d49ed27a64294e65e7991a4cfa83e58258b71bf9f25539c24253953433538e0e3bba5d14cfd27a08f990949ed79e64689ea191933e353991649e94e68e6815e3b0a446074960949ed79e49e99194cfd79e646864627e89ea4cf89b20798e865828ec23c2991602698e94cfd79e6468b2e539927b4cf934208da21e5824b9705a92791f2cb961f2579f7a4990a63f94e65e798b64cf934208f960a28981fa00b5e935e798b663fa35653958ff5e798b608d960a63f9c9f19fa79963fc236582979e62d81ee389916624289163e3a8067a4579f5e7991663f960a08f8236642a86a53958ff4cf934237c94e6090990a277895e634e29e283579f38c98fe539813e642831a5829c9e4cf93429d198d25e798e963fdc9e7b398fe347990646b90c2090990a277a0e26348dc263a5ecf38c831a582933e4d09d067a4c2426425d078a7a111727ceda3b3990a1ab99155e7e87a5e75c733b981d171bc90e1ea5b87098825a156461707d8e2619f86156c7de7678183a671642670999cd20bb9c09099c2660c19c090a6c29a94a8b25664dc7271b87626c757bf7a487626e1578b1d89d795e0dffe7a183aa78542331a380ee3af89aa26c883224482315dece320c656af039840607c50cb5a590c9578c6fe1f955df18a86325ef513b197865662e511b82a8b7d04fc13e045a865258d41649a831a503477760998220c695d105ed2e64bb831a48b413f258a39aa198f0204f815e3b0913aa1a80fe8b181128a481ca07385729049f5a05e980a60888925f987765f4417b04fa39a3c0844211396c64aa8179054c68e873413f9a5815e277a69a25881ce0608152968813d3c3c01a298849d04fe69605789de8e6813e5aba69a25881ce05f86923a88182054a86603fa6ba10a413f9a5815e25881ce060a39a3c0a86a04fa7ee9f9a281109d11a10995f619495dd109c64e19695e104fe69605781ca04f84d245a84ca9b3820ea19896244ea39a3c08bde08081ce05f96ae277a69aa1a8f0e109a42203f842d109d0fa224842683f9d053c3ce963c389b5109c4265de9f167c78c3e7c6577b446958e193958904fe69605789de084896207381825aba39a3c0a86a121977a04f8d1614082568c68a4a146413f5ab896205781ce06089de084848607281a25e099921a79c9e6e69f227c5812600c84da04f978a74559937269efa7c19b9604984da00c813e744978b3dc83063e4972d5e0deca1a79ecd5d2d74a4ac99fe2c69991446c65644647bb8a4871505ee39a05e87ba3a897715dee7ee9f987b905ec17a06087ba711825a10857772a8a3f15dcc25a097842945bce969cd4f0f82e88121f24a1b5e088832208f022208a1a9c89789286e49e5df9776220a1ee5dc8f0e5e38d1e37090b2423916e265888a28688fa3ab8bea3079bba5de516f45b88813c3c88287b9772927977e5dd89da86e8f0e3838a1623e977a3aba6f62fa8e7e3459099220c6ae220978981cc282988a0963ab4fef2d78b5a3618fed7f5dfd681c9fce30f9fd17f5dfd67f98c667fc688f03e8221902e88e903a40a78b688f7449d660d69ce9a22ccb28bf6887a218dae3699fe9a21e00236a9fed928c2fe0b99ccd8e3ce0e92841bf02780aa06fa38da20ccae8bf687f38389ea079913a3bd88f223e88fe3ab881e834620b2f08bb66024e538828e51a1ec932214a74a11cc47292668778898ca6468670b382862e9c2687309f89b26ca480f239880da1bc07a0af62ff11b8e1e8bf686b3bfa399a19c96287a4df305f815e28cc5a628c4aeb3a18dee37c8aea38568637fe9d6ea17c3627a165ef38389ea4688eb62418d9697b8691a16cd522aa8ded09bcc6209b685735f8eb9a14c3fe2bca11d34cca9e34c505b1f5875a1c24017005813d34cc8b222b905a34c4d2b22c88ae4168d29218cc461fd8861a13c8fe151a845a12ceda605620f1e8a20da11c26a0b0807624668435028ece4ff683ba0e8eda3b39891a0ed8a23b99895170c5c20c968373168c8631ca039a0cceca5c4682f3b983bd0c6cece0c6615f152a5695d3cf923dc81455cfcaa200f832509ec03a09e80913f2c0c23d88fc95cbca8e0c9570326c823156acab22d852b35c0947608d95aa4ac92ae8a7a15e5d5970251da2c65c7823656a976a5cf972e20e87c21ca89de8448a0e5d388fe) (ReplayFast.packedGroup 6 0x5de9256873977a495867e6da934a4cb862a3828d7215f9131704ce7205f9baf08f925560ac1f68f148d725588d5609c95e9b7581f20da5ea4de58132e3a521600c99a98043e70f9a11d3d9cb723d948af2a1876222b508382c896a87947731bfa2be1f7908241b81aa1dc515b1ca86fe45647eb79087e93b1cec699c57ef1368de9059c16670457db27c8f3320e872a22589ca1bfa2a23cc57a705fa7415e3db420b79ccd576d5da72981b66c955db06b81aa6ef55c7289a261108c4228408431187ce2618754a70bc9de1522e21e1af45e71afa87e17952eb15e857e52845e71af83da4ba89fa0d285e656d97a20269795179c6be0f685e652282368e294a1522c34a07445e70f695d635ca1c65748c8e0d2a38a5088ef692795ca17995c14bac6be3bd8e0e09f92ea27e9e4e286834a89ba43232381d257095d245395c54bbcb129bf52eb6da813e0f6a3f1467c9ca88048ef0b39ee11afc8ee5e986be6da95d91afc6be529834a46748ef1af94a60d288ee576919f08e981e1ab982a02697ed23bc6be5298172467981e1ab982a35c85861ab982a323893e0d2976a60089f21ca92ea604889623b8b1289b98254bad2ee4ba9d05467c6be9a5447b255916a05889e6079a2ee11e48d705988d5453c72a20e844a2fba6e68aa919d1afd2ee4baa31e604813e607823e576817e9d1a33a9d086be5f680b660097ee224a1a260a4c8f04fa2c6323a26e5f44c8f8b197c28b189fa0d29bae5f68bb652295be5da97c62109cd22868bee112978e323914e17da63672797a9734e2c652295be714c68e90d548b8b182365225baf8b183da5f589fa0d2809a56f92be4b0a21d62dc92a347a36d5e3c8420d280b6036a6ea28649833458d8d0d2c34a3b089823ef9a4e94a527f1a2a7a93ffddf271483a67964fbf383834a2768ec219b9a4e23e91a2191927d260e2760d243ef0fb9ede77b82ca74f43ef0fb9d1e0b69cd10fbc2ce0bc9dd50f3c73e9ad434b0d283ee0f38ec23b98eea260982235f8fbe9f482425274fbf3ba8ee63539821260c3ee0d289824d08349260cee64b9a3550d2c3ee0d2a41286e89823b08d7e0f388c65f692ea4bb8dee9f4a8828bfa88a5298c1e308889216298025e384463ef49830d2a1ba0f3a4124ba92ee2608dd644f4fbf2119edd260c34a0fba1ba3b08d7e0f3852a9a5479b09094a10fbc34a607934260683ee3b898150fbc34a60792da4b4a19d0d2e1c23b68349067c02600a819e9b7434b38ca41222483ce3b08982863896637b8d7e0d28ffe0fb8a1a4b692d28bf8c1ea208cb232697f6111949a5f3889202198063ef879a5f8a10e62d4fbf6eb8e366ea4d5735f89662d08df9260e14a3ff949a4b692d235f8e320f38ec2355a3a260189ce90488c644f8c125f388f68cf89aa3ef97f62608891852d2da4b48e323b0a14a90461d377c82fa773614b3548fba8cf8c0a2f94fff38c8ffe90450a39289b653ffe1c23b68fe74b692d28d243ef3b683ee38c83ce3b092d24b6a412308a1c235fa2fe14a43ef3b68e3290483ee3f7c5ea57343ef3b08c221a38dfe8bd8eb50f3cec28b98d7e94c83ce3f7a41237f83ee3b695ce16985e90fbcd7e37f83ee6074fdf89da2e53cfddd271283a678b43cf8b986ae94ca2e60f385a23f7a14a94ca2e60f385a23f78ec23b6a87296343cf94ca2e60f3896e3cf8fdf5298eda5264f3f22483ce8b9a532254896624788fe8528eda5f398062738236573a0d203797f6260c08688097e10f3e5328b98ec220383ce2868eda5e3480f959a422268a33d0f3e5328b98d7e22485723b0a69219290a2275867e2faa4121118c1e0f38eda0fbc23e57643cf5e695ce5fd828e05da1d20f38fe63f783ee3cf8ffe0878532260880d428e69294ca2e63b0a412428a5323b6a2e6169a69709094a5428c892111869235f92d24b6979a60797b60a3862a9a5a33e428a2fe26c8e224b692d22f984d22c19dd2244a88d9a5d81e5ed862a4b692d235f8c0a3048be65398dea1288cb2774669394ca2e63b0a4129a48eda9a5669335f8eb2387a8564bb92ea9a4669735f8eb2387a8564b492da9a4c46e28d8d5237a65d3105a565968cc9a5ac65334d0a2e594bc53e95962f726ca2f58d5d2e286762e78d5a2e5874c0b602e97f6307a77e40189aa8744d930aea56636491a18d5e0863b0a39a16a62031bfa201821e5323b88ee694b8ec2166a356693a086527868a08d95d18d5d2da4b4a35594ce52e3b0a532528a39a6068e0e09fa0fd94ce52e4b992e208da21e575652f94ba1c286e652f94a8ec26936087821a52b94a98263b8982994acece3b59821904e4126078eea60964133b5a8498fce0ba52862e7870a1ba8b9981a4b692d23b8a35786798158b9e1c286e8ee63ba92e24b9a19e60861c33b68ece60661bb6078ee660a614b090981d843e10e211a1c1843d7ce20f97c183fc23e57560bb08d95d52f5caaa3268bd52ccc04e1d8809290e8b317c8c3a6015a10e02f8b233d88fad))) (q (q (ReplayFast.packedGroup 6 0x50593de2118ee63958d1e70490e902ec21e47f86ee02e939250393f250588463b989c693b90ea17d8b6e34588d6090921102ec21e47f8a6629b8a762968a4a89480ba4ff9396506884e93b90ea17d80f398d93b502ec9e602e8a6e29d8a4a2998a5a894821e9fa91fe982920a47aa5da211888e80d40bb29b8a762928a66296a25222a821e9fa86ee16489e605a88da03c80ba7e640f3090a4c102ec0ba1bba02629b8a4a8a984ae13484da72f9f6e7fb9d9a0108126189974e2f140bb1bba0262a78aa681484da7664097041821e04f80964e5939247a8ee202ea5f208d924902ec13e47a9396251a61e4e6938208d8d1e641924a4699b6a438a7b24c94097087810647f872a05b80ba5aea61e258884a03c98ea2c49276496809649440f327c941a49b93e24ed8e0a274a636078898902ec02604f80ae041821e9fa816e02e870603c89621a1813e27786f62278fbe3a68e9e26d819e281a606080817a1899fd53efc0f22778a162928a662f4896242781164b1817a1159f511c1c0f2258909e27786f6299889e2928ea23a989b62f482024b1817a1899ff903cc9de1bd889e3838ef626da6060808e8902ec64a041821e9fa816e04f85ae47f86f62998a5a0098c3603c80ba3bda5ed02ec6ee98789623ef844a2fb999202e909e46f926e49d925a1648b121c1509f3b58ee25064fbf4c498ea48c416f277a7de05b8fbe3a680fe2854fbf81b88fe03fa1e905be0d29e688fe3a6866d041e26e087810605b93964e281d2492821e4e586ee97c939a27182426da91ea4c9a4e235c857e4e0981e34796ed05bc16e3ef91fe04189328ef90e6423a51602d821e4278afe8ce921f0909215427c9328ef90e6423a51602d90ea17d89c2427a0d28ce88fe97ca63e42c8e0a18a8e4a3479203090920142cc242487509f24ca3be439908e94580b6090823e46f909e1bba4e28ce81d24964fbf47f821e0418fbe05b4fff7a19f0a0d69ff93efc8463ef93be97c823e4944fbf382862a271a4ee43a85f63928d161bb93b634793a63ccc16a9d6416f4eb821e47f810605b493f95a8431200e0f2178416f4ff81d2498816e17da5f25028e0a55992d905bc1e620e87c24ff893e1ca89f24249bba2008bea02d979e088933a23f816e98f8d723cc93d9041cfbe08781064ff8aff08f926d041cfbe0878a4a2968b623b085ae29980263b9a8424e292a22c7858e3ff8c229a184622bfa15288882c200690fa04184293ffd262195821e16b91fe2998a5a00983424c182be03c80ba3ff9c4271a832282186913efc21e2928a5a2d885ae299802642c8ee6a10938a4a8a1bea008b1e0d093060af933a0a39dc20c88fbd42cd3fe97ca6393dfc94e98f427f1a2827e065970137fcefa8be47e3248a0ad13fc28e768421f08784fe1f8813e4f2421f13f895e4f38dfe1f891fe42c821e35f819d087d1fa19581e20878e322998a4a1f089d29c892122f4a6362ed919a3bf9b0e8df421f609816e3b08ed648493c68be91fa47a91d61f0872a20e80ba2008f7e08750b304f84ff4f38dfe13f87e247f86ee22786f2482896e6eb87c2972933a865940a72793f26d78efa4e292a220e857672988b693893d922dc9d222586fe249a37e41e90b21f78e3622d5ca71bba4e24f686fe1699f8d727c9d21bba636466a4e28df88964f65baf13f93ad4f3c4fe1f88df21ab92094f2c3da487525715d845a1b84dff13f92621f8813e46f44ff47f8dfe495823e13fa19649d44ff2718eda25b85ae1bb8a6e227802a1bca5ca127823e938925a13f91ae3c7a4f2395924a20da5e913fca4a2db8d16169815e14684fd495cdfe1f8823e46f4dff1f891fe4958e7237f934b97c921d37fc9c639c8d7e16b86ee29988d2480934a43990ea42385f64f392123be8dfe4f291d60d091ea47e9bba94586fe0ed9e9d4f3e772473534b93c8e5647a8836213a3d248452573b687e297c921e39cc17e39c47e3090925689d87e223493d91f8d2564d2a2761f8a5f250247e329b8a7629292562998a5a47f934a89da2524fc8ec216b86ee00989ce35f8dfe0d09b6a4c182c64eb87e24f093891f8c7c21ca883a1bf90961f8909220083b60f09db9425c6fe24b933e6ee81aa42553cb1bb86f22598b528f4a5de1ec53c721fa3d14d2d2563b0934a3b6823640492614d2c2364d292754f0c8868f4534b0f69349495c23649582421ab92614d2c242498525749586ae09093494cbcd7e4cb534b6da9339495c6ae15e864e49582424b6862a35f93ae9d291b241186e29a284424fc93064cbcefa37f52571aba5f2090940947fd3c647f86ae4f251ff4f19c9e6eb91fe1bb85927299256741934a97c93ce6da932e35ca61a4f05d074f19cd338989de07ba3c5609cd866095ca76eb823647f53c76eb93c647f5c9f6eb91fe72793c709093c5727dbae47f86ae4f28ece4f3a5f208d92554f0d3c21078d1e45e9c1317d99056ebdbae04f93c56ebdbae704a83e4f35c1370493ca1bba4e24f08d1e) (ReplayFast.packedGroup 6 0x7d935e00a81e6277a7de38085923839b2a4dba61e4c78ece4d38d728f789ce347841e04ea3d9143dcd207d802a97d940a06784ae4828d9aa108592143933a35c87724f68d1e107917a17d93ae9b092d91dcc9e63899829143c50e00a46ab1dc86aa1b49f191dcdee61ac9f8512bc02a0d381f6025813e4d743b323284ee23341f700a809607d8962025802a07d84ae067893647f86ee079a4e24d389be1dc934693c90ee438a5f26ca936e0ec931d1dcc19e366a2f107dc1f612b89fa0678d9a1bb86f219f8e2660a89ba97c916608a88fe24580b68b88f8e3c58bea32d8caa1e9819e24d87724dea1ad02ec0ba3e3477347f937a201880a1ca937112bcee606743bf8b880bb245916500ac19e12b92623b98096490877247f84ae49880ba0ef8afe00a8026235923a06789362718a0243b90e235c86ee15fa7b21078d1622a4aff2119b5e49248d70ef8096490819e560a5f63668a6e2929c1635843bf06784ae025924247f802a009926246fa5f649d83be8ec92390efc9c63b289360ef8a0243b90e21bba0d681d925a3458f3102ec0ba025a5f649040bb2bf91be23591fe12b926249a884e06780964908d9a00a802649d828202e92392bfc8d649a819e3b88096490926a36686ee2998a6e292a4e297d925a2f48afe49d8d6298940bb35c858602e48d712b819e0259242366a5f63c548ab23592591dce5f649d44af0259cd2490419f1dc809606788aa490419f12b8096067a5ce22a87eb08d91e1067c7ea1dc84ae2578d7e3bfa39a06748ab73487eb1dc88aa12b80964d787ea19c926239c93391fac8aa025935e12b8d7e47fa0e6181a37a3b08efa2fa93f238986f622781ee26d93ae4b692c626e87c221087ea8f84e7308d920a4eb81ee2998a4a18e8b2e169940a4a892da2f8857618c8bc27de477322a84ae02587721ab935d1dcc77212b48ab12b88aa1dc809639c896309091e11dce24a1dc48ab12b88aa08f926a025924247f8e9e35f89629c98bee48c49633a7802a0098e9a48e926a02592422998a5a2928d7e258a7262f48afe48c82c6789828e4894e9f29b8a7629289fa2998a5a49aa25247f925220f809649086ee2fa896249d824246fa4e2496922e395a4a642f4e9b973824246f48ab02584ae22a8bc63a648ab4f0809647f8bea3a6823e494924a2709bba42390e693ca5f622a4e9b08f92412f1cd7e3be89d52bfd2522ed9275262c9661ec49632998a5a35f8eee8d085da30d48db35f85d922aceda49d477335f87069238f8d1c1cd7e3bea2e112bc4ae1c1813e4ff4707025936612b834e2bf44af47f80964d984ae48793fd12bd2164ed87c297da2c6506a61e4b993968fb93e22f0872a20e89421dc443f0c8821d0efc83e494421f0a3843e76a417b20f8d1e5c4416f79c9e3a0da9cf502ed26a3b789362718a0243b90e21bba4ae443841e345924a12b9259025c21e02580ba05b817a22aa6160ef92623b89b6a1c1933a46c857e19390469a292d922ac3be582a6164eb470798593ae97ca63650243bf98593f105ec0ba24d8ee605b809608791fe074a2f205e83be8ef884e4ec43bf24d8ee6926824247e417b05e8f7e480417b43a85f63b989be142824216f416f025817a05b9b5e090823e6da91bd05bc17a025816e8b1920a08d9b6a498417b02e809608783be6d7a2c64ce920a8ba8d724eb870605e940a27480f23df93d903cc0f2142470705ea8410efc0ba025821e47f816e0ef824247745bf4d291bd12bc94e92143bf193857e35c89363b985ae00a8a6e12789f22968026090888647e82c216a91c61f089c220fa3be7d583be77b9ad243990fe0b885be877416f6d78095041c17e51440f3157841d02ec21e02e93fe47f80964878f7e4f880f26d7940d03cd3fe2998a6e29d8a5a292a2522138e5643a85f608f926e97c80f250640bb8b1809704186ee938809602e816e482817b08da5f2498416f090823e97c91bd041c0ba025810605b817a3b88ee64fc417b025810692c888e02e816e087a7ea1bb817a4e493de4ec86fe983a01905ec096041a4b222380ba05ba762087a7ea47f8e0e12b8bea2fb817a1bb8b128068706236a4961bf90ee4bf90e28c188aa4cc48db00a802694492fa395a30643b932a43888ab35c857e44344af087a4b2223a7629fa91fe1bb802a00984ae2c4a01a1c188aa9448e5643c91568d3928d22ae4968cc9bb91c1e5c24f644af92c938a4e08e5643c91568d3928905ee5f2074924905bc21e4ffa5f22bf40bb025821e04191fe2998a6e29d8a5a2928f1602e816e894817a4ff93969c1941a213a4ee43a85f62df92e505eca6e29d8a4a0258a6629691fe08781063c580ba05ba252358a7ea05ea4c2502a6124f6417b29b8a7629280962998a5a47f821e0418f1602e816e8948d629fa86ee05e939a4f98b12809a05222c9cbe05790b105ed1fe08781060258f1602e816e213a76229b8a762928a66296a2522718a0243a85f62db8b7e34792cd05bd39250393f2)) (q (ReplayFast.packedGroup 6 0x6ac8df636a956222c9a9e28ea1712a8c0168599a6527dc01669985c61359a926a589f66a2a1526aa837227d9a8a0059a6685988920c39aa528ec89a24088f281987b127dc016699851e0439ab227d80166999ab2691890224188f284b84d61469a9e6a48ab66a98df61ec8daa0c591b527dc01669989f68599aa527dda620059a6684b9a9e22c810e24288f2073890223c810e2c287b26919a9e1d8889a06a9519267cade9f147031d581126a8469b2a382d62b78b29171c9a68cd4003090800109dc39a8f542472b990f1051cf8a5cb4017005814600fc98e23c8116283401709d9a4600d8246005869a2a88d1605189a2226898e00f8e8e96e83266a78f9604580fa3d49aa2696875a41742770438145091c14609d9aa60c1824509dc70205189a22418cde119a6d66a082d2091c10e691403f19180171c081460059a922679aa600f824627d9aa21719aaa1c0814632e9aae2dc8c662ec869a2a889a22418efa3af8a3a09d90b26a58bae3e18f9a43690de2fe88462ca42771a686be09d8e3e6a54a3b0059a9226889060b583066a09a469b5853e95545c70919aaa0059a9205187022679aa627d9aa23198bb21a68aa23c58d9a2c38b264458f8a2eb9a9642c85c527dc116051424705182461c0403f051870200f82473348bdd00fc0166a481461c0899e6a98bb21a69aaa00f8e3e6a589f628e8baa0918bfd2eccade2b69a826ab8cba8b04bab2ea8b722ec9aae32e981528ecd063db42471a687022a8824628e92d62ee8efa4fb4bff0059a9205187022679aa61a68f862eb87023be8b0d2ebd73e4394b0f05189a224182d6119a6d66a049f76aa869a00f8e3e6a580166a481461c0899e6a98aa2091889a3c58c3a32e8ce66ab8b722b684a26a38d062c390d644d89f52c3d3fa34793d527ddaa20518bfa1fd80fa696403f6aa80166a481461c0899e6a986be42c803d267cdde27d403f50180166a49a961a686be1289a8e1339a6200f8d061c08ec22a8814610e8246268899e24089062c38f1630e8cba3399aae3af9aa22088b722b6864a6858a3a43586e21fd8f8644d90325cb8bfe3f682d60f24b0f34194062a882463668efa349975a68e91622eb8b0e28e489f0b485c11c0c69a345814626889062638eae3ac83f21c08e7e32984651c0c9a22418eb23ab81460fc84660059a92051869a26889063ac8eae6ad8d1623c8ca632c9aaa6a98dea3808e3636897660b59a811a6dab20059a92269898e8bb41470059a926a2869a05184d26ac41476a280166a4889e0db9aaa05182fa0b282f66a99a82691825a2bca56a956870243c853e10b4147226a5ba6a78f1a2a8869a0059a920c98f923dc84a21339a8e698812622c8145227da8a22480166a482fa0b282f66a99a82691a56a14f86b26a642772a880166a482763e48f721339a6200f889e3dbc4a26a3489f6a484ce698889e26388f2049a82605182360908d1e575981a4b898d11a6c69a6a982fa3db469b6a5836a1a69a820b288911a6da960da80166a488920bd9a4695a853e1a69a9943cc8a22278aaa8ed4f6f43c9a953c6c89a011a5ba6a74017005910d28ac9a29cc401708191de698803e06b810e69182fe03e9a5a013808a3d28a2a3db801528ac2463d18f4a3e283265dd8a2a6ac8f1a12e84ea6a3812669851e336a92b1477c6d26a251d702b91c704487a546dc7625c7510f1b09a9543cc36a22450e70819a611c0c89e229870142fd0b269e836669950b30dd835e6aa4f2f23c89b5160c2d21604203081802e0808135300c7d63cb45832b8a53e1608c01429c7f694f8fae3d880c1427c58e15f9589416c89a9db50572499a513efd9ce3b699bd3e3c6fe68c4f7f3b399f917fd0861a445fb17f85f93cbca961d69056429886121ac02a21a887a36c8869370cd1e370486b4be8f2e00a91b63cb930a00a931a3df9312277a61e21a92fe3b192f53dfc6ae3cbd30600a824208f91d65e992313b7c762703470f1d8870d3b2ccca2f74d330108d313a7c916a134e9b3bca875258cee225848ef27388ed2a7ca9e3cb4e73365a0712a5ca9641647e327087e10cbc35a0cb4e03105a52d2f5cb822f54db397880292d2e5e600a43ff0ffa11e294a5210aad7720aa4aff3898db126ec8862d24963163a35d23bc92a82348eb3b7a66d235c9ca8af48cf3b8a38522ac9e685d480b0199ecd201e5ba91fa395106c41a23a432f0e280b20cb47eb7549d423689d4d1dcdd420bb9cc9143c0da0cf42e70b9850e826830e0c29b6d143c2e66d89dce0c49df10b9c2e614382de0b89bc5143c2e66e482ee7b842e70b682ea0b99ba50c6c50e0c6a7b60b682ea748450f143a1d20bc8302776450f7329cc60c39cd50c6c2ca0b588ed08cca9a81741f759b96863479681067cc3208c40973838ef23ad402b07d850e00a819e025831a50240977348095143e5f602544af23e91a1025c0963b0802a074819d025c09607d802a4d7a39a1fa41f708f802b06784ae025850e4788946) (ReplayFast.packedGroup 6 0x7c856af2a39919593c3b6957514f3b8914d099c08209950b709796ad059d0b6134816557bd5a623755e33c887b5560e46a10b516f0a0916e4f4553378793fb1f093f93a6ce9a3358db1529d57e15e991d506c6f21bd92d52c3cb0e5ad540f0c89819501c02a21e91dd4fec83a8b353334f093314fbc6868c19b8630152ff4bfa20a1af53e712e93912bdcaf624653e3361859e37d53df61e98f20a397314f6c3422c953d74f58eea3b69a014f5d9f23b599f94f3d27a9c5988d4f2d872639828e5c953c720980294f0c57a16296e14efcb3a33e53b700aa4694ecc9f28d953a7214a1894e8c576387539b7f39d5e0b59e014e5c8fe2458de94e4c5664e2c91a0a1c286a1b538319392553e4c186166868a3e480ed4ded6823b696914dccbee999536f46a8fd60de5367110844e5b24d071ca883a87c41f307c98ba196984d19cd5ee194962915bcd963898672341456b2af87ad07cc652193983d067c4a215b40ef365868a15a40e703b81f200a80e503bc68e06780ee245822d4c6ceba4c68ebd3e7dc4a3e79e2d4d3c8920d291514d2e796973a3491c2cada1c253334cc94e14d1c59e3be8dee2ce8b4611b8fba122533315d946d301cc3200a8c054cacfba8cf4fe33f8903d4c9c96637a45131449dc94c7c9aa8cf531b3838f154c4c67a21d8c3283b890e8de530b2ef86bd4c1c87a9d952ff8828bbe68b4d8b3139ef928dca3636252fb988a33d4bdc9363ba89c6382862a1b8903640e904217d90e23c78e4e36f8c6628052ef1688d869f450272df90269c252eb0fd8e853c6c4423c652e78538fd14b5c83200a528f35f8ebd47bd1ee4a3964d47bd2d654c817e4b999ea47b99e2873868a6388d7215f92ea67b89c6057a13e9d0972266199d22c78846a0b52eb4b5953205f93a64e889ea289a346911a26608084a207252e747b99e26da98e24e993a2090953205fa33a25b81529d1a3466c6a7425c8a56261b998607399d20a38446211810277552d747b824267851ef4ba8efe67a8f026798ec247b964e4b999ee04f881e54c993e164862a5daa2c671499d266192d661b52eb34b91ee59393a64e8a29d4b9d28ea1f964d4b5c84a4bb481f19f8e2607989de81b80ba9e6890a207528f47b823e67851ef1ab99ea08f99e247b98ea67951ef08d91ee54c528b104a11d49bc2d66d8526b8a585f90ecc74a0ec50bb8a590b9305c25609885011cecc161ce52038849b4147fc4467c251536fb9d6e0c19fed2decc1e037887a20a900626b9151266cb7a0b282d248741c7266861905bc16e071835e47f41c74809d5d06fc1c606f525b02a896a8a091769c6525300d923148ec35e78d52330148ade910521f6e5835e6dd52177268352725521379f839e70f4b3300e8b31436c6f643642db0b6921295a92167ba82ca77d52170b394a50b6dd5274b830a0b69b5695a9cdd484d2126f482f26ec52130bfa3a5480c16e0d59d1d47fde720d49ef547ac0f65dc4fd39de91ea3f49f0947ae3f60d59d2d477c6f21bd882200a51b790291b647783560dc9cfd477dd260d99ce146de40a903837670d50571bc86f600a887a4155163444a7a23a25057208840e309a4aa20949cb272905544ee5fa53c51379e3a6223a240470118aa61704d3f34f9d3279483527b44d3f34f9e2a0da9ce534fc35e0d59d0d278c9e23848d3e3a1512f84397f65f788525f14b7b2de9db20d49dd12dec36a0d79da90cdcb7a0cd50db1bc90da00a510f309802a96d43970e59db1436c87a20940e7039a465089c22643650f321595e1439d0e606a81ae6de50e76c881b672450db7459f1a0d89e31435cb3a0fd42270899d720d49e89089c35a08950b31f088d512bc4ae44b4f935e7841a08b448713ca6a208480221214f8726a8ea620c4d131248d113dccd1e1f84f6f3838eee3a24f1b115844e5b14e7f44e960e193962934acd2a8418e7d132c4ca4ba97a13b4de627998da27964e7f162857653a4e3f2598d7e3bea24d18fc9ea18f4e1f11186e128cc17e28c4d2b34aa10651d4d2b15ea1065b94d2723189661348de9341cebe32e8eb10a4c08a0a4a5352ffd9ba1bf9a212fec23e5904baf2eb988e3b898912ecced662545ef0fd85ed2ebceea3b998992eac9661ea46973b68eea627445f00aa45a30d432f0d6838a0cb8696117493b24ea402248892e55b44733b484712c9e40a0d24b0f3878e22301a46d28dce1e3888a3691b4473216847290949f727d9b65033c0ce00b48cb2ac8aae232429b0158ade0e5829927dc9f6781447f11f9e152a8c3a60ed9e0d28edb960bb9ef927dc306733499f9a095c11c0cbb6992a635138c39e11744b312c9b05132c5924ba948112cdb0a36a9ad5075da720be9ae106cc2e226740170059a66859801669981b227d84e66ac9aa60759a9e2a284ca13884b26a49a626a38daa0108d061c08d29075c01684b9a6506cc9f60059a6606c84ca6a441b32a89aa6691801669989f615c84e269881b223c890a075889a24184e6))))) (q (q (q (ReplayFast.packedGroup 6 0x7a183de7ff80366be883603e9c66829804e1fd80923d18f5684690ae94f88627858bc20f4974227a81dd464d19240b51ff3e2a651464c3de7ff9ffa20d8c4626791927f2a11633a9719464c99e7fe87d65c24e2b38a902f0459fdd3e6cc3e9504e2b75b9bee6be883640b9fca38a91520b482fe8458ab21e487827859f828cb8af23a7a192372854a2d684629084e2b2a69bee00d82323e58f9a3d490de4648a3e2ac9fee1d98c6638a8b2a0249e162b6804a6459ffd464dbee1c68746024804e03e9c6540bdd6e2a69bee00da39e2a54f6f437a5467ff4a2f2b9a1f9267c7661d69fee8459fc9062cdcaa1141030629afa04089de8e69a4e19ba43228588fe8b6811603fa0d22f79f0a7fe86b23db9fb249a8ffe26785e5282c7d67f247432a0902d155ce263ada2de20488fa282419760b9431040c18a0ef818a065a3c204044c724997d9040c4c6634933247f8d7e4bb9afa1679f8223181021d08a2e27989520778dfa32c9782155938928bc23661e47435b0858a52f4103231896e061a1b69e58a2e824a19a24691924e48ce232c812e040964e1d051ff4cc98d263f8e9247f8e924d39f82162858e55b815e5a9534f16699914ccc4c64cc8bc6389904a9749e164f297722d2a88a32f8ca67f79ffa1f59fca84b810e4409d6ea17934d4ccd8d26be81d262498e6785a5664cc58d30a098d213159d78a298cd63fd8720269891639d2b20a385a1065c19606258d356895ea6be96060a39e16974933390888fa27544c77ec84c60a0a80d131d5ea196828258141976bea2da63f418b0629a4e1319c5213193325dc81965395333131818a4cc80fa5dce81a7c254e7079a88d4ccca268349c668ce88fe2d297724cc82b67e09e1623499d663480ae1c59bee7f281aa6399cb60e984aa1379e8609794e5675c91223f88862d48e3e1e98d5285d52532a39251639d87261786fe6214f87a079fed062c4c60628223079866e23f822203f8d2d062c4c606298e600a9c5267599e203e8f85678dc52119a381675ca5e096825e29a930230d9781674e50e667885667558e71319c520458f87a0a9f09062c4c6289a742037891206298e63e18825639c9921bd89aa00b98fe9f28e893e1c4c603781e608a8f869d04b232c880c9634d20a481a22a61ec7161f49fc93e1c9162449afa3e18eae20489b627a98fd24ac57e15e9a3637c9569131c4c624a582f8f995255dccd2a16a9f811f4d53660b951d168d8e6026990d131da4e1f49772131a71e26589b208484629e8815e17aa6ae1358fd1131d7721f49afa67984c6168a7fd4bbc59e9ab45a339c9e8608da76a17a44c735f896e4bb81861688a2e13193915dcc7d2498925e5dc8c228bf84629a18cfa854811245495a15dcd62267995ea67895cd1f4c7d207497721189f0a4ac844e606577367a865607899f6624977261e47d35a092624979622634a2fa11896069ab8d7215f99d25a180f259b87d216a59d327aa23164fc88649658d3594962257a9682194925e49895a2387a19e40d968617da74a5734e933a492b15dcc9ea64f913602697727a1587b68fa74e6064f6f08d98d124ad87a6748f6e24a58d307498d13dbc9da3838e8a9978aba5ac84ad24ac92a27a8e0e8d08f6e3a18b823518bd924ad99224a59eb650809a65c5993074a06924ac9ea3838e86345967e5a0892a365999124ad62227a8e0e3a18d16581864e24a447f0e1838a0e3847d679c4261a49fb1674d9d261e59e339ca755674ce0e6be89ea3a28e862aea7ca2f696b22998f3a46881ea6f0815e8d8492b59f96825739606115a67e067892a59b59933ac864a25895a164fd1365039e855dcd7725f8540f65c940e624587b61ea39a63fcbde4c29ff9638cb1a4ac587b63f993e5a1987a6384e47391a78564fe49e89f871664f9fca50d943e1bf943164fe27e92789de1c586a67f2993e2f79ffa9a0998759286fe59e593f595961a59791ee58c965a1428b12164991b347a70163fc1d208d98d254d957255a8bb6638cbde7fe58d389fa49e19b87162579fca549953e1bf956162ec9de9f8587b59f8bb6594530b61e9a3a4c299f962dc23659f587b61e98162ed97e1627e09e3a3a7a246d587b2ee8bc267c586f35b8f4160fca4663f582b60a957a2f0953960acbba2ef95411a2c99220a40ef065868a36580ed609cec23b3a79d607e1aa58f447f7ff847e7194dbf35c857e36f57df02d80e24fe96615f1d0e217857a7193865a61257a360e832262c57772c799b95dcd8720c899415d3cdaa7be573f347819d5cccee23b39a395cbc57e9ac4e1f1638e1d36dcee236da0f2495572335c80f1067c57e878a7b103bc19e03b571f35c857e03cc9ce03c4f670f08f655c4e5f6867564f477a64d300c03a300470f2a2870d142c9ce1425053313964d3a7c90a3a74e2b0bb905112bcef612b4d1338a8d112a5c03a2a557033048c0a307802a29e40f33b380f13d9c0563d956cb27398b5539cefa539450b3b385095adc0b2) (ReplayFast.packedGroup 5 0xb9c6620a804a1fd83b602c99da03087463d78f4e02343e7045823385482310cbc03a2a2827b417a43a95142337c29bee6be9d6e00d82f60cb9fde08c9fee32087662a39232785825a09e87ae1bba5ba2af880622a89121cc87363c8a0b63fea3523ce81363428a7909ec2327fb9bee75b80360cb9fde1d99f0a0bd8a8e3209232785a39609e83e671998123f4423375b9f0a6fb8aaa13882323f4825e8538b8e4448bda2f881ee2cf905699e89ea42e44e32aa832e6fb9afa0f98fd28538b8e4448be207b89ea38689b6901a2950f9dfde26789fa4b092be44ba45608f95bd0cbdbee7c29d6e0bd803603f9c660cb9fee2a3827a2afa3961d1888641796b23db8f5509edd6e2a39bee0139f0a0bd80367f2a81e417827a3d18f563f4a11a43781b29519e160a89ffd0cbdd6e7c28aaa331878e2f696b27f28b8e7ff8aa67a18fd2856a51d08cc2f6224401f007810e08c424f152891908cc01e7fe9f0a08c825609381128599fee33f82e20c39e167e080661368e8214684d64b18a3e129802e82d8e9e04d424f7c29ffa0449fde31da16633fa12e282972908cdf0a0079afa75b82320bc82fa0b29f827fb9e16019a56a8578546883859a02b42337fe9f0a75b836e224401f6fb82320cba1667fb84e20bb8316147a12e1469e167e0a0027f28a3e3dd84a613586ea00e83e67a19f6672d9c6609380b204988ae013801d138e1660959bee7fe84e204587ae1bba066253a79288a44e304580fa7f79c6601384e10cbc2326fb81027c2832e0c4a1667fb432f6fb9ffa0cb8ffe8599fee2a0863621887467c280027ff910210286b27ec4003951911e3d48001218dffa7fb8a827c28c6a3ff9bee1d29fcaa07803a48c9e160a88cee6638bc2672463727aa30e45844e31d2899e7f2803a4188a950cbdf0a6fb9ffa8599fee31a832e7f78cfe21887ae819894e18d97e620f97f90cbdffa7fb8a827c28c6a38a874603f9c663ca832e7859e860a89ffe9518ff61384e2b7c29ffa7fb8c6a1d2a81e03f9c663ca832e7859e860a88cee5f448631d2899e7f287d65f042336fb9ffa0409d6e2189f0a38a836e0bd82323e58f521d1800138adbee218810275b9f0a0bd9ffa0db82323e58f5238a9f0a0db82f608c8f963d4803604080fe719804e090808938adfde2678001218dd6e6fb9ffa6be8e2a0d89e8621891520b482fe7859f822bc83d2962833e07782ba40bc53a6f348637fe9d6e38a83627a19bee464902e1d18362)) (q (ReplayFast.packedGroup 3 0x3d9c667f79d6e7c29afa7ff8c5e0f99fee33e82fa2f782728b691110f9d1de75b9f0a01582f20b29f82785825a019a56a00b80ae82d853a070a6c5015caaa7f79f0a7ff8c5e03d9c6609c8b8e0158bd909cdf0a7a18fd294640572aa9fde03d9c667ff87f67c2839e477825e8538b8e444a3822f881ee3f3969e0aa90d641aa56a6649e1694f80562c842338fe8f8a3fc404b85482326fb9d6e00d83e67f7804a7fb91521d98a8e03e9c66013808f9668091012c3e67f79bee75b803608c9afa3328aaa3b2a5a2048a7ca09c89ea7ff91de2e28f3a7a181ea07f9cb606a80fa) (ReplayFast.packedGroup 2 0x3f48891015c0f67199fde75b9f0a7ffa0a631787f60159fee33e82fa5ce405747780a275b9f0a6be878a1e880560bc82ca7e09e16857a1860969172246423301280f671981127f79d6e7c289fa8e59fca09c8e3a7fb8c820be87560f99e863f4838a08c43e785382a20e096ae7854273))) (ReplayFast.packedGroup 1 0x15e1527c2804a27e9d6e0449fde03d9c6608c87460158e3a7fb8c820be83e6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,1025689333047050391561),(1,14317174956040),(2,31586864777),(4,14315832778760),(5,55399466),(6,61437099),(7,17623910776892),(10,105667),(15,59090609),(17,3910212324706831),(18,4620037652161282620),(21,4620037657529991740),(22,14317711826952),(35,1803975879486082052),(37,34020383934),(38,8812358572575),(41,27017947271),(46,62486175),(51,6836922121532050),(53,14251012465807),(57,25547326623),(58,7296520131519631),(59,25415208095),(60,4406377427793464),(64,17617452580924),(65,27026079385),(72,31871062705),(77,12252775786643),(79,115353),(80,17074704732902),(81,27020857723396),(82,16312201208491),(83,13353361943174),(84,45956761),(89,15146922881686),(91,3753621669412905005),(94,605618015212574206630456),(98,2300825099306770197671),(99,93843),(100,13357122403989),(101,2291004714435236368408),(102,27025825415),(103,1182775450379872136752),(108,20217631886863),(110,26883205769),(111,4439648897700541065),(113,8811305308611754),(114,24736245896),(116,33616415),(117,4186777297999651369),(118,33200091784),(119,29583039659),(124,8738530574004287),(125,2328765220006869123102),(126,49099411),(128,6838780099636358),(131,55147179),(135,1626381770624710497321),(136,67224223),(137,4258095196422569005),(145,16455825729186),(146,20217631100425),(147,3898512427521494678),(148,21043878585877),(153,4186670233060135433),(154,52260007),(155,6489730302249061416),(157,20218437193225),(158,525152937638898735780356),(159,34407792270),(160,67204791),(161,7614282216328854),(164,1024624368480483019780),(165,10384342939601924),(166,1108825958293239254543),(167,20217633197577),(168,62740135),(170,576527182422131912791110798),(171,31050256018),(173,24473325190),(174,30917876903),(175,30915776134),(176,30917873286),(177,15829952974470),(182,2365387082742606397481),(185,8175442374234153),(198,8175442374248489),(201,20079519484420),(202,28641167508),(203,1025688345957397175817),(204,10387101273607214),(205,3911039375384070),(207,48848043),(208,31455796395),(209,61430955),(210,66092),(211,49102489),(228,1921456566119264700936),(229,1737062235410834150415),(236,15147331850405),(239,67204767),(243,7294593028132999),(246,66450145),(247,62743211),(251,3753480931387678761),(253,4566420599288202402),(255,44912271),(259,62740111),(262,62738063),(263,6777926045398510136),(264,6697836187831438),(265,12806295993407),(271,1626381770900662671913),(279,1211143742593697291271330),(283,8777571171140770),(284,2255782325351905339),(285,34425393895),(286,55918233),(287,2364576360714484342315),(289,3969795140605266068),(290,33618519735),(295,16655125669522),(299,66444513),(300,4403832719413408364),(301,33887214314),(305,4157607685427734),(306,17066897732140),(319,898820597567143389452841),(322,26130210138683),(323,25009405583),(324,2364251538590959167018),(325,215893),(326,116901),(327,125605),(328,261619953289292855430646852),(329,10911423485731878),(330,9024343482921113),(340,33200629415),(341,4619617648268639419),(342,13081444705446),(343,195449),(344,13700725567154),(346,8354669894144648),(347,32395587249),(352,529930752651280512196105),(360,4475464653849259039),(364,4258096022131628091),(365,2180108500249846241806),(367,13420731579416),(368,2003119425784651268),(369,55408788),(370,14321487273614),(371,2180108993796886263352),(373,11052161512006698),(374,34424321711),(376,13238136257932841),(377,59045932),(378,30104639519),(379,1211263845116600732186786),(381,213885),(382,7755020111804075),(383,4620498492369493150),(384,7755020110751403),(385,34425109691),(386,25550747299),(387,17135885954184),(389,25282040991),(391,13081846043802),(397,17626205092011),(399,34021169339),(411,67224280),(412,4474127101986897438),(416,48062111),(418,16384952213134),(421,8882977828553262),(422,12674084645129765),(425,65389276),(426,16243346202732),(427,127713),(431,66123820),(441,8777498014091400),(448,1182847403522725803568),(449,33483486879),(450,2165640512876349956),(451,11406963394220548),(452,28637738137),(453,55677125),(454,59871429),(455,30657319109),(456,29577262233),(462,32407133838),(464,1034984936877921672713),(466,52529829),(467,32400832183),(471,17205419931314),(476,2143142813759340562441),(477,8883536450347052),(478,34020368058),(483,61186757),(486,17062862832172),(491,15970888681608),(494,52529817),(495,4186954599242474631),(497,16386830994574),(498,62758091),(500,4042698117328439832),(502,17137236264089),(504,4511584128113225),(505,22829382801988),(506,2365586930111887994916),(507,2180108993658642001965),(510,2310108304884669001),(511,11759150178276422),(512,11302995793047081),(513,8354667072948872),(514,32124522121),(515,9024339443276967),(519,59078303),(535,1182631054339324796969),(538,51207214),(544,30244625452),(548,22568),(551,2003119356790968836),(554,59882181),(557,610339731838715503605279),(558,11969020535539732),(559,11970670340647444),(561,9024343485289144),(562,16042431721685),(563,25854794064425),(564,127701),(565,1948551218563944980),(566,34425108143),(567,13238136269230136),(568,10913279717174822),(570,2183725488440119856),(571,2310249386641492024),(586,4331347883077956151),(590,17072550654041),(591,2199366597185455856777),(600,4265295664937001),(604,2365440418530687476269),(605,13378874294458428),(608,3850708997530957421124),(609,59091656),(610,8776878598490248),(614,1737170469835320349221),(622,16589900821140),(626,23380213668425),(629,34424347835),(632,17626206939836),(637,2143214871364120891942),(640,12393708111573072),(646,23379074092),(648,30248350868),(649,81543),(650,67230931),(651,16524813635749),(652,33461973652),(653,9023791301229730),(654,2143215221273492738599),(661,15102906911209545),(676,34426181820),(679,8536936703509),(680,4294052922707957263),(693,14863981684879),(698,317525544645654402562316660898),(701,8671810549818518),(703,2365623385046991337122),(704,66401428),(707,9022893383573154),(713,4258024827678425660),(715,66401433),(716,2165675695628361225),(717,213845),(720,8848419869525154),(722,123587),(729,33349030600),(730,63292120),(731,13378874294450235),(733,30917873289),(734,63282847),(735,6849983638355867181),(741,64073941),(746,8775229331048584),(747,8742247062897198),(748,4547521698270068782),(753,33483513019),(757,33885641449),(759,66183405),(761,8777776389260450),(766,8458014432477768),(767,2217651986957105928773),(768,3912966614556169),(769,16662251265698),(773,32798492308),(778,8918790222470818),(802,45700773),(803,59019308),(832,32140284616),(833,3665026476184084),(835,17625266879663),(836,33081648827),(841,4620463864476177085),(842,33333784633),(843,67224272),(844,4371124198607381),(847,3393192961734897709),(853,4620534434000105634),(854,34005413012),(858,6777925769848197688),(859,16317309628629),(866,2143215219699798538288),(867,3850712377360981727812),(868,17626190929063),(876,63283395),(877,2183724109344566825),(878,1797563733255189152696380),(879,13238136266076215),(880,11971292707461705),(891,17625670340792),(892,65355417),(895,33483484847),(896,32128201383),(901,8918925657080994),(903,5769119446055542313),(910,62773993),(911,33484301001),(912,4529649418902523554),(913,277681294174377073327816588308),(916,6003201149542381628),(917,24206461151824),(924,34407799979),(925,66431641),(926,17626208790764),(927,8738530569809983),(928,17626207213756),(932,8741134645874719),(934,17418436305570),(935,30918659735),(945,4406376756714057),(948,2365586930112693301290),(951,2180467588098120782405),(963,12806297310866),(964,33483506384),(966,32257892909),(967,220001),(968,27030013074),(969,17349582640361),(971,17209454072986),(972,64072388),(973,7335878509758284834),(974,16318114931866),(975,1737170469836129591343),(976,4548088990866187418),(979,203529),(980,207625),(982,199439),(984,207631),(985,3912966606691850),(986,30917873295),(988,2310249383822924361),(990,31865278661),(991,8881872275030092),(992,8918513877615778),(993,2365369490963500667452),(995,2328764791741979333189),(996,48053913),(998,6489096433257451560),(999,2198555455842092605487),(1000,1967268544432590345),(1001,16524545215688),(1002,4404009124594541730),(1005,215849),(1006,17279518606498),(1007,4548369568707702856),(1008,14504765730877488),(1009,7446252704254422550),(1010,8881878316899368),(1011,34426185915),(1012,4618312797868064813),(1013,217901),(1014,211759),(1015,15414409084972),(1016,164655),(1017,8777500148940844),(1018,171823),(1019,2217814751799714344598),(1023,2365441266262491559981),(1024,17209452237973),(1025,16593392077966),(1027,211767),(1028,67236577),(1029,56716953),(1030,59091663),(1031,211771),(1033,605617870180183776713242),(1034,32262415015),(1035,3987880045701328551),(1041,222017),(1042,33603810979),(1044,12885122160547343),(1046,33610372250),(1047,9293627406422532),(1049,17074301029576),(1051,215881),(1052,17341768331833),(1053,219977),(1055,213837),(1056,8177095001846408),(1057,34425396407),(1058,219981),(1059,211791),(1061,3876132708717081),(1062,2183831177381321289),(1063,12528182915614),(1064,1736990112672211292710),(1065,1025255083605281739782),(1066,207697),(1067,208721),(1068,1948551218833166868),(1069,13355111497359),(1071,8318034482592301),(1072,219989),(1073,7444104811786046486),(1074,4566138367582494370),(1075,12393710260369481),(1076,7444245549811274778),(1078,63276686),(1079,208745),(1080,215929),(1081,6485626675287065),(1084,11688991352199753),(1085,48050824),(1086,8174891275718697),(1088,62741675),(1089,16592585175700),(1090,5769115391336929833),(1091,8531211577286306),(1092,62223531),(1094,1182847402695671443501),(1096,17625803759290),(1097,17419646130364),(1098,31856088719),(1099,15420864111148),(1100,1155123526658519496760),(1101,4620602808132525227),(1102,3826102160669832216),(1103,8777499085992098),(1105,13414050196123696),(1107,4265084947042863),(1109,217969),(1110,2255783218302982729),(1113,49102486),(1114,64072345),(1115,7755018096434842),(1116,26086294679),(1117,55919769),(1119,34418830032),(1120,8670227165942407),(1121,27836125838),(1123,5911824787632853512),(1125,31328407749),(1127,3102076522762760),(1128,34426186990),(1133,8316454741559341),(1137,8177644761352329),(1141,4186953911373992582),(1143,62496963),(1144,17058161259048),(1146,16378903742089),(1147,55617612),(1149,181065),(1151,27021394594313),(1152,1736990112678251876900),(1156,2198555242800705986090),(1157,1737170468588169218580),(1159,1737170467761924885000),(1164,1034912703361620644356),(1166,1810957439385584294437),(1172,2021311945312586249),(1173,5769118896299732521),(1174,14320679863449),(1178,7755020648674987),(1179,1700095637231528856072),(1182,32260022326),(1183,34422222495),(1186,30920232591),(1187,33619827902),(1196,65073192),(1198,2327592416238046829608),(1205,16382399448718),(1207,16516068172312),(1209,2365459280661547384877),(1210,620167088699699578370881698),(1213,591413968056697370734640),(1214,9024342397115563),(1215,8882982923577421),(1217,32400839855),(1218,17349579168352),(1220,30253348527),(1221,2328657486705893898286),(1222,8742661544067262),(1223,34425134283),(1225,9024343486091465),(1226,4620463313242916002),(1227,33483480735),(1231,3876132708717076),(1232,129785),(1233,8777708599864994),(1234,33483484825),(1241,17065815597613),(1243,13412675535002154),(1244,3396510735838144127023),(1246,4548369563070558238),(1248,5769118896031034921),(1250,8670227172249238),(1253,17625670340759),(1254,2143575933531698788393),(1255,17415610668219),(1256,5769115391336668713),(1257,3027142944476187890246),(1260,7444245411029359130),(1261,14179742852239),(1263,4620463520475881648),(1264,15417615610393),(1265,14320815146638),(1266,7893829671753767),(1267,4331349471951634471),(1268,62486199),(1269,17349579178572),(1270,1116640152277191303955004),(1271,8878992097581095),(1272,17143959761079),(1273,1163965779446771054632086),(1275,8812753785548463),(1278,22962928652814),(1281,63298755),(1283,4475464934907494443),(1286,62490254),(1300,27026076310),(1314,13353363503148),(1321,4548366676045918265),(1337,46481046),(1356,2309262226121593358),(1361,66437819),(1369,13378874296015405),(1376,2198664035231133680786),(1385,8742243837465118),(1386,17073763356869),(1393,26080788110),(1398,6627326236325913),(1399,17067427557437),(1400,4186954599242474632),(1403,910285580455689301588471838),(1410,8330248493599),(1427,8388202033915022),(1445,17005177570466),(1446,26080782982),(1447,66418324),(1448,66418329),(1450,6795584262119384086),(1452,32275028708),(1453,3591766269508623),(1454,66437822),(1458,1182847685273247051831),(1463,33617702575),(1467,1182775522677467684920),(1472,16662522611874),(1476,34020357794),(1479,8606197249591),(1480,4406372991791159),(1483,6556820586132537),(1484,8882984539452000),(1487,605618014156215318244912),(1490,17074694967884),(1491,2143215220250354151984),(1498,59088543),(1501,2217651559315804569641),(1502,32829983),(1505,33616919735),(1506,1921997983236976035849),(1507,1736990112672209195556),(1511,62484127),(1512,2069392429904041630251),(1513,7894104549654071),(1519,1921998196476869644842),(1521,14821433001930281),(1526,2128801100641636886),(1527,1579339598703426710835742),(1531,4620463863264015013),(1536,17626205091995),(1543,466007999471389801080873040921),(1545,4547522316747456570),(1546,8882974870493720),(1547,2291004501675435114008),(1551,66184941),(1563,2328621562773196088474),(1575,2337916957215948884013),(1581,8459663699918873),(1582,67224241),(1592,17058566033993),(1594,31777311),(1601,13378874294446651),(1602,32810306196),(1606,6867998037942250040),(1615,16588422595737),(1619,4547101280164678202),(1626,1182775451479383765040),(1633,2328115853520171993630),(1645,32400837807),(1652,7895482433323089),(1653,2069861438133747616310),(1654,16520375747153),(1655,129749),(1666,23381431069204),(1683,67232481),(1685,32805065364),(1728,4512129939542990498),(1735,2143215012239865051183),(1738,48053914),(1739,8316176096614425),(1746,14311925762056),(1754,93855),(1761,25549696675),(1768,66433237),(1774,22967089928777),(1776,13353361941641),(1778,2180901626364667392041),(1779,15212555105970),(1791,13356182876820),(1793,34558303977),(1794,2143575159334322085929),(1797,55930521),(1798,8597930657007764),(1800,2328765536670262053012),(1809,26083140742),(1812,89759),(1819,8705411282995336),(1820,31769119),(1827,3176525669672703001),(1834,57767572),(1866,1626381700530844226084),(1926,2152799587730993481769),(1956,7009926146103710212),(1973,25550745776),(1988,4258729892200407117),(1991,4331844939383365678),(2006,57905),(2008,2180108993788552179239),(2010,310057506563106747073982512),(2020,2143575789694988882488),(2025,1737169692405041231920),(2026,16929735394966),(2037,4295746327954907708),(2058,4619998340851210825),(2060,2199422119911302156368),(2072,4548441592918277295),(2073,55675557),(2074,17072536498296),(2075,49888918),(2077,13238136269205017),(2078,17419644021436),(2079,63036135),(2080,8742592823282888),(2082,6597218146119605291),(2084,33468265096),(2085,32126885035),(2088,34422226107),(2090,195393),(2093,26080786054),(2094,17063668111385),(2095,64326293),(2096,8847113526539938),(2097,65887403),(2098,8460704180427947),(2099,8671395410446998),(2100,41757838),(2102,34425402046),(2103,2291726768534783802392),(2104,59095241),(2105,66450110),(2106,7895063669542943),(2107,27971652783),(2109,8918855591234236),(2110,4548370658686720617),(2111,17063668138540),(2112,62747819),(2113,24467534393),(2114,8742249091680456),(2116,59091664),(2117,61182149),(2118,199463),(2120,53310635),(2121,1700275777848295575077),(2122,203557),(2123,101029),(2124,49114777),(2125,25684435627),(2126,17625670316183),(2127,27019522708),(2128,31319215759),(2129,5786777945588386838),(2131,62217387),(2132,121509),(2133,17074705257188),(2136,8670227170405511),(2137,119461),(2138,46488689),(2139,26749511816),(2141,59877573),(2142,15417622183993),(2143,15831162249895),(2144,16588417604744),(2145,31320526470),(2148,16933632445590),(2151,34020361378),(2153,34426182846),(2154,6777925769435049497),(2156,23932512403),(2159,34020351647),(2161,66446049),(2162,4566174034208326818),(2163,49888921),(2165,54366895),(2166,17418838702235),(2167,15243637544742960),(2170,59093200),(2171,34423030473),(2173,65389264),(2175,6001896435775735816),(2177,59078292),(2181,8670227180917398),(2182,17412108399750),(2183,34008024223),(2185,8918652257928354),(2186,14663336150150),(2187,63292111),(2188,4566137400944844450),(2189,17626208790748),(2190,34426185948),(2191,5588619561984085017),(2192,26080788119),(2193,15144372487327),(2197,5984586550283639364),(2198,15971963998856),(2199,41756302),(2202,8777496132153506),(2203,123617),(2204,63292105),(2206,34418833609),(2207,67224265),(2209,66437840),(2211,64327877),(2212,55939225),(2213,54105771),(2214,56966798),(2215,28102444191),(2217,8883537143515285),(2219,3970570571987646106),(2220,66437845),(2221,4620356520486739643),(2222,174925),(2224,32274997927),(2225,115401),(2226,290681581417453893118873634),(2228,64334021),(2229,29583833242),(2231,34424323259),(2234,7893826725527609),(2238,34423008943),(2239,8777502049010850),(2240,56732356),(2242,17626208786652),(2244,33460398216),(2245,32275028713),(2246,13353361944200),(2247,28639315097),(2248,17213078738074),(2249,65352328),(2250,61188293),(2251,7614420870335624),(2254,41759374),(2255,34425402094),(2256,66450158),(2257,13353363518101),(2258,17143547118745),(2262,32939020485),(2264,33191962760),(2266,27026076308),(2268,16522764378669),(2269,8706511870202504),(2272,7331704637832846),(2275,9024618631385788),(2276,115413),(2277,62230725),(2278,67224217),(2282,4511881036793994906),(2283,25550747314),(2284,95927),(2286,4620357760126649506),(2287,12393708110519885),(2288,34423010991),(2290,9024412204522212),(2291,17626204326588),(2296,6633810031202572845),(2298,8883674980380335),(2303,16042699105430),(2309,2310249382204698132),(2310,8812202962820250),(2311,17211333909651),(2312,14871640497319),(2314,9023792384925871),(2315,14595412521561),(2316,67224271),(2319,12706511497464836),(2321,29577264788),(2322,310076423789508079160162360),(2323,15969947823752),(2324,25550470798),(2327,26088129695),(2328,6849983638758520891),(2329,13357122403982),(2332,129761),(2333,8742248554809544),(2334,9023788612148395),(2336,62233803),(2338,8460704186473646),(2340,12393708110518857),(2341,12393710260367437),(2342,12393708110520397),(2343,67224277),(2344,3392558803611570697),(2346,53304491),(2349,16518872343113),(2350,4258096021861596205),(2351,1755833598076016681005),(2353,33348770537),(2354,3392910653373043239),(2355,27836124337),(2356,16655125669525),(2357,4404040798633553060),(2358,4185967233640484909),(2359,4185825808144715817),(2360,55937177),(2361,7895059513266784),(2362,61180553),(2365,4114897281032227976),(2366,2180469699504447461961),(2367,34022468292),(2368,16383071587465),(2369,34425360023),(2370,14183085425233),(2377,33477169798),(2381,10351839440555529),(2382,9292596612697092),(2383,20218434833935),(2386,32123735686),(2387,4042484117348831247),(2388,31318429318),(2389,24473325193),(2390,30915776137),(2392,24473325199),(2393,32125836455),(2394,31320526473),(2395,17694253765350),(2396,32125832838),(2397,32125832841),(2398,16524545214664),(2399,8178677567555720),(2400,4040582103040015896),(2401,31320530087),(2402,16037322251431),(2403,15414394378265),(2404,10878103869470),(2405,7893826707930648),(2407,120485),(2409,10878103867422),(2410,15413589069855),(2411,15143566396058),(2412,60644523),(2414,62236869),(2415,17693850062024),(2417,15419376713753),(2421,34426185964),(2426,27970078361),(2431,17626205108412),(2433,63036099),(2438,59091652),(2440,33737497771),(2442,65367705),(2443,17626208524476),(2444,2217904611379285953678),(2445,26130208037435),(2448,25140472974),(2449,2328765360748401608852),(2453,7047336048251416),(2454,23376050819604),(2455,34021163708),(2456,13246177388834871),(2458,64078549),(2461,8495335842613384),(2466,5769118896299470893),(2467,109243),(2470,57767577),(2471,2365441266812247371821),(2472,3393263881845549202),(2473,23380216818244),(2474,8883537272993455),(2475,17617467302016),(2477,6977933679333511),(2479,2180253249584195723309),(2480,13378874294442541),(2482,33347719880),(2484,25281250964),(2486,3396510735975717298221),(2488,2254762350482360162346),(2491,1182847509348299599920),(2492,11977619694104),(2494,2254760801820231104557),(2498,5660923447027194394),(2499,66431689),(2500,34008024198),(2503,33619829423),(2504,65397473),(2505,33080047279),(2506,2301058793629967282313),(2507,13838695608980),(2510,8917963847602824),(2511,26080788114),(2512,54345366),(2513,13838695612057),(2514,13378874284209709),(2515,1182846133996286138906),(2516,8671741968487078),(2519,1182775450175730380841),(2520,15421669438041),(2524,13378666520409645),(2525,16383071558791),(2528,852275716119722388996790808),(2530,15102904761359949),(2534,49888910),(2536,65893547),(2537,15146519451290),(2538,34422226103),(2539,5408123596130246189),(2540,13238136269221943),(2542,17350658479828),(2543,26887401609),(2544,33885903591),(2546,63036067),(2547,14251955674760),(2548,9024343486066841),(2549,33349031657),(2550,34425127632),(2553,33349030563),(2556,7614279932783750),(2557,8459662894612511),(2558,164653),(2559,7894101596861471),(2562,31998186126),(2564,605617923695613860404781),(2565,8918514539257506),(2566,30110433329),(2568,3507191623460580272700),(2570,16522784849969),(2571,2183901135422660664),(2572,2256065247200976952),(2573,8390126304813617),(2574,8883534307066414),(2575,66403993),(2577,8671190059674791),(2580,31317642895),(2581,34425134270),(2582,17625668504248),(2584,2365441265849369393197),(2588,67202719),(2590,2310247731867973165),(2591,66437791),(2593,4620286973400348729),(2594,8777501367689890),(2595,23798297750)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32901,get4 s32901 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32901 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x722838e779486321889f52b8e5b20ae4acf3ab89d69884aa3828a6223ad4a9b2f192f91e2c01e012878a284c11633a43970e59e09276dd620d89e75218c8620b582ee6d048db717887f70b836270f48736df9be60ed9b15218dd626f782d278148237ee9bd60bb9dfd1e7ca2a9ea8eba23ea4211e2c34a1188ce247780fa1e2879e7fc9fd279e9c5e27f83b6a0e93028bf479f477845e27f879e2d4a11615587d64eaa2fd1e7e83a1b58a2a17687d6096a5861559172365a0ce845478b043846233891de097834692a833e8318a42294a2fe07b8b62275905a23e890e93d46d73df99f5176c5da7839db20ed9c39176c5da2a883aa71845db79f83c270f4557756836279b445f79c83627574397733836276c404b0ec804a276a5fd012c3960ec845e007804a27786a67bf85567be8c622188b262e689de6af86d6176879d1b5cb2630c9101155cae61b58b262e685da15546d72ad8a990e5c3b29c8804a0ec86d633f887221f845e7be801e3089abe7bf89de1e7874a9279ef21e29f061369ed236b83964ac479f2c98b5607b926a8ab478b3688e361c78f8e681471f3688e3667346d701286d60ec43970ba831677483966e543b31c7879e007804a117878a2369efe3068c2630383b233f9efa00a8d9a00788227c18dee38d811284b84d66e59ef2726876234c48c72cc9b951e7c79e1c7c01e012845e1e288da2a48d7e2319efe7be8c622b88966254871e7bc93d64bf86fe28448c71e2801e012a166236479f007804a117878a0ec8cfe7be88da7bf8c42231871e7bc8c1e00a8c12302882233b934695943b3117804a32b9ef67bf878a00788da2d4871e7bc87d631083b247b8cae36c8c0a2d18ae62089f063ea84be7e9478b117801e012878a1e748330b49b951e7defe2b68c627be8ace7bf8ada3189efa2a48c6e7bd8b26744883230c8402774888e1e79b960b4833133bddd20448cee0d28fa26e54cef44080fe3cf478b0128c22117804a007883233b9efa33f878aa0e83324409e2e04480fe6e59c4a3cf83160eb9ed23809eed33be16620c4c736878eda6844c43095825e2c94b572c98b9a4f64b3f1bf9fb92c8cb220b282e27584b2373382fa7814a136728eda66e48db2c98b9a44088da00645db19b88fa1768019155c9de2c98b9a2b9a0ca4f681ee1558eaa34b8a1223ca2b5155ce26155a3228b74ae35fb8df92b3cab68554a9b89f8b551c7cace1c748c735f8e3e13688c520cd1022c948230958be51e8cd8616788c50e5cafa95643870e59c3e0e19c390e5c38a0e5470b1d8905d1b5ccae34b404b007804a1178a9a1b590127bfa62e7c08c428cf87a228288221c284da35f9f0637a8e3625b9a3a09095791c2defa8cf89aa35f9f027b48dfa1c2831623da5026e5482326a82562ad8b423ee874a2bb9ef22b8882203f88312b8c88e7bd99da1f599f1282d7523b697611c2defa36682563558a0a1d2888e7269ef27bd80421f587091e8d4163b693f11b5ca9a1179efe0079f02310804a1e89efa2c8a39a21886d67b48dae2cf975d218e39a83e9f062188ae22cfcdae16295752c8defe7c08c422b64ae31369ed12b6ca922a5ca9668d8eda6904a9f89f8b652a6c04a8598ced2a5cee65cc471f234871d282c4ee37b499f1a1a7a922bc8f623e8b068ee43b325489e60ec48635d88ece5d747a385980491e2d8023a084ee2c046ef0c482de781430f0c39bea6c98a9e6ed46d71368e810ffc8f637a43330cc97563b697650e3ce362a7430f6f88e366fa430b0c39bde0c29f750c3c3120c39bbd062caf237981890cccece3b997590c9d2120e3838a718404b01283260cc801d012c01e0c98b26744804a6e582d277483067be82fe7b483fe7bb86ba00742f375982f275746b70db9fe10c9c3261138049152c54a6d08312758454b0be82f66f743ff0fea5890f9d78e0bd82ca6d9404b007804a1179b960ccdefe2c986360448cf67bd89fe34b93090c9c34a00742731bc92d509be12a0c9404b007804a1b79d127bf9f027be80362a683322b68f9a09b87461d882727c1433305191150cbc7620cb42738a39ef1012c01e2c983e633d82720129ef67bf9abe7c08c462dc86360cc81de27782f327f9309012c01e0f982720d280520bc83fe09d8fae3d4804a7f49d6600d8092138c7461d6a1167ef43e709c845e7449efe7c080362a680fe0f9445f1b7801d0ffdff20db9d690f9c5c271243332b883820cca5350e7c25e830a7a1012cb7201242f331c8c5a7fc42730078b260d282727449d6675a9cce0ff9c2e0e7854a2bca5860af96be0088bc218d92b909cc01e0d28b2609c83fe0bc83e67bf845e0fe86ba92e445f6afa5860cf845e7b481de962902d0f9c01e0d28b260f984e2152c3fa1ada4b9138e0c6961a58a0cf853a1d7445f013803606d808a47f8f490f9c34a0db86d67de42f3712836e7174273774836e782423301380c1040caf20f4a559015c416117404b09d8ae20e68331007c10200780560438049) (ReplayFast.packedGroup 6 0x9683ba380a0e5050cb822aa814231b4057004a1520048bde0ea8e0e941805628a899e8d091a22cca38e23e854a019a7f1015ce0e0ea80122e08416015a0e63aca3ce2cc8d9695d8549050cafa096a4c634082463a78141231ca522f8483375a9c2e0ed9ce90ebcada468424721b91862598a6e26483ad050c14234082463728de6885470f1b788c671246ef7568a967bc45ef00e870d0fde85a4ca40572be825a30c80550eec3f637b43ab0ea83ba30880123268ca617ba15285380f620c83865b086de28245ef0ea83ba3078c220048ca23268ca6854a14e1bb8c3a0d2a4da05b89fe1b797265cd9dd27449b9620e92510eec5ee0bc80122768b2285483b92c8c5ee2eb82f1276c3aa0048c6e17bc01285485ee8e38b320ee883117bc012276a15238383aa2e08c8620c8c7a17b8cae03f8b224aa89ea81f92e917bc01285489da20c8c7a38383aa2e08c3230b802a17b4caf85383865b18eea5b049db2768465321c3aa38e801131ed2a63ba929931bcb823c94c2767699ba67c883a6834c0f27a81ea26d4c0735f93252f3dfce6f687627ed4b232c88c8631e9ef92ebc99a20c4b237bd8c7e7f34aeb94299d12a5c35279b4a6f1bc86f64f143ab2a580120ea8a6e1a58d7e27591112a5c0120eaa14e8f0911129bd1122e38bda2ae8fcd28ec9ea4e746ef28e9dd228e86ee6d943ab0ea899b8548011236e85686986950ffc3fe2c146973098a95176e83a2c88e99155e22646843af0fd8ae90eac3aa0eb82f28d08b310ebc3ae0ea88da0e1842a0c343ab0eb899a17685563f286de0ea455717694060048bca2f3a342155969629b45db26683ae00483e620c8aaa33191de176869603d8385176c0120eb883233191de26685da0e1a342468a2262c8d3023b9930d0eaddd278b83aa7c04697a0e8b3a1a5a2fd266c3ae004842a266940603f8cfa2c883328bf92b63b692992c8ccfa2aa8bca8d08556432499b0eb842a236c0f60f948332c89dd29329ef90f9c8320f99dd1176c34a03d88322669ccd155d29a3b992ad0ebc0fa17683ae155830f7c78bae8d0830d155c0121558fca4a08e99155c0123358cca301939a15587f62369c39155c0123328cd64e689fe4c0987e3a6882a4c7a8390ebc46230383ae155810e6c54c0f0bc89da2cccb323b88eea5d54b335d48ee65d743af0ee84620048c0e0438b3231b8c560eb4c6f2cc8c6e1fd83ad31bda0e31b8eda68643af04583ad31bc9da8e343af04383ad303caaaa02a579301de0e7f982d675a43b30eca5850c9c3263e7430b0c29efa7b483166e5454b1529d126e583067be43b32bca55201e83b12ecca420d14adb3658d91018c06246043870e18f3d29bd1a20cc4a3b28e82e20b79bdd282c11227f9ef520cc3e620c9d110e3cc0e0e342f30bc8a09276e3420fca0e51a5ca7229a93163b693010ecc0763fb430f1a58bb10bcced63ba975909cca6e1bd8c0609c40130bc83b200484650bcc01200783b20bc83ea0f8a8562b642f30ec811600783b20bca16627680121478e820438ada0c38a090bcc0120ec846600780122b682f20ec83ea0f8a855318de527de836274c43af0eb9bd90bcc0120ec82f21194adb2b68a92309ceea3b88ed668f4c0f3b58eea50042f30bc81160ec42cf0b390a277a42cf0b382d29289d310b3db420b39bbd2ccde0e75a82d26f949db2769fd23189fcd276cc6e31e9fe10e3d4123b693e90bcc3b20078012276838e0d28396117810e31089fe2a482f287582d25cd8a0a2109725276c3de0f58eb6828a7a10e3c01200783b20d28396117810e31089fe276838e8a3a1163a086ba2188c7a28249db1d6998a5c587d62cc48233ef8ee63b399c1155dc2e0b49c390ebdd5e0b49e010e8dd6a0d89e7d0c3c30e37b438f1559fbd012c04a7ee87666f5404b1d5875a6f740130eb801e012838e2a48cb232f83de0e8880a0fa8a12147a12e004871f1678ded004c7ae0a088227f380127f49fb67f687621c7482327f86d620889da79b9fc6368940d208dfe21f59fb90e8c01e0eb804a0e383de0958a9232c8cbe147851a2928c2204380fa57188223f283320e88dee4d18c2612986923a981ee186482384b87ae00788220c38deea0e9b1e27680120bb9e01276c9fe1d599c23b399bd0c3e12e13584a60c343af007804a0eb838d236dc5a0b59c2d1aec9da7f843af0f78a9232f8c2230783ae106a56609f86ba3f2834a11788da27fa54d1aec3ae20283de32c8c0e380834a1ae8b250eec10e21843af0438c220f78a9232c8cbe2188fca03e834a117839623689fe0e9975a5c98bc279e43a30eb9c3a0e89c3d0ebc3ba0eb9db1310db426f883626df4c277159dfa0e99e69117c45e7f4438f2a4838d303cc0e7589b420c59d31303cc0e0bf83026f74c0f7dd83066ef4b577f99e760ed9c592ccc2d27594b2779a9d560d89fad284c2ba28f851927dc16a819478b23e9c6d0e3c78a012a166284430f208830e27d82ee7f89fea72b838e7d749f77829e12)) (q (ReplayFast.packedGroup 6 0x1c0c92646745db2748e521f7455f1f0883a22d441f34789ce107855e918432727383250eecefe8e4863a19183ba8b18f023b089fa04f8bde1c583ae176897e296870e26688c6115a74a46687022cc98ea60ba4fa5584b332cc9449176cf02191813e0ee897e2c843af55e83ae55f43bb3bf8f022d58e322f7823625f863a0eea39217688c68b1810e2d99f5a5699f3d176e2c65a29642589967214291ae4308dc21764b573bf82368b18f023b08646179897e5a396921158592251841125fc3ba044897d276e2c62768a965fa4b231bb95792b6cbba2f0965528ac4e68598df525fc0f60a1455b39085590bcd91a0bc48db290a475235c89a61b4883103a45121ce65a235851625f91a6559479f35ca23d0eec3ba3c08ec23bf887206bc1ae3238e3204fa2c618e86222f788da0799b2a7148986132888228a879e5284a2b1128b1228a86522c8996a34791ed28ad7b23b197ad1e7d80e5fa8bb61e748db32388c61c388da82e98ea57088e73b195c906bcbba115813e8b1863a18889760799b2a5da9c5226181ae2b68a2a2d58b2253488e65464b5753c8ec653f4a2b54995625548a2a5314adb54f91ee53588e715f96c906bcbba11588e62b6a74a46c904606b85922c8a68a194864e60c41af9d291b241191ae430845607c86e215e81ae635a65a6404adb11591ee2738b7e46991b243890462b68592347a0769a2865260d4adb07c98ee15e86e1239c8e62b685922d58ec65b298a52d5d92a654914e6114adb64d9966656984e28acbee45648e747b994a23998a925dcbba115813e8b1863a1888a2a26689762968ada63a8b332c894312b6e74a46b908a2ee952643c95611c0c9d2382813e8b1883621d870283781d2078956255488964ec4a5b54f98ea50d497704fa2c6986a66a406a1121be8d1620d897646b91aa4229156325a0de074953e55489d28954a2b38c8bde2ee84568b1863a2368a2a2968a969d2823646b91a643090e22b685922c8963a34795ed2c8cb122c3c8561c04adb59d9646996885606a9c0d2a5d1ee2738b7e46990e208d965a58c85923478d69296c45620d8a5a08d95a61c04a5b2ee845647b89ce2df91aa4558236325965a2c4963128ae2c62768a0a63a96163b1961d282c23658a49db58681d265248730ee8e323c08efe04fa2c618e89da527877660881e66ca8592261887249e49db0ee8f023bf813e18e8ec218889da55d95061bb953a0799b2a714a74a49e92de46c857e193a1dd276c3ba3c08efe8b18ec218889da28281e66ca9c52261927a15e864e28a8bc29d291b241186e2110989a5b2988928ad9fe5c891ed282cec23c083ba3bf8e322768bde8b185da2f0a74a23691ae43082365a296423709671276ce322f7863a188997a65188321648bc20799b2a236927a5b29961266d50a5de942d239c5925b248db05aa66a1349b2d231cbb62ee95c25de97e921cd8225ee9722602483365e977a589479f1d186fe1c59c0206d9f8a06a84ce72e476f41f85f636e470f528977a50846ef511977a55d45db5958efe5de99fd0eec13e19183b9151c2365a243bb18e85460ee8ec218885da3bf9b6a65f991e529864e8b1976a71499ce68798a21128bee1b890324239bba68145db0ee8f023bf9a41151c5460ee8efe0c3455708d968d151c6460ee8efe55f43bb1918f023b0862218e85e68b181d20ee84560eb894616484126da976a714855615186e240e903e438915686a999666a98662ef9371155d8da63c98f64539841104d65e5928bbe2c488563259f6a45788e641d876e1bea61a66143af8b189fa55084120eb43bb8b189fa55e9a020ee99ca2519b6a5da898649e9a1a68b8d7205c97d9151c64e1969851104d76a714952a555914e53243bb5a3809a68043af55e9542582944d0eae74a47b432727491ed0c3c2365a442f3273a8210a1c9de8a68a0d093c82e20a88f62648a0d091c9120a141430138335007c01e004c14203e8011050c01203d83aa004841a01c81429548246266854a0bc80fe33e42470ea8012050841a0eb41430ea8012106899e0ea8012104825a3da8a3e2968b0d012c04a2f3405728f88c5009c54609340130ea825a004a15200981160438a6e015a14e0508246329830e17688322d588720c183b90c3c026091801232983aa0458a6e015825a155879e2f1a33e26c8b860c3853ea168be10c3c2b61a48076a234247009805611941433328465015c0260ea83ea0f884622364027004a1520ea825a00990da015824685383260508cfa044854a1558fc9050c2460ea80260048cc62bc8141091c05600990da004a1520ea825a0c3824633e811215283bb1558331091c0260ea8012331a2fa091430f01580264368c3a004a1520ea825a366a3c28bf911233e8886044a396152834a936870e1bb424795a811d015c02600483aa2be8ca20158143956811d015cc22009c012015a14e00983260c34027015801285483aa2e08afa30da55a0af8026050854a2cc8b820bc8afa) (ReplayFast.packedGroup 6 0xb185124d992b2199832219c85760a3828a1b84673635a87a63b466f3c58466792466761da87a6184513643940e624975666f99f6684828e0878bc220e9dca1198cd23399e210b1cedaa0e833220886d631c990e503828e087883a042c10a76f41f318e820204681f265c824254241f30eb9b6a18e82020469c52289866e19989c609081f22de955254f8bc29d2883e1f091ae3c7908a92687de247893a1bea30107cd4c60c8844253a81f204686223c595760cf8bba9dc9ec246691b29f0901e41182c617585121b8466718e81f20468622643956e624857a110866519bc63a0eb9b6a0809c52289811a3b6a83a0cf990e55b940e15e990e5d5841f16a82b60a39dad0ebc202046862218e83ae3b6823e81a962a4ac844e19b8672107901625a9646a1e965919bc2020eb811a81a92b2113863a08f962a3b686220838e7e107d60e15d86e240d85f69d296590ebc63a080811a18899725a0865607883ae81a9756113841e6438576199c6e240d85f69d299f5107c20e624a74e67d43af046820218e99725a086564fd93fe3b086961b786da81a83320eb990e107940e624869214bc28e2768a3676d8a3e0ae441f057811a1a58ec24fd93fe18e997267da31e26e9a26208855e684841344889aa4c143af057a2fa166940e0eace72072810e78a428b3f883c9080c6223b382020a289360ea834e05fa06e059815e0549b6a192a13e9d083ae47b841262b98465bd992a2008e1d104e87a9d2999a9e291ad0ebc93634783ae104a6c21f891ae9e29925104d8aa5bc844e06743af3478936271850a46b91a63c790e2280a7b20eba87a8ef98c50ebd8c221198dd0eac28a24d89c60808ece188863a057977a0eb83aa1048e0a10795663928d1645a91ed107d09e057862246991b24389046107916a34584d29ec88de8da958a2c795f9107d602567864e4424413490923e8c7961d0ead77a427893634783aa46990e29ec88de5628b0a2c58b1e49e910657e43af080977a057863a0a28ece4058d9606381861669c167ea896a07283ae587963aa1e91ed0ebd77a24d89c634783aa46b8f1e2809bc22d2a4b649243ab641a6c2586420f057859a072901623d81863659faa083802a044a0ed0a2c2023b3811a188828a0d3817e81b815e0549b6a192816684fa81a85ea7620eb98b25cf995d059c9e6059428b046863a080977a498925e58895a2163820e5818d7203ca31e59b420f0579bfd080cece188863a083841227189360a29b6a080972e09094ae5338442196819e1b88d16347904253f8f1e05a9a5628094f221494f5080c20e3b384120a29b6a1888242289a1060ea841e19484420c886e240c903640785f6175a74a11a91fa47ca242080441f05a886a47494b6890a87a08094b212e9a550eac62210794ba19484421b8903617d83a9107cd1e1078d7252a94d6194a811104c20e079863a3b3811a188828a6daa2ea104950261293564d798b225184425e98d7205c819e1b88d163479032657900e05a8b9614b88fe11a81369cf44130469b6a8ba863a0eb816a199841252f4667289811a188865211083221b8903240d901e17d85d69d2846a4eb93aa155e1b200b4413289886a4c0983a61c802e5e98d7205ca74a86c8fc646643af18883ae19484421b8903617da74a14291ed0ebc11a188988624998390a2dc52083c63a3b3820e0eb828a5de8622090942611083221049435151c47250d43af083863a3b3828a5de89360909436a1ea74a50c91ae8758f1e8ef94390a2c242266420f18e8ece0468622083977a588944257a859219484421b8903617da74a594420f18e8ece046977a588944216483ae308846215196061938d7203c966e594816a35c8946046863a58886222f0a74a274a44a4668d16403908e695820e1e7963e0a297de10a4547046925e498863a8fa818e1a1899626889b29e995810ebc11a5de9442164863a5888e0a3b386223c5967e1158bba1558546581864e5b2a68a9bb966e40e8d164389a560eb45471a1a7aa06b8bea5988546594455704e8e45151e74a21091aa455a3e1083c89a08344132f0936e9d243bb199a7090ebd81e581430f23c81dd06bcc32267411b0ee897e191a49e4049a4e2f7811a179834a32381ae608980e2eda02906bcc8e1799a4e404a49e5de82222398775046c4120ee86460888d2e6938bde404a39a0c38bc20eb8ed6115811a06b43af15186ed0c3c30e0eb44130ee864618e822234b88366938bde19b891e90ca27e404a49e8e686221048bc23b3855625d8456046c11a7d445575de883259c96422a59665104c3ae164855663a84563b884112a5cd1e1bf8e0a1f085d9296c28e77749db8258aa125fc3ba927a39a277864618e8d2e1a9897e2228a5a085977a54f99fe3b589d9296da0663a9a0125fc3ba27786a689f8d2e18e86468e6a49e222887600a897e088965a50d95c258696563b38a9525fd3ba8a7965d249cd7210748c78d6919637b48b71f0872a20e90c641e87dd))) (q (q (ReplayFast.packedGroup 6 0x188824208f83ba10f896e169815e40585468da9642a1e9655151c15e3b689c69dc91ae46c8f1e41190ce15193828da95f9151e36a564443f188944650f892215143bb23495d2572892211c95c1087c10618e8df2087843e1998106087843e1af83aa18e932e0f28efa37c82160ee824216f921a53294ee0c889fe289947a0ad828e8a79dbd0eec24253294ee28983ba51e443f37c88d218e86223b6824210f948653f89222de94f653e8bc28ef883e43a85f61dba6c244e8d1638f443f0908eda0ea863a4cb83ca3be8df235f843e083855a0c88a260ad9dca159828e534a87a5354567518a87a519455b52ca87a52d443f37c83aa4cb824219b8eda2348622525947e52089222de9492523a3be43f90464e888910eacefa03b421f0ea86be0418df218e82426da950e53b9c5228994ca0c8947a11982b60cf821d0eac10637c863a0909b6a0ea95065279c5228984660ad833e10f43ab6da82420418df218e8622714855a1598bba17594ce52b8a2611982b60ea945d175cdf22718eda2df91b241188d2175892211c94b62df91aa3f58bba9eb466f193865252a45d7537864e4959469159c24237c88d218e862252594862488472523455b090a6f113ac5a635f8efa28c84ea9f44107002810a0d2855a1af89c683fa33a02d817e9d081065ff97ea54c97d5156c10a002879914bcc222d284628d291ea8c9451325b8a2910fd47249e843e53044bb3be859e365934684e9fa909fc96609f93e1059c59e1a19b8635484ba156816509fc59e1a19b862d38b4205940ef03b827e49f416716781664fb44d322689524e2427f106827d131cb4235584d2301448b1c59db908bc22e721441f0a383229599db5104cbc287f87dd0f2cefa8258a990eec2b60a3832277243ab2f78a5908bc4ce773420f2d48d25061c1e20ee416734e8489002c11a1888d9a002820e059834a08b83aa84c8d96166818628686bea0688925ed858e19486e240d85f6142980622689564f991690eac22e366800a0d28166083811a188a17a28686be5e6a81a224863a5e98d721b8828e5ed80f240c903a601900e438916a238a66108bcd9a002834a059820e046822e04686228ba8a1a526979aa06889218e81725e98d721b8828e851422f52682366da8341059c20e366800a188863a0d286be5de89c608b816656e95b210786522db889246c9046387416705f8166873864a8ce89c60d2863a24d811a1888106037889244b8a0243a90fe17d9046387976e142977d08bc2425de863a3668622508947e52191ce47281e66da8e0a132948235c822e03c91325279496345816a2e58f32695a45e23f990a8e5a29ea238cf23a88cfd041e13e133810508bc57e35c865211292f5083cd9a002822e08386bd0b1c63a5ed422f366811a036868e08a822e26c8916818420f04282c60ea89c624d83ca104863a56e841e2db91a6438a7b208395b5107cd16347916a5724413042823e0ea43cb04283aa5dea5910ead77a0d0c11a57342c7042834907ce3c2104410b04681f20029a3e18e997e0b19c522899b6a628991e1108322042834205f97660ada7420cf9a060a3821e687866e20f9dca3399dbd0d0c11a0d09a3d042c00a07c863a65f82c671498a20c89b6a6478a260469a3e1a58b7a0cf9a1e681883e0d0a33a5d982b60a3810a0874343090957d0b1c00a07c811a05dda3e08f9691002c1f218882c605d83aa24d8ee618e815e074800a05f8f928cea1ce84fa74241c80b619283ca1b8834240e98be5c197c664e43cb11384425b3434341c8ee624d86e240c903a4108fda42390e23c7834210783220f2828e4f7a3be5d0441f5b385e2619434363698f64fe98f1002d62e56b95f219483221638e1e40c903a40790e2175846a002961236d8dbe178968e2c29106592400b56b8d96061859a1599452072800a019a55259283422c79e590eac1760b181f20469402502989618e844265d975a19483220ea817e3e4a33a9d1a74264480b667e99c2685828e0f28fea4fe43ab5d6858e6259976194940a50096860748ec21a583aa1a4852e64443ab057859a0ea41770b181f2188815205d89363b981d218e927249d962e083907256b9612113864e1b88db640e968e43885e264f964905dc1520469402502968618e81d20838ec21a5991235c817667e993e670a29268a84c61049a150b1c1f20b1841e144844209094c9144c1f2107863a1448667090950d144c1f20b1841e1449b6a3b98936188824253294ee194857e1b890423c786662dea782550466707c841e3b9893655ea496550441f07c811a55c85920b1989618e997608d96866da8a260c8833e644989610797590b1c1f20b19c52144cee607483af090944d0b1c1f2714811a0a2d572080c2365a141f3046862208083ae18e81f2057817e8ce816602d828a65c99663b6a13e9d09936652995a2148bc24fe86fe1db90910a2c3ae07ca1ce192a33a02d863a054817e0cf815e6da82020468622289a13e9d082b6) (ReplayFast.packedGroup 6 0x8f9435002c10a03b800a0ea8165002c11a041800a042940250280ee8d28289059c11a041800a644810a03b8efa2349a2a18e99761af8d7e4cb83ca62583225d6820e0a399c228982b667e86fe12240ef041800a046810a03b957298a8106002811a644975a041800a046810a03b957235f857605785a625b88d268aa36a8c999c29ca930a67e8bde1bf9f8903bc00a04681060809b6a002811a04186be68e845618e99766449c5262583225d684660a380ee284a5569618ae274a9b760c19e3d03bc33e76a400b0428106046800a059863a4d5935e8d29502078811a18e88d2657935e4d5a34a540892e3be80ee35f96fa083992e02189ce046863a2de995609f9941059c106002810a046818607c863a540996e588816698a98b1059c0ee2ee8ed6046863a234995e188865e8c980aa5be992e4959942059903507cc186041800a046863a078c2365884187002810a041811a061863a37c9501061db6a002810618e811a714984a04288d265789ce24b80ee65b8bba1158ed64d6935218898b205c857a5e9a6ee1b88d1a348903240d903a4038b3617d8fb63938e065be84660a3821e149853264b8d7a2598f36402825208b88ba961a5560ae86fa95f416721586fe1db40ef04682c5002c10a041811a16b80ee3be88d200281660b681e22d283ca07c934a12e87a2510955a52f8d1654781864088516272953507cc5ae3be8d7e04684261a4a85695981f2169a7d214a84e632c8c9a08941f351b94e213f94bd078cefa35f8d0e1928dfe04681660b688d2382862214b81f2510955a51b820e538954a0788896273844e547857654d93b21578fc10b6cfe6526416716b88d23be811a0598b4a0f282da063859e12e8d3a3548236497846e44f97024ca88ae0ac802d0b6c11a16ba58e109869208da85658195a210795e9059c11a963811a3be8d7e08381f20c9816608d966e58f96620c79651059c236568400b04288d203b8efa16b8d7e041800a046932e13a83aa0f2820e05994be5268322046946e52f94e20a3949a28982b61f4953676e8bc23de9dc5059c3aa3be8d7e083811a4cb82da23481664f083aa13a8efa35f820e16b932e0f2811a28982b60d093364c093864a680ae0a383220219b590d0c3aa4cb8a260ad8efa2de8d7e08385ae0f288d230e8e0a04683420c883ba10488c676b9e564f2828e67544132d28a2613384a215543bb0c9811a18892964a797465cd96e25c59726225892e42589f21ca87c205c86fe20e8bc21488bf22fd88b61768d76348a2c90d0c3265b09886617987e61c831f24b808609fc6fe20e872a1f08411059c11aa0686220d298065e697ce224892e15e80861b88b7a40e97f65f8906e46340ef0428d7e041811a03b831e234816655a896e16997528c9a62a02aa72a49e85764c28bde67c8bfe7e241672348e0a04686223b59f5a0d0865607883ba2ee84c6167a62a482955a51b89ce2df902646691aa52f901e455868605985de09f846a54785622c68c9620d884a83b9549131c11a0d083ba1959f5a3b5862213189ce2df91b241186e215c85124cd94e24ce87d9144df5a3b58656188811a0ee89ce2df91b241186e215c938251b929a4a887d9131ced6234811a18898fa5d1938240d85f698d91ed0eedf5a3b5949a22485a6057a36a5f38b1a2c397e10d0ced6234811a18894420d0966e568896e40589ce5818b7e82a93810c7c0ee042810604688d262d8e0a04686223b5831e7d683ba08d834259b95a22ee89ce1628e4e46a91b245590461b8865257a816609f963e2c68c9621596510eec11a971431f3b5811a963823659b9606273864e15e911903bce0a0428106046862203b88d237c949a556956a2ee89ce3b58e4e46a8fd60c79c5252f431f046949a2ee8456188a7ad03bc5ae041811a0c78ec20d28ed603ba3727148a26119988e4f3833e0ad832276a431f04288d2382810604686220c7981668897528dc9b6a273858a49e864e1b8903617d930a393431f04288d2041811a1889f5a6da9c520b683ba2ee831e4f086e10eec11a188979a224938240d85f698d97e10c7ce0a046862240c903640785f6393897a273a70a62142db193865260e421f2c680860c7410b041800a046810a606410708f810608783ba0b6927249da34a0eb42db18e82da08f924248fa34a10fc24250b42db08f82423b68efa35f854610f85a614a934a8c9851204382d910fc24210f863a151844e3b68efa35f91be46e855a13183ca50983227929e8ea2286927ad859e4d19e66139830274244c746e91be10f8efa9c784c650da87a50c455b19286523439425151d41e48892268d2443f48a942248ba3490eec21e18e83ba10f823e58b443f08783ba10f8eea08f968d10fc3ba0878106234862208f824259e968e51389be25b85a6057901656ba36a58493825928a5641043bb087863a04189c63b683ba08f824258995ba50b843e2ee85a6057a36a563885e585443f115844e5bf43bb3b6821e04188d2)) (q (ReplayFast.packedGroup 6 0x503455b84b87f685d8bb273980b241483b64508f6208c424709187b50ecc02a1e18ba603e825a8599c2a75387962ac87920ec8cde1188cb2754a552a029d4a27f8e3601d87f6685855a39e43b300a9c2a69b825a0ec83e20faa46674da80a752821a31187f6599479703ea16670a810e6cf9d3a3009d4a32ca2c11e1c05a03e810e14787866cf9a6e70a8aae1e59d3a3009d4a32c83ea0ec47972bc80fa1479c2a0439b3e8b4a0be0729c7e06a87963378cb2754a80a75289fe1fd95491e5caae2d68d4a60a478704587ae2b1851a096878673983d20d18a520af8022578894e85d478704587ae2b1851a01687770d981e274c47437519ce67329d426cf874270a46fb2b686f91dbd27a2ef8bba63c470f69d89b51bed68e2ef965d1bdc1e279d461f097826207b861d1bcc62601646ef48f977a4d846db0c886267a146d709091d919bc64219b46bf38990491a5c0fa045828519cd1b6016466f3869049199c9de046a445195ca3e922464700a9c45188c02a1f645eb07c9fb113cc51a13c447f36a9f4d09cc1e211f402b1bd86f200aa4ce07882722d2a605179c5e61b286d27de42732998a7617a82720d145eb0168a4a14691b5179defe1b09ee5178c93292445871d59bf9132c37674b447f1888ffe79283667d4434b1b381f1058c49e0ee40cf08696b5016c58601681e2033824208f91ce47294a250884fa6da81628879486132948219197221af405b033823e057889207881a203389fa0d2847e191853224885e607984fa8ce817ea0f86666da81520b1a13ea23a56203780fe1af81ca1ee802a44ba73e280a1b243a90ee129805a17d90e278685ea1bf979617897e917ad7d614297a9179c0ce07881a211f8646248815e14c834a575922a48b95c29cb95be1f886fe2148d16347a49a1af8d8e43a4587033858637c815e16982da08f922e1f6458703388d21918922078834a4d086be090823e47391ca50884fa521948e18a84725278efa2de949220fa29e7f7447f058922a45d446b38981ee8eb861a19e81dd058c1e6279816208491ce472815a9cf417327981e28b540cf03381723c08efe11a813e1798e321c3877682e8c8e17986565de8ec6570446b04f89de179811a20781e66da8212132813a11a95de60892e20468c8e1798e325da8bde00a97ea5ffa29e2128bb67f4446b179834a1959a0a90585165e483cb469850905cc0ce088817203385e60d283ca11a95d6195859211f95b635ca41603c813a88195b911fc5e6195834a0a095ba18a8e0a0bc88922c78c8d11ac6ae03343cb08d8173033817204f89de17986a61c3417304f89de179881ea1c9486520a49e1a9864652884ca5c840cf161846a1af80ce52685ea573817219c86965ed862a078834a6da9c523be8a1a0f29e8611f9f09161c0ce17a95ce078846a1af949a19c86965ed862a4c28bde7bf9c52a0a446b03392d24b6a21e3f741730d2981a19b817228992d24b6969905cd2d24b6a24228980ce52692d24b6834a81b864a52286d600b818e86c979a11a81721618d725aaa0751b5d2d24b68d1e19181e219740cf4b492da0d2815e03397e207287da0b1981a02695cd1a5e58e4b492da19fa45d19cd2d24b6a24253940cf0d285a660680ce19bc1d257340cf166979a169981a35c857207892d24b681e62cb871203386be19181fa03c97b5033c1e603346670788a4e29c81e605787122c08d62305465f289a229195c64632387462614647191980604692ce4b289de195a2465724657191980627785e61a9977a60346471918242525464708f95ca8ce80b64b392ca0d2a74603797ca47b853254c97f10e4c43a0e485d518ec3720d69e767a08daa79446233ff83560dc9ec1185c7861e58919177e8621779da60d99d09177c35e0dd9ec1058c16291145db02c8f6513fc4fe7cc9f3e3119f4113fc4fe3198c4e7d244ff13f9f35175e0323178c7681143933148c8280e42670999c0a0e49b4916fc36670945837ca9ca222c9f45159d0e66cb836657645632ada109157c0e24ed455b268a3fe385454f1538341016c26601645573199ef9151c3aa04b834114cc9c226f91ed14bd972588809a650452b07c9fed149d56e9609441148d68667e809a68f45133a495a109cc02a0388a4a09c450725a8b65140c262095834113fcc3e7ce420313f885a08044ff54e884e54b44fb19f80b913de8867e040bb02e888218544f3078a4d513ac1e29a844e729ba381133ca6e89044c72ba8c25128c8a6303432f0c4832d122ca823e644870789c1911bc1e281e441f0468a21104c1e214043bb07884f90eac1e2141434307884f50c9c1e213c431f046a65d0b6c1e29b442c704480f629b95c50aadcaa121429b50682a90a2c2ee48c427f97a9259094c3c2160422f078a0f5002c00a7084227002a645087c2e20a6420f38ba3a9080c83e55340130049f0907ccec200441e31918009025cef238385fe025418708d9651059c23e10f410b2be8cf9041c18e9cf40ef) (ReplayFast.packedGroup 6 0x2d2cd621044b4301f802d042caf20424b3f1d587666e0835e6d14b333188b3273983767974b330d783667514b2f2cb9a6a69e837269c4b2f2cb836a0dd9ac52cbdaea0db9abd2c8d0be0059aea0d89a712c3c7963444b032c09f35055c15600b4b0706385a92bfcb062c38afe6ce4b0f0db83726d04b076ea9b520da9be12c0c3767474aff0dd9b952b8c36a75f4adb0da9b452adc36a75e46470558645295cac22954287515824208d96c20a1958509dc0520a58275204dac226d47cb20487c92a8caa23178c768154aa380f8c4a810487b21ea48106ec0ae06e91812a6cefa2454a97214883e58d47771dda725139c0da1394a83190823a02e4a7b50f824259b4a77581824250a4a6f0599621299d77a6434a5b3ce8abe2f8497b3bea0d904dc13600b45d7175897a7c683567a2497b0dc8979175dfae79a835a7bb44ff09080b90e4c4fe0e48c6a1754a572ad8cf1292cb061a04a373328cd237b4a3313584a686c49f307c9af91a9ca8a1d882891a3cec290aa83902ec05a1a9944628c81e21a9944602e868e4b78a362f7982a27c40bb28d86a65119b6a02e927a5418bde60a864e7eb4a370168a3618c957928dc6a65118a33483889128ac67e04046a72888a2a08589de1a98b2128ad34255d8a2a2fa8a3271c864128cd34255d89ea3bd831e8aca27a90c8d165579522553909a54e4a2b08f84ae1904a2308f8641007c1e200740d7035964d286c262095815e169832524acf2e1ec4643016864259f892a4fa89ff0368925190e7f667c89fe68d977a0269a3a190996e1898a1307881f127fd3ea272492b24a9a3a18c81e2a0a8bde4c289f31199efd24ac92a27c967e5a8a7f527cd3ea224492b4fa89f259f889227c967e4fa810649e892aa0a988e65b86521899a3a07881f21b8903617da74a67c49f365b86264fa823655a81e207c81d22729a35190c6420d249db0788211274c13e3c549bb26ea83e26e89d25a89625274c9ba3bb8e0e49989ea078815e39d802a59c805a595822e59095a62d986262cf49bb26e813e4998f16272c5a618849bb04f8df23c5499f08d9641266c01626683560d49a71266dabe0d79a69120c4820d0497f7de8daa7f8497b0d99e3125dc97a25d9f3d25ec3560dc9ead10bc42e25e83669be974e7b4497b7919e2a36a9e3d25dc36678f495b27a8212854851a2b2a1d9255c1f27fe49530829001251dfd2757836e7bd402b00aa72d041c02a041493b00aa73d197c02a19740eb00a80e912ec02a12e492f00a993d0fdc02a0fd48af00a88ad0e7c02a0e7492700a95c5247c02a4ca491700a8a35239c02a87248e300a8d55035c02a03548df00a8f81231c02a42d48bb00aa88922dc02a8bf489300aa21d220c02a9d1486b00a9b01217c02aa05484f00aa711212c02a2bf484700aa23120cc02a867419300a8191208c02a8c6481700aa219202c02a45c480300aa2291fac02a89a47df00aa29d1f6c02a8d147d300a8c291e8c02a8d2479f00a8e151e6c02a44f479700a8be51e1c02a6f0477700a96951d0c02a82d46b700aa0c11a0c02a29e402f00a802d156d07e43c44d399595262c69475053c02a053447f0d5a6e110bdf3e11f9ee50f8db3e6ef835e0dd9b7a8539bc90f0c3c2764835e7ab43c30dd836673e43b30ec8b1a2c599bd0ecd77668d43a70e99d621ad9ef90e9c3a60da83767cf43a7764837274842470d59b3508cc056419414b1d18b5d01bc02a01b802d046c81610b410300aa45d02dc46269b810e04580fa6cf9d3e70a80b60f781020d19d4a75181de2908c0222a9d39040ccd6334912a74f9d5270a8ec202d83de75286820f19d3620d810233a814a1b39d31040c0b60f79d4a1a083c273281026cf83b213440b70168462739823275480b60ed83220e99d4a7328cb2329a5662029d427519b3e0d982461d99d3204689fe0a0992d02dc23275480b627f855a75287f60f8455b739805a1188c3a32c8ca67509d460d9810e74c9b3e04687661d0824661743e308c9d5227f9ce630e9d4a0f88cca750a08a45090aa21987461d5a39674e43e3752823273980b211888367518cea3d9810e7329b3e0ec83e108cdce602c8cba1569d4a45087f60ed810e3d882326cf468302d805a118883669ba4aa0f79d4a20a87f61a09d523349d4661a8bc26208a3a0cf46830f79d4a1fd846292a883602d882a3b09a4e27f987d156ccde32e9d424149d49134c4628509c2a0f8caf23328cb2961a5527519d4a01d8c0274e919656a8d8613443b30459d3e0918cde332a27e0ec9d45091c11604387ae84b9a6e74f83e2118855a0919d46253a5b90f8c0fa045810e7509a6e74f9c2a1dd87b6896824609a83e20fa868274d9d4a08687f631396651dddd420459d3e04387ae23d88067518c6625680fa70a90821dda80a75287f65538242683477701683de1dd9ce5156c0fa045810e1eba12e70a9a6e6cf9d42420846209188fe256894e25987861569d4a0f78cba7399d521fa89fe81aa642)))) (q (q (q (ReplayFast.packedGroup 6 0x19c8b2e12481fe08284829e94493078a1660ba86722ce8b460e78b2e0ea850213c834212486822e889510bac50222e42a70baa4de0a9926e6cf42a70c18771034c0d20a98429181def63629f01161ca4e29a8bd22c0449b23ea3750e4d78a6d2438f04481cd083c1e20168ec20e3839283689b2265849a083a5ae1fa449b0e48256078820d0e3c1e23b0a0da26c899608486ae8398ec20e38392836a856016820e13b84d637b88e228b43930168ec28398d7e181a85607883923298d0e0cf8b563b08606839a0da0788392268899635f8d0e0cfa8563298bd626c8bae37a88fe2458ac281b871e10986de92f43938398bdd083cec2836a8562e4860600686ae07c86a20ff413304c9bf68018762803413304c9bf21d9a00904cc75a161412b0978b55018c34600681e201884d61299caa19e9bcd018c10e09781e22cb820e0e48dc63748de23778ad2018802e2008716185813204a84110e4c20e28f801a0978392237863d0e4c5aa078810e2cb801a07b8346246916e277a3e9083c1e2043801a07b834603d80c60a68c2e08340c7017834600681e20438b2e16a81ee09781e23718de2018802e03182121dd840a6f3849a04c8af61a040c70188645017c05e0318ba22e781e20438b2e097895216a8dc63748de21048062123802d031c05e2e693d1017cb9a294810e03d825e0cf80c6017843200b8b761678b05031c33e2e6810e044868616a8efa1ab8dde0e488c5003c0c600380c931acc9a0474c678599fe125fccee319442f19c851a8598aca10b463b0d59b8d155c63a31d855518edfce31a9ef511fdefe7f88c527fc442f10b8cee18e847e25f4c679be8c667d34cef9be83720d59ebd319c3667914a4b3198c827bf491b389a7a1206c9ea62743af0eb9685046c91a26da41e20681190c0c9022288a490bae4de0c082e932fcbc25944caf433a49658c4c9b1038cf1073c822073437f86c89390a7c37e9fe86e10a5c0520a5829d325c4420164c8f7d49f0a74b83760164c877b69ee21d89b9131ed37a3b98ece5a14c7381a81d296995a131bc40a44048c702e82421904423231a25d017c05e0198421318c64a5e18425313c15e0b64b03095825e19c41db37181d9251c9462c083720da9d8903ac0ea9dd802d01bc06e04a916501bc67e459806e9e64c4b3bda5fd2ebcaba2a68f41176cbae0e883660dd9d0114ec3a27339cea1769d6510dc53614e8435311c6325d94c43386a7a12f3cc422f383760d79b8d227c0362274c3727c9a7e0dd9b112d2c79637b433b097833a1dd45eb75d85ea0dda015098c26229c8b492fcc62618c93692d0c96637aa7521e543a30e88bad269df727e1837674d484707889ea21142d70b586bb07886b90b5c9a60c182d60788bf1269c9a62d082ee2f38c2b0789b412d0dcc20d98a930788a910bac2ea0c59b312a4d2020c182d66d949a77369d920bb9b51186d82a08d86f9184c4f617b83663b49eb23699eb517bc5ee9a79f9e3689f9517bc5ee8168daa81345ef36b8da681245c7743a12677345bb2e68b8219c4013078801112cc1e22a443bb0788e8d081e15208184be1714207269898e0ee89da26989a2081861a18483d632243bb01686ea00583ba08184ee12c836608185ee6b3a1666b885ba24188f213b8df62d045bb0c5810e69244b324188f217ba16637d89a22638e8e1ba80160169aca12c9aea16e8c2718c997d0eec5ee14783b91bae59e00645ef26381e2269a5ad010c6ea01085ee7a4904d307cc1e226a065307c90223ca16647187b1171c1e21714c1b29a8be1305c7ae96e88061cd8801303db4e0d79b89091cb4e0da8245301c1e23058c0e30181aa091c2466ce4c173058c1a06a9215306d21e0d49b7d305dc8206a9b41303c36a0d79c8d301dc7a0d59c752ffe5264754bf72a08f3a2f64a8339b8bdd134c1e219c43b30ec95a508ec6fa60a823a4c243b32a084d208ea4e60ec97552fcdb726d983666d64be77079bde0d99b892d0dace4789af513cc01a2908a6213c4b27761837680b487f24289022298b4116fc8f623f807d0ffc3fe2c945b716d887e0dd85bd117c45e2f983660dd9cf52f9dea60d79d892f3db360d99b5116fc5be16d4bb77f89be20c59f792ecde5a7dd835e8549d412ebdeba7fc835e76741930648665239cbde12b8bde5ac8aba0c745fb92a85fa0cf46bb0f086b913dc4f6a219f763689f7d1e7c36a73b43ff0ff83660d79d710ffdcee0dd9e89042c79e2398b3a306810a0ff479f34d8d461e7910e4ef48e73a188e63a04b0f8a5a48219c4aa3996a2ba43c47d327a8e0e3bb87d23a146c71b181f124cca722c3483b24c93a50ffcd820ff46b73b998251a9e8362a8466f00e86a5182c83a42c449719b9711083c66a18286b6184820e12586812e5c09e1d0814e0844b7f1d089b52b5c7da05f8ad683442ab07882a9239ce12239479f239879e3a24b6f01c811d071c9960714b5b18991092d5ca4e0958a6a2f891b52d3d21e6ce4adb2b69b9d) (ReplayFast.packedGroup 6 0x219407b078843a00080321068cf2a1480778598671000c1e20099fbe0a59be2222888612d89567f88ce632d87622a29efe7fc8312000971501cc1e20099fbe0a59be200c8072717807622284b62559fe23398cb60ec9efd01dc03201c829604781e20a59be20099fbe7f4875a00c8072717807a10e846201680763b08cde32e9fe21eb9ff240187f65c398560c183160f1829d01dc1e2121402707882966f880267f8807684b80fa0459d667179fd200d83062a3804e1d9808d01dc02600c80760d281b306c8cf10d2c1e201d80320968886200871501dc1e20a5802600c807a01d834a22187161d28672137c71a290a68e006434b0789be21379d660d28671137c74a819849a864402707880326ba8af212da1162ac87921e0a1761378cde170a18600985e64a286a9179c29612d8ab285d84de337811d170c4b62aca1761378cde0a58b6e00c44fb07882f68599d650a5c10e04482960938cf10a5c03201981b3308a54900cc1e278280326f881b27efa4ea0a59efe0448cf284b84eb1ac8672130cc6e7eb4297078829678241b30789e0a00c9be2130810e0789fe200c9be27bf81b203d9c5d06cc1e20b88a8a2b780326f88c3a06c8fb24378b2a1d581127f444c30789e0a00c824e6f8429700c810e6f8403307880320b482ee3199d6500cc1e200c82961d184c27ef874a759a1167f887662a39fd2222895632d9ff203f85c271744c30788c3a19b875a7f884b67f44033078803a00d80327ef9d6627d9cb10a5c1e20148c3a0248f5643784ea7f8869a0a282967598a867fd84da1309f6113ac1e212181e232a8cde7fc82767bf44df078917e25544b7078888a3368955127c1e21794487693895511dc1e21d187621c69fbd0ecc32e7fc434b07880367f48c3a7f88cf21d98a8e0a282a2782432b07884f90c0c3fa17e42130788abe1a08bda2f8a17633389e107acaba07a82120abc07e2f642132f781eb07884ee07a82120978fd21378d3e0aba1c61b142af0848a6a12d42132ae84ee0ab83020848aba0ab86823508be10c0c1e2228899a0978b8e1a042af0158e6213b8aba0ca8ca233182ae21e89510abc1e22978a5224188a626683020aba14d0cac1ea0ca81ea0158e6211d432b3048cf907ac1e213b8aba39981ea2668be2084cb862e2895107acb8e12d40d3078a4be0d5879d01fc21207a80162e08bca29a802e01f8f220d2407f0788b8e0058112045821207fa15229a81ea00b81ee2e08bca2e18a62290807e03484ea12784121f48e660ca85a901fc1e22f28b8e2e0805a08481e607b8016045811203f8a6a07a802e85481fe2e18f1a318a4be1a485fe2028e66121807d0d2c73e12b888d084c9ea3ce81e200580fe04589ea084805a2e08b8e2f2890226687c630784ee0c7888d011c1e269c9ada6979af20119a85005e286005426703e810e16f4017005a70e96e8b862e284a22f28a6a00b8f220288baa9f5a739005e15200541f381a81d21898a6d005ca6a2f28b822e18b8a0168b8e12880d627a81f209981fe0058951099c1e20d281f229a8bca2e08b862e28a420168b8e12880d62988a5227a86a23998b5e0998bf6005c70e0d78015099c1e20ea841205b81e607b849e167859a121810e0998c7107cc1e229a8bca2e08b862e28a4212880d62988a5227a81f27f79ade3998f3a28e895210481e60ea849e2d7859e16683b27f340d703584c51a9c4a23c846a30789d8e7f7835e7aa468b07880f61a282111a1c6263094647078861217b8dae0d98ed10f3c1e244085dd070c14e07083cd185e74a01644cf9d080de133432b057a3628f2424f078810e044a16619c824e91e8c2233d424f016824e37382e9093c1e232a810e85986722c080f60ca892e9b2824d0cac1e2016a16604386721858ef201781e2016a1660438b2e19c8b9e2e889522948a4293a83aa2d8832a9ee4617078a1660438caa19c80f6093c346006891a5b7867a24f40c725483a9018c1e2016a16604380c62c082c619c8112093861604fa1f68b1861a23680621794617078810e044a166031824e4c28f160a6cdde179424f078805a251867234b86424c289560939102102869e92e424f07886a67d28c5632340c7078810e2c082c6016a16619c8b2e04489ea18d881a2e581de3738aae3bc80c6078805a859810e2cb8672077811203da2c682088da2bc8ae600684320939269031c1e23b0a166251867293a8642149845608da6be59487d67c485e61a180c5042c1e2097811204380f62aa8e3a4448b8e85381ee2f68be20a68cc287189ea0428b9616a81e20d2a6ad056c1e2200815a1ef453728689c912ac1e2449449307884aa1d7439f07b833d0bac2ea3778dca0e78cb2118a1663388f122b3849113cc1e20d24493078834a177448314d85f23c3439f078a16619c8b020e7a10222d439f078a1660e7841219c8b462c085f22a6439f078a16619c8b3a2d1839e2cb8b020ba8dca07f820a254a7a62e889321a042eb078a1660ea82ea)) (q (ReplayFast.packedGroup 6 0x7881d505bc1e205b4387078838513ec1e27f544eb07885cd138c1e216d44cb078a6bd130c1e27b544b7078a4d9121c1e2200447f078a3cd11dc1e21c4446f0789ccd10dc1e26b8441b0789fc9103c1e279b44030789ef10fcc1e27ee43eb0789fb50f9c1e27f043c70789f010edc1e26f943b30789fe50e7c1e27ff439b0789d6d0e5c1e275a438b0789d590dcc1e272643570789abd0d2c1e27b243370789fcd0cbc1e26f743130789ef90bfc1e27c142f70789dd10bbc1e274442e30789ef50b4c1e26e542cb0789c2d0a7c1e279c429b0789c3d0a5c1e278b42930789b7d09ec1e27b442770789c4909bc1e27f7424b0789e15087c1e26fb421b0789c6507ac36e00041ab06a863a6ea41ab0d983726dd41a70d99ec5062c1e2191a69d039c0e60d983567b94147644862e62c41430dc84c9039de2a0dc9e5d033c1e27f39ea20d79d85030c0c27a6835e76040c30dd836673c40bf0788dda3778e8102cc1fa1e140930788fd2444a3c24b9408f0788fd24448b8e2aa8be23f381ea5a7408b2ae841101ec1e29329efa0b29d61014c1e20f94043078839500cc34692a833e831839e2908a624168bc61258d61009c1e22778c49003c8b20104003078802600c9c5e000810e0459be27f4804e003a1667f880520bb8bb61199e0a12983d240a83ea79e85b20cd9ff1014c1e2009810e6f8800e014803a0a5405307880260459fd20439be2003a1667f8876600c9c5e01380020248f46846a12e11987ae0e0971a0929fd60fa9e09003c05207880260039f7a0439be275980360459fd200c9c5e01382fe94e8f463d6838201e9e7a02c80c202f87f60869ff20fc9fad01ec1e2009800e7de810e6f89d6600d8032717804e0bfa53a3d1a11a0f783d27fca53e782400f078802675981167f4803271780520e0807a0229e0a0239e7a0f783d67fc9fae1fda53e0868fae3d8800d023c1e2009810e6f8807a0229e0a0e08032717804e0459fd202c808e7eb83f24299ff1023c0b200d804e033821a28780be09b8f5d022c1e20098032717810e6f881167f4800209683d240a83ea79e9fae7fc821a1fd814216c843609a882e039959901ec1e200981167f4810e6f8803271780026ba82d20c19e0a7f883d240a83ea2bc9e7a7fc814216b85b210d8552062a84614185a9014c0260008465009c1e20099efe0008f1a01640270789efe0a786720a681e20a79d6601e9ff27bf80263179fd20449be200d82f63169ffa11f800209d80521d181b62d98dde7de4027078829e759807a7fc9efe00c9c5e00080267f882fa0229fd21fd973aa02882e20a971a23d89925ca88522838641022c1e27598a8e7bf82fa01e9ff219c803271780026b99aee6ba88360449be201380360cb9fbe5ca87e641e827a1d1876a1d484761c5a28e28f8a427fd808e02281aa0699cb243188c23598d9e0879e0a00693d2a11408f0be81463d24027078829e75980327179efe01e80020b880266f8804e00d82921e39fbe1b48aa67de83122d9874602343130788dde40489550a4c1e27fc803271780027f487f65cea80a0a49719009c002044802601d80610b8c1e20a786727599efe0b2829b78283fa0a6429f0789efe0a782df11380590a7c1e201ea16611f9fe200c9c5e7bf9ff20a782de6f8832e0a542df07880020449fd25c6a12e1d59fbd0a7c1e201ea16611f9fe27fc9efe00c9c5e000a80a84b973a7ef87f60cb9fd20449be101ec29e85981e27f881e201e9e0a2be9efe0b782e295642df078807a7829efe0b782e310582990b7c1e20009efe0a7807a78282a279e9be200c811e0b7865614642df078831200c9c5e01380b20e287f221b80c21d28f5e7ef8f4e00e87090a7c1e201e9e0a0a8867101ec1e201e9efe85984e90a6c6b27eb429307884e101ec1e200c9c5e7bf9fe201e9e7a0b88ade19c80ce7eb82920449be20a68c7e3a89ff90a6c1e27f8866e0a5e12e7ef42933a8802501ec1e27bf86b2130403303f8031014c2de014839a0a4403300c807a8b181b3844871501ec1e200c8026000807a3c589ea3838e8e11ba2d101ec1e203e80267f49efe000807a7f88c8201c407b078829a009403307880fa0099fd200c8a4a7f8829a0789fd203e9efe00c8c5e7fc807a2929fe200980023c580cb3a59c0612a407b0789fd203e80322929fe27bf8c5e7fc80028b1a1f6158840e19c4033009800200ca2c601c407708f824226e80b900cc1e27ef8026000803201cc642231823e26e403307880fa0098ec27f49efe2c0800284486ae3bd803266c99c667286d25de96ca590810649e4033078875a03d9be1009c1e234b8955000c1e201d9efe03e81e200c807201d9efe118a54a7fc82be29480260a5800295487ae6f89fbe7f4875a717873a1fd98560ed834679e407707882966f880267ef80027f4875a01c803a00c843a01e9c5e06ca5520328cf6100807506cc43a06c40cb078804e30e8caa9549ff20e087f613e905e3d18f563d690ae032823e) (ReplayFast.packedGroup 6 0x4108f1e280a3be20d84ce53640db09080b600285aa013803a03780da1ab9605039c7de87d40db03989fe49e845a039805203640e74cd869616140db19980da64440df02d800a16a804e00ea72258199124cd89fe60e8446036d3360168a2a0cf86325e8892603e829500fc632016400b02d800a00f8a7602d803e08da59500fc00a02d804e8b1803e8e4a26e49e80da037961257f960257e8ec658340df63a81a9036c11287d403f0368022277803e27681ee037851a2918aca05840df00f89de0aa403f8b1803a01380b6036898604e805a11380de00fa15212f80e689ba1ea23ca2c61c589de1db80027e2846a18c862665340e722281161db9ee5037e2c602d804e00e8d2a16290129c8a1f653b94d653794d23b0876e20d887100fc05a27780de04583be00fa1ea1aa82660f481dd037c44e03984c215483fa17140db02d800a036874202d800a03689de05589d9036d1da08d9235002c0b6013803a289800a2938a5e0968a7247682da140a2a609093368b190121a580ae96f82e5002c00a014ca26055400b02d804e00e82c61f78926036a56203e82e685980520fb892603e80de289802e0b1866601685c228a8546002850e0518dd61e68c0608040b7013803a02da33a0428c4e1f680f6072410b28981520ada33a37c805a057a13e03e80f604a8a2a0df850e12984d208c90f902dc15e04f804e14d812602d823e48d40b704f812602d917600a8109049d9122999605042c13e08f961258095fa31e8f7258340b757f98ee5de98f1013c04ea0f853604995fe013813e049960648d917658089be5838ee6057802a57e85e21f888521bf898243a404f049804e16a83da29d88921b59335013c0b60138d5902dc12600e858a476889250a404f01689ea00e844e02d81a609e84c26ae86260139d0e15483760c0849e171810a0c6404f049825685484ee013863e57d41a704989ea118927a069825608184be85484ee224856218f95fe57da7a62ef84e9069c46249e812600e81a61aa811604380fa01fa7ca04889261a0873e2c695f9069c3d60f481a62e3810e04882a5069c7521a7810e0b340b700e844e27a80e611981a602d82fe09788310bfc4661aa810e33283e20c18681069c4668718126095889229d40e709e84c26ae85fa154a152039412704981a604f83da07481ab08d94e9069c12608f85a208f823614d94e1049c12612581a9049c23e91c8a121bc98b1013c7de139403b04996e201396ea4a1803a5b98ee60748892562403b04996e208f803a562412701396ea049a87e562412701396ea0f6a1c65b998ea49e404f01396e21ab812649e8ed601396e204f92865b985aa34a81d28b1958a5b58b665b687de2159f91049c04e89b96e1013c04e08f9589013ceda4a1824228a945a5b4888201696daa1e96d500ed286090945a25b8ad5003c2960b483120008cf20f1888603f874a09d8402013803a1d883aa06984da12984d60bf834a0dc812600342ef0b4831200084d20bb854a00d8c6a22180fe32d82760f1804e0c584ca1d883ab90f84890c5c4de1c5423b138845e1fd85d9056c94e056420b082a272a0296620909439082d246593963506dc1b608280ba08e89260c595361b08bbe000431721680ed08ed20621691f1082c1b63b08f0633786ba0c591c22498c7100cd8ba00c86361aa86c616d403300c820a62e823a16d870e07783d6007869e17a423b62e84f100cc10e072823a62e84f20ea846216d83ce00c423b03e98ba13c85b6097801e249823a1b09fa10efc3be2f743f72938c190efc4623298cd2332810e045983e015856e2ae8be229a8e220fd891635883be17085fd15bc05660f8ca63348cca0ea834228d83be93490865e7a7aa265a17e28582a617b43bf118856e0ef89d60ae88fa0a98b6a17bc33231c4183060a16113dd89604f94c907adf166e687627c341ab3b089ea38384b288d8aba0ab401319c8011050c092004c01205081ea0e641430508971004c0120509f51069c30a03989760c581a9062c4f619185ee06281a636a8611078c1e2181404b0788049155c1e2155412b078812910bc1e210b476b078897d1d7c1e21fb458707885851d4c1e2269461307886111cfc1e230543a307883a114ac1e214a453b078853917bc1e217b473b0788b0118dc1e218d472307888611c7c1e22d3424707882451c4c1e22cb470f0788c3517ac1e217a45bb07885b91c2c1e21d746c707886c51b7c1e22c846db07887211b4c1e21f446bf0788be51acc1e22f345670788565176c1e217646ab0788b311a8c1e22c3469b0788afd1a0c1e22ec445f078845d19cc1e24b9466f0788b95071c1e207143ff07883fd197c1e227c4657078899918ec1e23e1462f0788945175c1e217545e70788959177c1e21af43e307883e10e9c1e20e945cf07886d911ac1e211a45c3078865d16dc1e217742cf07882cd13dc1e213d430b0788309152c1e215245b3078989d158c1e287645530788d3d141c1e244d41d7))) (q (q (ReplayFast.packedGroup 6 0x2ec05289b810600e82e501bc052065924601b8832592406f00e819650c805205ea22e0b3403b065803a02e964a01b830102ec19600e924605a961604f84f20148ef20168846025a09617395e501bc13e04189be22580520b4819600e964605a961627b84f218a8e0a1428d1e46691ae46a91b23c790c23f59046395a6a6016963256487d61f3858e1138b5a43485d20de403b01482d2065816aa0f806e64e99362de803901bc052a0f81520b4819605a80ba2de816201b986102ec15205a986601bc17e079805aa23862611083220cf8295014c19605a806e64c964206a99c6069927a35c857e01480ba11e99b203ca83e672405301b8196590938e01441ab1ab810601b84fe01b819637c9641069c19601b9b6a590419701b81960ad819f04f823602e419789b82b505ac19605a41472f78632051419789b806e04f80ba207899d05ac16a01b81062fe810605a819e0b6823105ac67e389861e064a1ce01b816a02e819e25e952505ac61e06482cd01bc05a01b81a606a89ea065816a9a69615069c16a30ea1ce19fa83e069993901bc06e06b816a080832a53c420301b86ae0b341af1ab8106065820501bc16a065806e58594320b3954606ac19630e964a069cbba18c8bde000406f05a832a64d94f208081e605a8c3a277a87e64e806e2ee863206a416b16b828e0bf8106065813e50c86ae591924606b816a261963a069964a0c784ae5ae885e1a442ff1bc81960a382fe5929342591893606b864e36d95910bfc1960a3824218a94320c0892211c96310a3cc3a0a382a60418242479a33aa0f80fa16142a71a5805aa1f81290a3c28e014c0520b3428f0a38052041428f22485c230e89fa0a38ad6016896e18982a50a3d512546952a248862a11c41af065816a57e932206b810613c85c263098ca2168e5643a85f628a98a698d98da090a83e53441af05a819657e9322014c052199419708f810604f86ae0658ee20bf419704186ae04f821608d819505ac3060c5977a0c183163668ed630e9b6a06b94321648242041828e8ec9616382898605a96390a3c62a8ec961506bdb6a49183060c581623668e3230e813e27491760a381ae58e96165798d1e18a865225895910c5c3160c69b6a591810698a82050c6c6ae6da96450c5c2b61ab813e0bf43070c5a47204182420c143170c586ae67398ea6da96490c5c2ce54a813e0c1db6a041823e592924650c89ea19b90f50c0d24645d96390bfc23654942fb041824208f85c250c42f38ef90ea17d86150b9c24254a42db04182d208f82421c194310b4ca1a1e842cf0908105067c32a1778d9a12582b613c810659281620a395fa06795e69aa890e66d419f325865a24d824250c917658e8d1e00f819d0adc23e041423308f9645041c10658f823283a4107041832a64b428f0a0874e3c54233041992e08c834e58f423308c99be0a3977a670428f08c99bea0f963e13c81d108cc10664b938614d951e28a823658f410708c99c2041934266f41070a3864204198ea58f428f08c99c24e1883108cc10658f82325de99bd08cc10658f853683a41074e181060b399c216b828e11e8df208c99bd0a3d8ce19382ce670862a28485ae4e1951e15e85c22899c5208c998a61799be0b486423be97160ad828e09242d318aa63611291450b3d386224417b058964605e86ae58f417b058964614d8205058cece058803a58f89c605e963a34782ce57e857e35c96ee2a596310b3c03a058963e090943249182ab063859a0578786072417b00e816258f817a081c24250c417b491917500ec162039820611e81523e4834e08c803a05f847a8ce81e63b3857e35c817a18a80f261691ee016883e03fa88e11082e105ed92a05e992108cd92e633971e66b420705882066da82310a9cf16007423363382425344207079857e35c832a08080f205c99ae0909519080d92e09094f1058e26e261816201b859258e8ece36681a657ea3b2585862a3828169069c5922778ece35ca41603c813a72a961505ad5a60bc406f199813a6da816a6329322682806e14583ca629416b199813a1648ece905937e014416304fa42e3b3951a50c8d1e199813a6828b366da917a9ec94d1051cbc200040e7051999e04f951605899aa03999a61648ece0699636199813a6da98c6905816a66641ab000894a23540e7051999e4dd81a60399635069c146667813e08d9515058c14666793760f6a1c666099a6668960a2249635051c14608f9636090a83e545414766a8146649823e0ca9635051ceda08f963605199a624d9376170999a1428d1e46990e26daa7b2631414708f963637c824254540b73308cc602d41370b882d21d68401049c07a0bd82fa11b410b05b84b61d9824601240df00684d102dc41a087875a09b404f1d08135002c0b600285aa00e823601340db38f8c123028795013c23e1ab94e100ec0b600285aa2348572013803a03691da50a94ee5378102273864a53580e6538892213c89fe52a844600f86e2) (ReplayFast.packedGroup 6 0x12a8d16233917a4628b363c788be32b813a00a407b08f804b00580020168bbe0158012019813e3b093aa594972620881d267d80470128045019cec218680762ef806650d80ee07495363c2953d019c242061a2c63c2803a5d28b660cb82360219595015c016000805a004810e1ce806601589fa2318bbe018c24203b4057000805a004810e1ce80661868062015807791c88c5019c66e04f89ea4c2823e1be404b377860d011c016000805625b80468248b1a00e804a04587b61eb826a84b8a91015c1120438555011c96e005a0920768046080804b1698309011c4361528722045818295c84f9005c0462f780162aa80460ab40170128016015811e011a1523b0854a0048bde81f8a829f2807e39782122f6806601d8d6e3bb803a4ac81d256595a656786fe0fc40773b080560128016047a15215280120118bde0168a829f28e5e01fa07e084806600e8ba6281807a45d896e4ac851201d853211588e901ec04a00580560478a063b0a15215280120118bde0168a829f28e5e01fa07e084806600e8e662318c72378807a26b87ca276822205585be02d816212d8762314840102de14e0fe84c101ec8f285480c5019e0e221ba4821a987b2262896a31c40170158046045801602281e5005c1160118bde0058121015c10e0448056011a1523b0805a2f7a07e0228a829f280163998e5e2f68aaa02d80661158012044809200ea2c60288c7200b8bfe1cba41d019c012016811201e84520d5809207883120bd803a0a88b160198b76956a2c681a802e1d08d862028416949811902dc31e23140570118a829f2866d012c04603d80fe015803a8e5804a81f8fa5015c0fe03d804602d87ae2aa805502dc0fe011808b2af80572f780162f640473b08cc23338cd201180f601680568e5a5ba1cf894e6e88129015c06e03940473b08c9e3308cce334808a0b7811e004804604f80aa00ea3968a48056144823e565959e21480b9015c09e3338c9e2868f06188866e05387420158dc6263868a06f4047016a152011408b02d811e0c4a1520498066096805a121802e96e8092055884e00e802a02240b7047805a30ea15201180b61ee809200e40b78b1801201680aa8548c722318b5201140930b883121d58401011c11204380923278ec200480f6011a1c63c1a06a31c81d2113858e0f182e209d831209e87f62c78b0608240470fd80468e5a5ba0288485011c1120438092004804689c824605c409334b84f202440479ef8bde04380f60448c9e02d8b8e85391122f884322ae85f219a834210485aa05e8de206e80460758355091ce320fd8bde04380f6044863289c80a213c814200b8c9e055808b854805606382c202d8b8e85391122f8843217c808902dc42a0e184b6049828501bc0b601b41730eb823605c423308c82360908cbe0eb423305c8bc203b953505cc17255c422b07b86e9088c3b60f987620ec41e71eb804a00e417308f83ad040c63e13b969d010c88600e4013079805a714832a0cf810209682560a9817208880122fc812a0fd82320008042a23810e04580fa11786b213888fe244822a8cb8ea220b83a214e823a2ba8b72094401308881020a98a6a0958a4e71481e601689ea091873a0048ef29f24247383832aa23811603e890a244822a906877a20b96b23a883cd040c89204082233b0822213c4103091805a714832a0cf8a2612187de0b1892603e82620408ea224e815628c81ca8548566127982a2958519098c05a1348bde330a5ba03c424724980fa0169c520ca833e0888272854801108cc25609783f616d42079f68a9d080c05a84b8116043a1521eb803a0128202081875a80883667a58c8a0f5869e8024207016a12e04381161eb803a012a15280b83667a88c8a0f5869e04c4203016a12e04381161eb803a012a1521af8c8a0f5869e6fe41f713486a239789b506bc71211a41ab27680a61d0419319d8191069c72e00e41972ee810905fc40e0a7875a1d582921bda1663308169036cb523be8e3e35f896620380da3548b42294891d05ec54237185a905ac10e13441631c7824630a83520a4415337682e9042c6320004107182933e30f8d0503cc10a039c7ae00e400f28680e5002c256057800a0df82c612981c9002c0f21baa166854825605488320b48106002811239f92b21758692308844e1a1800d054c2560aa400b1baa15203c842e129859a15c851a2b2876a28fa12e938815e859825604f8d9a00a800a0df803a35c810620d838e03f811223d88fe013a6b60ae83821a381d207d8532a0b8b1e56b958ea1e9595041ccfe33c8ea2308842617540f3057a16684b8256118810e04580fa00a90f6249803a109869204c40e7293825609840bb1bf83e901bc63a3338049014ca12106403b05a803a014815253c405303c80ba014806e89b84f2041803a05482fa2de951a039951224882f1054c05289b82cd03cc05289b810600e824247940bb014806e89b84f205a80ba3bca1be27a805a20c850617392f1)) (q (ReplayFast.packedGroup 6 0x3aba6ca3b090fa31181d200d405f1ce802200b8a2a07e8101008c022019805e2898053014810a05c4023019805e00884d21ce9176057809e14d81ca8d880ee16ea7ba2468ebe120841103bc4d2037a6aa0d1406701780221c484d21ce89ea16c863635381de3458d5e3b0855e019a69a057809e037a10200aa16e04787c6211888d019c73a008855e2898c72018a06a0748a7a019803a028819a86085aa34a81261d740679d787e21658525017c13e8b1803a017a1c60f680762d983a62c498e1017c73a00884d21c489de077855e8b189861c5803a04f8a26046805e005869a04780ee22280661d883a62d990123738dde0d0405f046a2c6261813e1c484d20448d2e87d8132037a7a28488a42254805e089413327781ad046c4d21c489de077811a18093128a5411b00884d21ce80de9e88f0e2908a6221a410301b801503bc2322228619013c02e055804e2c18412376a44d01cc1021ba406f18c8171019c4ca0da9d8100cc0323398cde32e8cd2118805a03e800a01980ee01c825e01ba13501cc0fa00c8cba01684623348cde339810e00280ee84b811a00ea80a126823a1b7807285d894e1ed89121cd938a0b59292121407300c8cd2016846232e8cde33980fa00280ee84b823a043811a00ea80a019801228f8a4e2b181320b5959a8b1827e01c41330ae853e153411b1d1871a29083461ac845e1d983c103bc10e1eb803a03b80b6322807a08040ef04387ae00e80da322820202ed7be0d980b9036c7ae00e8b2602e83760e440bb3b7a01d02dc0b61d987566d1837670040b7025837675f9d966d38c0270c4097707875a808407b1d9875670083666e0406701980321a78009019c05a04380323398cde3348462019a12e0ff825e0cf806f0d18a4207b871a85d88aa05689d9019c1320394033004846200c84b21258ca6025403301680321778bf201b4033016801269380320a0806e019810e43d81f2019805a693803201b8282189863202d406700c818e12e859e22e8d3a354879a5c0891e22b82b200b4033004846200c88ba35f807a9598c0a3048b4a1e5939637a806612984d6099804d019c4620048d7e01e8c0a304879632980da22e88d201683ce083869221287162b440330199a4e0048462016810e00c815e8d8807a32c9102329a5660f382d60cc407b27586923ae403316a83be00c40671188066322a15201e4067118805a01985a901eda4e0048462016810e01ea166147818a81a406f0438015014c232016404b189a3b2011ca6e059a7fd00dd5ae18a958d007df261d89f31005c06e00d80168598119005c06e00583de04d8cb28c5814e01b801604d8cb220d801d005c06e00d811a005803601b811603e8046118804a337834600080322908a520548b6287b8a12014821e09b821a300839d011c06e045801d005c0ee005401f0118206007401702e806e0e88116000836201b80361ac829e03e801502ec39600d838a03b806e30a80ba053c11611740bb0008c0202e413700d811a01b40ef00d806e01280ee046c11607940ef2aa816102ec0fa0b2404b00d806e3358cca079403700d806e012846284b80ba2848116002865e0f385b633a8ab222a81dd02ec04a222800a87b81b1021ce0e0ee404b00d808602ea1762b1804902ec0861c58036000a2c60078f1614d8119021c9e6677808602ea2c62348f15021c06e045a28e00da11203b801d00dcabe01b80360588cd6332880500de3962af806e1cd87321e0877e058846233482be00d406f021806e96e889a2afa396058813604a814e05f8806330a2c6859817905fc08601b88868e5414f2af88aa1cd87422964137021806e8e5a70e96e406f04d8086239808601b888a6938cc2079406f0218a1201b803a221a6761b9814e079a56e050417b2848141058cbda01f8bdd021c0860028d2e007414f85981e5021c0862228a12053800a050414f02188861d2a166021888a284888600e800a18e41270188bbe23140871ce87de0538002049861a2ef8026018c062021414f04f8137002801d049c73a1f78076186411b4c2824260a40ef2348055031c9ea2df40bb89e801d00dc03600e9a4e284852a087876609b40371d181e630e9a4e84b8a1214a839a087824a2a380360a240b71ad997d021c18654d407308fa5a9015cf16012ce0e12a40171038c020a6400b011804a002810e3398cde07987ba0579105002c0161ce804a011800224b805a45d803a1c5800a093811233c80920d6817e02ca101002c04a005873a45d804624b871600e813e0168056336807205785e6002807a8c4a3629aa407301680020bb836e01c407b057806607240731a683a61d88389019c00a32284a6071a699015c056079404b011a26e012405701680460058002337824e85981361a6862e0db875a0e2404b004804601680160008ef208c40470158016000805a004806604f80720058002015805a00480663b08bbe2ee804a01e9596597924e208917614c91ee24880465968e0e) (ReplayFast.packedGroup 6 0x26c09a004942d026c09202b950e3b589fa53d809a1ab950902bc9fa1aba87e542942e58294f5024c09200f80ad02dc9de2578876283404301080e500fc13e0048092016803e027810e021802e063823e02d403f016813e43d801a00f806262f40b757d803f024803e02d40af004816500fc03e004809202b843e08f809102bc0ba02b8e7645d86ee4da40bb23480af00480ae15d809208f958d02bc09202b80b7004823e017962d02bc09202b823e004923d02bc0ae02cc01201140af13c809200480ae08f80b258a8d7234788ee5b2a8321f5961902cce321e880a502bc092004823e58740730698071024c01201180ae004809102bc2d20169942006814665d40ab069882d029c0a6004805a0519619029c01258b40a3064867618740670048065025c1a6209408f330808d024c4f214b408b00686f9013c01a0134087006812901fc01a2f7407b1d1871501dc7462d9403b1ed803901cc7a600e406f21b803901ac96600e4067019819e2888067017968e5958146016406318c8015017c01a016404b30e8f15009e0e200e4007001a14e03c401f13c8141001c7ae00e80160018072007875a6e9836a6d3401f2b89f29001c7ae00e801600180261d98ab600740272b68015001c7561d88005006c026006804a13489ea01784ee021405f009801a01285e6134404b006802627a804a276822a008404b27a802631083ba00684ee008402700689ea01f80262f6a7ca2aa8abe01291128538c4207b8066017803a9f3a2961a98929017c06e019801a009a7ca01291128538c425a7806a047801601f8bda2ae8fce04e81ee2af8aaa29fa1520048ba627a807601e8b122c686c21a78c8607a83fa4ac8f0a01781c2018407b6e99d2271388121f29f422279dda0fe869e7c54077115806f01f80262f68aba01291123f3807604f8a2226e406b101855e04b8709019c0269f289ea19b807627a80269f2866e03d811201f8bda01291125a781ee310a14e2aa801a019806e02b806a1159ac2906882e10284921304073761836a7cc4067012911201f80262f68abe9f28ba627a806e00e8b122c6866e5a7813a00480620f692b1018c06281a8aa293f806501bc0269f28079012c07e0098bda2ae8abe2aaa7ca854801a27a84b601b804a044866e05b8076320807200e807b028884d01cc16e12d8756024923a746406f27aa239012e152006807e0098bda2af8aaa03c84b69f280123b0804a91c86d201b807681a8b1631c406f854802691c8e5e00686569f2806e12880c625480a62238c3203a406f27a89ae1b6406729e823e08d9559017e48222386a6262404b91ca152006807e0098bda2af8aaa03c84b6195801227a804a01d805e07f81f621b803a2c48eee81a405f00580125a78626011404b854801a01f80262f68abe2aa80f200586569f2801201287ca3a88a3a03490f6109404b03f89ea05789da06aa16e26ba631009e152006a1c613c8ef2050401b0198c4201289ea043801601b86360ee8116147801a3738d4a8b480d9006c0fa019810e09780260cf83d221fa12200689ea310806e0ee851e0458032005804a9f584a203180da09995e28a3402704589ea0198c4201b83ba147804a004803218d810e00583de097969e82f80da3738aae017827e8b1878a0499afe009406f04381160199112310a14e0f5870a0f48b8e44a83de09789ea07b887e5a7812e593a419019c04a0458032043806601f81220ab808a2b08079019c10e045804a117806e019807101ec01603387ae00e97be0d78391019c06600e874a02e801501cdea280b83660cd406f859845d012c04a20d803201ba7ca01c8b8e0f78c420d1801a0f483d65a7870a04b802e035826687a407301c806e012803a01e8aaa2af810e005809602a875a75f835e7a540ab3038015025cb3e005407b00c816201b4073854806f012803a01b807a1d2a166043807101ec03a05a80161ac875a1d986ba84580c101cc01601e86be025875a0d99e9501bc072012803a27a810e03e83de0058c420eea28e02d805f00c89ea310a30a3738b65015c626005404b20d8032043804a01f805d012e2c613c8836043806602c801603e80329c3806e8ca80aa0158e5a02f86b2012a7e609f404b13c80b200481b61aa804a16a40bf043878a27a825e0f7884e3af87360f5830e1ea40b318d85b502acd4e2ea80be1588736140881501be70e27a87ae383822d019e1661eba70e819405f2f6812215a40533538f06975805a13c80328548141013c5de2fc403725a803900acaee2b9882d009c026468833a4c68e6a17e40231ce80221d0815610780221ce884e1ce8022055802e00d801600a9176234805e2c1848e0c94037134873a00881561d0811218b803602b853602c80de840a6ca1a28cf213140371ce82c602a805100ac73a008815600b801600d802a017848e0c984128b4804d017c4d20cf842201b4037005873a008802e06384d2055805e037833e9e8a10229484220b0806e14da362))))) (q (q (ReplayFast.packedGroup 5 0x8804603980723b080362c2802210e808e01880922fa801e4578f1e17880ce03280a2002813e02d80d9028c00a039802200d807202480ca3b0808e2c2843a0188bea007915e3c785e23a88c326258662804809b0218059024c0e6023806200d802285980fa043805a117882e20a805692a890e035408f008808e03e80a9023c02230c808d01cc02201180e60028d2e13c80720148216016801a021817214885a60244073008803b0398046016808680f40370398036018807234b84f208fa036012805e002975900dc00a0858026069809a00e80360178171026c10e0084073039800a01c89fa04f80b63bd80ce0364073008808e016809a30c801a01f89aa02880c218980b9008c0e6002805a006807e02780867cd806201480260339a3e008806a84ba16601c40db08d957d00ac02a03640e700480ea00280e503ac0ea08d800a03b805e67e40ef04f800a017954103ac00a08f80e7017965d024dfa21b08001002c00a01640070248005036c0da00140a3028800501dc07600140e3041800501fc07e001408b0228005037c55a00140cf5828005030c4fa00140b39b6800502bdf6a00140a74338005027c456001408f85a8005021cbbe00140672108005018c85600140532168005012cb1a00140432c4800500cc04a001402f2fb8005007cc9200140173b88005002c00601f8195001c0063b080a613c400702b80060028059001c006014803202180122728171001c05a001800b18c800a018400700680060048175001c0320218012016801a007801601886ca05c852245d800608f815e59e802256ba12e859851e0108b1e160401f016801a00c8086004801e05c809e002802e18980cd007c05a18c800b0028065001c032021917696e813e13ca152007808e0308005019c032007811201940870218059019c0b2019409330e8091036cc3a05240a76938065028cc3a029407730e8075010c0420194053014806500fc0a200f401f0078065023c08e019407f30e807d022cc3a02240d79c9803d034e69a00f40cf07e803d031e3b200f40c3333806502fc1ee00f40bb19e803d003c15e00340b38598cfe854801d00cc03201940a74a38f15026c0e217240932b98149011c03201f805900fc03e0244027277802500fc6ae00f8012282801200f81a201180ae00f823602680920c78d163bd89ea3b88012586a49e00987fa587409b026803e004823658b409b00f823630e8e32029403f00f80b202680af89b8065) (ReplayFast.packedGroup 4 0xb87fe423914a02a805900cc6ae01b401700586ae011402700480c9007c05a009809e02184f201f801e7d480320048066127401f0078026014801213c807e0218002045810e00e803203280d2013806a07340d305780c9019c5a603240530148066022400b00284f5033c0e203940cb0028171030c0de03940bb002852102dc70203940b303380e502ac0b203940a31bf80e5026c7c2039409727080e5024c00a49c408f0029401021c086039406701980e5018c062039405301480e5022c00a68540770029a2901cc00a513406f002957d017c00a55c40570029679012c00a5a14047002969100dc00a59a402b00295f1008c00a584401f01b80070028012001802600780fa043805a025801a01589920348171007c05e039800a001802200480265a18052007400703980120088062001801f016807e027808a7cd4007039800a0188012008843a00a8bea00d8b0a00180762aa80b613c801e4578f1e1789686032847d00dc046039806200d800a004802201795ad00dc04a026a02d00ac046039800a0188012008802a016801a02295ae012a02d00ac0fa20a899220b872623d800a0398b0a004802200a807623280b601784f25a1967a17891f620e4023)) (q (ReplayFast.packedGroup 3 0x16807e0218002189809e001801e01889420058236004803e1ab80c60118022010859235c80ad004c236003801200a4017016807e02186ce000400700181a2009400713c8016017801202e808e007917601d80a200b808a001801e0168116021809e01f807a7cb402f00780ce04e80b6020a311005c01208f802d003c01200584f200d805a021807e000862602f803a11d800e08f89ca02e403b00580c900dc01600bc04a02584f200780a643a8092032917601580c20218059005c03a005803621d8005005c03a0058c96007806200b403b04f89fa02c823600c402f026872a) (ReplayFast.packedGroup 1 0x16801a003800627e813e016808601f80021898012002803e01c80b200c4013))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1551:=zu 29 1 [28,25,13] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1564:=zu 29 1 [25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2635:=zu 51 0 [50,55,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2738:=zu 53 0 [52,55,21] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3341:=m.conC 6 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3510:=zb 19 2 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3539:=zb 22 2 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3542:=zb 22 4 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  intro h16 h32 h70 h72 h78 h84 h90 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u96 := (R u32 (m.sepC 31 (by decide)) 32)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32901 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 24 2 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1187,(zp true [47,61] [16] 1 0 (by decide)),Z1187,Z1187⟩,⟨Z2018,(R (zp true [21,38,61] [] 0 0 (by decide)) u86 86),Z2018,Z2018⟩,⟨Z2810,(zp false [3,33,53] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R u72 Z385 72),(zb 48 0 (by decide)),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u90 Z1358 90),(zp true [11,28,47] [] 0 0 (by decide)),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨bk107.1.2.2.1.2.1,(zp true [26,41,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2893,(zp false [17,20,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(zp true [11,41] [32] 0 1 (by decide)),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1509,(zp true [14,26,41] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨Z2456,(R (zp true [37,55,61] [] 0 0 (by decide)) u102 102),Z2456,Z2456⟩,⟨Z3105,(zp false [18,29,39] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z1004,(zp true [22,47] [16] 1 0 (by decide)),Z1004,Z1004⟩,⟨Z1745,(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),Z1745,Z1745⟩,⟨bk113.2.1.1.1.2.1,(zp false [51,53] [40] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨(R u127 Z3298 127),(zp false [23,29,54] [] 0 0 (by decide)),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 31 4 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u32 Z1203 32),(zp true [11,14,47] [] 0 0 (by decide)),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2052,(zp true [22,26,61] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2842,(zp false [6,20,51] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨(R Z483 u26 26),(zb 54 4 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1393,(R (zp true [11,37,61] [] 0 0 (by decide)) u102 102),Z1393,Z1393⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u90 Z2979 90),(zp false [17,27,51] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(zp true [14,28] [32] 0 1 (by decide)),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u78 Z1555 78),(zp true [14,35,55] [] 0 0 (by decide)),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨bk113.1.1.1.2.2.1,(zp true [55,59,61] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3179,(zp false [20,23,53] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R Z1090 u86 86),(zp true [26,55] [32] 0 1 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1833,(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),Z1833,Z1833⟩,⟨Z2662,(zp false [3,17,29] [] 0 0 (by decide)),Z2662,Z2662⟩,⟨Z3341,(zp false [23,51,54] [] 0 0 (by decide)),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,(zb 37 2 (by decide)),Z141,Z141⟩,⟨(R u90 Z1281 90),(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u72 Z2093 72),(zp true [22,38,61] [] 0 0 (by decide)),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2859,(zp false [9,17,29] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(m.conC 8 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1422,(R (R (zp true [14,19,21] [] 0 0 (by decide)) u84 84) u86 86),Z1422,Z1422⟩,⟨bk45.1.2.1.2.1,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,33,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z908 u26 26),(R (zp true [19,22] [16] 1 0 (by decide)) u84 84),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1615,(zp true [14,47,59] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.1.2.1.2.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3206,(zp false [20,29,57] [] 0 0 (by decide)),Z3206,Z3206⟩⟩,⟨⟨Z1148,(zp true [35,41] [32] 0 1 (by decide)),Z1148,Z1148⟩,⟨Z1866,(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),Z1866,Z1866⟩,⟨bk113.2.2.1.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3465,(zp false [27,29,63] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),(zb 41 4 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u90 Z1342 90),(zp true [11,22,55] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2196,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z2196,Z2196⟩,⟨Z2877,(zp false [17,18,20] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨Z605,(R (zp true [11,19] [16] 1 0 (by decide)) u84 84),Z605,Z605⟩,⟨Z1473,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1473,Z1473⟩,⟨bk45.2.2.1.1.1,(zp true [35,47,61] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3078,(zp false [18,20,51] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u32 (R u16 Z1637 16) 32),(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨bk113.1.2.2.1.2.2,(zp false [23,51] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3264,(zp false [20,53,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z1167,(zp true [38,41] [32] 0 1 (by decide)),Z1167,Z1167⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2754,(zp false [3,27,39] [] 0 0 (by decide)),Z2754,Z2754⟩,⟨Z3521,(zp false [29,33,54] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 26 1 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1191,(zp true [55,61] [16] 1 0 (by decide)),Z1191,Z1191⟩,⟨Z2025,(R (zp true [21,41,61] [] 0 0 (by decide)) u86 86),Z2025,Z2025⟩,⟨(R u127 Z2818 127),(zp false [3,39,54] [] 0 0 (by decide)),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(zb 51 0 (by decide)),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1362,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1362,Z1362⟩,⟨bk107.1.2.1.2.2.1,(zp true [26,47,61] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2942,(zp false [17,23,29] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [11,55] [32] 0 1 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1515,(zp true [14,26,61] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨(R (R Z2484 u80 80) u111 111),(zp true [38,47,59] [] 0 0 (by decide)),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨bk109.2.2.2.1.2.1,(zp false [18,29,57] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z1008,(zp true [22,59] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z1756,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1756,Z1756⟩,⟨Z2645,(zp false [53,63] [40] 1 0 (by decide)),Z2645,Z2645⟩,⟨Z3307,(zp false [23,30,39] [] 0 0 (by decide)),Z3307,Z3307⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 33 1 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1214,(R (R (zp true [11,19,21] [] 0 0 (by decide)) u84 84) u86 86),Z1214,Z1214⟩,⟨Z2060,(zp true [22,28,61] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2847,(zp false [6,27,51] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R u90 Z488 90),(zb 55 2 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1401,(zp true [11,38,59] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.2.1.2.2.1.1,(zp true [28,38,41] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u90 Z2987 90),(zp false [17,27,63] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u32 Z1574 32),(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3183,(zp false [20,27,29] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨Z1096,(zp true [28,47] [16] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1847,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1847,Z1847⟩,⟨Z2671,(zp false [3,17,53] [] 0 0 (by decide)),Z2671,Z2671⟩,⟨Z3357,(zp false [23,53,63] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 38 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u90 Z1287 90),(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2102,(zp true [22,47,59] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨Z2865,(zp false [9,20,27] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(m.conC 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u32 Z1432 32),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨bk109.1.2.2.2.1,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(zp false [17,51,53] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩,⟨⟨Z957,(R (zp true [19,38] [16] 1 0 (by decide)) u84 84),Z957,Z957⟩,⟨(R Z1619 u96 96),(zp true [14,59,61] [] 0 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk49.1.2.2.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3210,(zp false [20,33,39] [] 0 0 (by decide)),Z3210,Z3210⟩⟩,⟨⟨Z1153,(zp true [35,55] [32] 0 1 (by decide)),Z1153,Z1153⟩,⟨Z1877,(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),Z1877,Z1877⟩,⟨bk113.2.2.2.1.1,(zp false [3,23,27] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3493,(zp false [27,39,51] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),(zb 42 4 (by decide)),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u90 Z1346 90),(zp true [11,26,35] [] 0 0 (by decide)),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2204,(zp true [26,35,55] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2881,(zp false [17,18,39] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨(R Z614 u80 80),(zp true [11,22] [16] 1 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1480,(R (zp true [14,21,55] [] 0 0 (by decide)) u86 86),Z1480,Z1480⟩,⟨bk45.2.1.2.1.2.1,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3091,(zp false [18,23,29] [] 0 0 (by decide)),Z3091,Z3091⟩⟩,⟨⟨Z992,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),Z992,Z992⟩,⟨(R u32 (R u16 Z1642 16) 32),(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨Z2574,(zp false [27,39] [40] 0 0 (by decide)),Z2574,Z2574⟩,⟨Z3278,(zp false [23,27,29] [] 0 0 (by decide)),Z3278,Z3278⟩⟩,⟨⟨Z1175,(zp true [41,47] [16] 1 0 (by decide)),Z1175,Z1175⟩,⟨Z1949,(R (zp true [21,35,55] [] 0 0 (by decide)) u86 86),Z1949,Z1949⟩,⟨(R Z2781 u102 102),(zp false [3,27,63] [] 0 0 (by decide)),(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3528,(zp false [29,39,53] [] 0 0 (by decide)),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 28 2 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1195,(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),Z1195,Z1195⟩,⟨(R Z2043 u111 111),(R (zp true [21,55,59] [] 0 0 (by decide)) u86 86),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 Z2822 127),(zp false [3,57,63] [] 0 0 (by decide)),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z406,(zb 51 5 (by decide)),Z406,Z406⟩,⟨Z1371,(zp true [11,35,55] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2963,(zp false [17,23,51] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [14,19] [16] 1 0 (by decide)) u84 84),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1519,(zp true [14,28,47] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk49.1.1.1.2.1,(zp true [41,47,55] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R u127 bk109.2.2.2.2.2.1 127),(zp false [18,39,53] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.2.1 127)⟩⟩,⟨⟨Z1044,(zp true [26,35] [16] 1 0 (by decide)),Z1044,Z1044⟩,⟨(R (R Z1782 u66 66) u102 102),(R (R (zp true [19,37,41] [] 0 0 (by decide)) u84 84) u102 102),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2649,(zp false [3,9,20] [] 0 0 (by decide)),Z2649,Z2649⟩,⟨Z3320,(zp false [23,30,57] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 33 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u72 Z1237 72),(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2072 u8 8),(zp true [22,35,59] [] 0 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2851,(zp false [6,29,54] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R u78 Z498 78),(zb 57 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1409,(zp true [11,41,59] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.2.1.2.2.1.2,(zp true [28,41,55] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z2993,(zp false [17,29,51] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,47] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u32 Z1580 32),(zp true [14,38,47] [] 0 0 (by decide)),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨bk113.1.2.1.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3189,(zp false [20,27,57] [] 0 0 (by decide)),Z3189,Z3189⟩⟩,⟨⟨Z1102,(zp true [28,59] [16] 1 0 (by decide)),Z1102,Z1102⟩,⟨Z1853,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z1853,Z1853⟩,⟨(R Z2678 u84 84),(zp false [3,18,27] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3388,(zp false [24,29,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(zb 38 5 (by decide)),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u90 Z1334 90),(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [22,59,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2869,(zp false [9,23,51] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z565,(m.conC 7 (by decide)),Z565,Z565⟩,⟨Z1449,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1449,Z1449⟩,⟨bk109.1.2.2.1.1,(zp true [35,38,55] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3063,(zp false [17,53,57] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z962,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),Z962,Z962⟩,⟨(R u32 Z1629 32),(R (R (R (zp true [19,21,37] [] 0 0 (by decide)) u84 84) u86 86) u102 102),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨(R u127 Z3246 127),(zp false [20,39,51] [] 0 0 (by decide)),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z1159,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z1159,Z1159⟩,⟨Z1883,(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),Z1883,Z1883⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3500,(zp false [27,53,63] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u72 Z336 72),(m.conC 4 (by decide)),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u90 Z1350 90),(zp true [11,26,47] [] 0 0 (by decide)),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2885,(zp false [17,20,23] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1490,(zp true [14,22,28] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.2.1.2.2.2.1,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3097,(zp false [18,23,63] [] 0 0 (by decide)),Z3097,Z3097⟩⟩,⟨⟨Z996,(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),Z996,Z996⟩,⟨(R u32 Z1647 32),(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),(R u32 Z1647 32),(R u32 Z1647 32)⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨(R u32 Z3282 32),(zp false [23,27,51] [] 0 0 (by decide)),(R u32 Z3282 32),(R u32 Z3282 32)⟩⟩,⟨⟨Z1179,(zp true [41,59] [32] 0 1 (by decide)),Z1179,Z1179⟩,⟨(R Z1965 u6 6),(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2785 u86 86) u102 102),(zp false [3,29,53] [] 0 0 (by decide)),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩,⟨Z3540,(zp false [29,51,53] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 31 0 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1199,(zp true [11,14,35] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨(R Z2048 u111 111),(zp true [22,26,35] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 Z2833 127),(zp false [6,17,51] [] 0 0 (by decide)),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 54 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1385,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1385,Z1385⟩,⟨bk43.2.1.2.2.2.1,(zp true [28,35,55] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z2972 u26 26),(zp false [17,27,29] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z776 u111 111),(zp true [14,22] [32] 0 1 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u32 Z1534 32),(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨bk49.1.1.2.1.2.2,(zp true [41,59,61] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3158,(zp false [20,23,30] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨Z1067,(zp true [26,41] [32] 0 1 (by decide)),Z1067,Z1067⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u84 84) u102 102),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2653,(zp false [3,17,18] [] 0 0 (by decide)),Z2653,Z2653⟩,⟨Z3327,(zp false [23,39,51] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 35 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1275 u26 26),(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2083,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z2083,Z2083⟩,⟨Z2855,(zp false [6,51,54] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(m.conC 2 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1413,(zp true [11,47,61] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk45.1.2.2.2.1,(zp true [28,47,59] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z904 u26 26),(zp true [14,61] [16] 1 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u127 Z1611 127),(zp true [14,41,55] [] 0 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,29] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3199,(zp false [20,29,39] [] 0 0 (by decide)),Z3199,Z3199⟩⟩,⟨⟨Z1110,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z1110,Z1110⟩,⟨Z1859,(R (zp true [21,22,35] [] 0 0 (by decide)) u86 86),Z1859,Z1859⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3417,(zp false [27,29,30] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 41 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u90 Z1338 90),(zp true [11,22,35] [] 0 0 (by decide)),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2175,(zp true [26,28,47] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2873,(zp false [9,29,53] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨Z579,(zb 61 5 (by decide)),Z579,Z579⟩,⟨Z1467,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z1467,Z1467⟩,⟨bk109.2.1.2.1.1,(zp true [35,41,55] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3073,(zp false [18,20,29] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z982,(R (zp true [19,59] [32] 0 1 (by decide)) u84 84),Z982,Z982⟩,⟨(R u32 (R u16 Z1633 16) 32),(R (R (zp true [19,21,55] [] 0 0 (by decide)) u84 84) u86 86),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨(R u127 (R Z3260 u111 111) 127),(zp false [20,51,57] [] 0 0 (by decide)),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨Z1163,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),Z1163,Z1163⟩,⟨Z1887,(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),Z1887,Z1887⟩,⟨Z2743,(zp false [3,23,63] [] 0 0 (by decide)),Z2743,Z2743⟩,⟨Z3506,(zp false [29,30,63] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),(zb 47 3 (by decide)),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u90 Z1354 90),(zp true [11,28,35] [] 0 0 (by decide)),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [26,37,61] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2889,(zp false [17,20,33] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,37] [16] 1 0 (by decide)) u102 102),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1503,(zp true [14,22,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3101,(zp false [18,27,51] [] 0 0 (by decide)),Z3101,Z3101⟩⟩,⟨⟨Z1000,(zp true [22,35] [16] 1 0 (by decide)),Z1000,Z1000⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [19,28,37] [] 0 0 (by decide)) u84 84) u102 102),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.1.1,(zp false [29,54] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨(R u127 Z3292 127),(zp false [23,29,33] [] 0 0 (by decide)),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z1183,(zp true [47,55] [32] 0 1 (by decide)),Z1183,Z1183⟩,⟨Z1996,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z1996,Z1996⟩,⟨Z2803,(zp false [3,30,33] [] 0 0 (by decide)),Z2803,Z2803⟩,⟨Z3546,(zp false [29,53,54] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 24 3 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1188,(zp true [47,61] [32] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2020,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z2020,Z2020⟩,⟨(R Z2813 u63 63),(zp false [3,33,54] [] 0 0 (by decide)),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u72 Z386 72),(zb 48 1 (by decide)),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u90 Z1359 90),(zp true [11,28,55] [] 0 0 (by decide)),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨bk107.1.2.2.1.2.2,(zp true [26,41,61] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk49.2.2.2.1.1,(zp false [17,20,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(zp true [11,47] [16] 1 0 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1510,(zp true [14,26,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨Z2478,(R (zp true [37,59,61] [] 0 0 (by decide)) u102 102),Z2478,Z2478⟩,⟨bk45.2.2.2.1.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩,⟨⟨Z1005,(zp true [22,47] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1746,(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),Z1746,Z1746⟩,⟨Z2626,(zp false [51,53] [40] 1 0 (by decide)),Z2626,Z2626⟩,⟨Z3301,(zp false [23,29,57] [] 0 0 (by decide)),Z3301,Z3301⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 31 5 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u32 Z1206 32),(zp true [11,14,55] [] 0 0 (by decide)),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2054,(zp true [22,28,41] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2843,(zp false [6,20,53] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 54 5 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1394,(zp true [11,38,41] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk43.2.2.1.1.1,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z2983,(zp false [17,27,53] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,35] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u90 (R u78 Z1564 78) 90),(zp true [14,35,59] [] 0 0 (by decide)),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,20] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3180,(zp false [20,23,57] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(zp true [28,35] [32] 0 1 (by decide)),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1837,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1837,Z1837⟩,⟨Z2665,(zp false [3,17,33] [] 0 0 (by decide)),Z2665,Z2665⟩,⟨Z3351,(zp false [23,51,57] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z161,(zb 37 3 (by decide)),Z161,Z161⟩,⟨(R u90 Z1283 90),(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u72 Z2094 72),(zp true [22,41,47] [] 0 0 (by decide)),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2860,(zp false [9,18,23] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 59 3 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1423,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1423,Z1423⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R (R (R Z932 u66 66) u84 84) u86 86),(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),(R (R (R Z932 u66 66) u84 84) u86 86),(R (R (R Z932 u66 66) u84 84) u86 86)⟩,⟨(R u127 Z1616 127),(zp true [14,47,61] [] 0 0 (by decide)),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨bk49.1.2.2.1.1,(zp false [18,29] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3207,(zp false [20,29,63] [] 0 0 (by decide)),Z3207,Z3207⟩⟩,⟨⟨Z1149,(zp true [35,47] [16] 1 0 (by decide)),Z1149,Z1149⟩,⟨Z1867,(R (zp true [21,22,55] [] 0 0 (by decide)) u86 86),Z1867,Z1867⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3488,(zp false [27,30,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),(zb 42 0 (by decide)),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u90 Z1343 90),(zp true [11,22,59] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2201,(zp true [26,35,38] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2878,(zp false [17,18,23] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z611,(R (zp true [11,19] [32] 0 1 (by decide)) u84 84),Z611,Z611⟩,⟨Z1474,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1474,Z1474⟩,⟨bk45.2.2.1.1.2.2,(zp true [35,55,59] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3085,(zp false [18,20,53] [] 0 0 (by decide)),Z3085,Z3085⟩⟩,⟨⟨Z988,(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102),Z988,Z988⟩,⟨(R u32 Z1638 32),(R (zp true [19,22,55] [] 0 0 (by decide)) u84 84),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨bk113.2.1.1.1.1,(zp false [23,53] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3275,(zp false [20,57,63] [] 0 0 (by decide)),Z3275,Z3275⟩⟩,⟨⟨Z1168,(zp true [38,47] [32] 0 1 (by decide)),Z1168,Z1168⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2756,(zp false [3,27,51] [] 0 0 (by decide)),Z2756,Z2756⟩,⟨Z3522,(zp false [29,33,57] [] 0 0 (by decide)),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 26 2 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1192,(zp true [55,61] [32] 0 1 (by decide)),Z1192,Z1192⟩,⟨Z2034,(R (zp true [21,47,55] [] 0 0 (by decide)) u86 86),Z2034,Z2034⟩,⟨Z2819,(zp false [3,39,57] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(zb 51 1 (by decide)),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1365,(zp true [11,35,38] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.1.2.1.2,(zp true [26,55,59] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2946,(zp false [17,23,30] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z724,(zp true [11,59] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1516,(zp true [14,28,35] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨(R (R Z2485 u80 80) u111 111),(zp true [38,47,61] [] 0 0 (by decide)),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨bk109.2.2.2.1.1,(zp false [18,29,63] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z1009,(zp true [22,61] [16] 1 0 (by decide)),Z1009,Z1009⟩,⟨(R (R Z1779 u66 66) u102 102),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2646,(zp false [3,6,29] [] 0 0 (by decide)),Z2646,Z2646⟩,⟨(R Z3316 u96 96),(zp false [23,30,51] [] 0 0 (by decide)),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 2 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R u32 Z1216 32),(R (zp true [11,19,22] [] 0 0 (by decide)) u84 84),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2061,(zp true [22,35,38] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2848,(zp false [6,29,30] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 55 3 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1403,(zp true [11,38,61] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.2.1.2.1.1,(zp true [28,38,47] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u90 Z2988 90),(zp false [17,29,30] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,38] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u32 Z1575 32),(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨bk113.1.1.2.2.1,(zp false [3,39] [46] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3184,(zp false [20,27,33] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z1097,(zp true [28,47] [16] 1 0 (by decide)),Z1097,Z1097⟩,⟨Z1849,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1849,Z1849⟩,⟨Z2675,(zp false [3,17,63] [] 0 0 (by decide)),Z2675,Z2675⟩,⟨Z3359,(zp false [24,27,39] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 38 2 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1293,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z1293,Z1293⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [22,47,61] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2866,(zp false [9,20,29] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(m.conC 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1433,(R (R (zp true [14,19,37] [] 0 0 (by decide)) u84 84) u102 102),Z1433,Z1433⟩,⟨bk109.2.1.1.1.1,(R (zp true [35,37,61] [] 0 0 (by decide)) u102 102),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(zp false [17,51,54] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨Z958,(R (zp true [19,47] [16] 0 0 (by decide)) u84 84),Z958,Z958⟩,⟨(R u32 Z1626 32),(R (R (zp true [19,21,22] [] 0 0 (by decide)) u84 84) u86 86),(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨bk49.1.2.2.1.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨(R u127 Z3239 127),(zp false [20,33,51] [] 0 0 (by decide)),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨Z1154,(zp true [35,59] [32] 0 1 (by decide)),Z1154,Z1154⟩,⟨Z1878,(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),Z1878,Z1878⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3495,(zp false [27,51,53] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),(zb 44 0 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u90 Z1347 90),(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2205,(zp true [26,35,59] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z2882,(zp false [17,18,51] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z615,(zp true [11,22] [32] 0 1 (by decide)),Z615,Z615⟩,⟨Z1487,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1487,Z1487⟩,⟨bk109.2.2.1.1.1,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3092,(zp false [18,23,39] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z993,(R (zp true [21,47] [32] 0 0 (by decide)) u86 86),Z993,Z993⟩,⟨(R u32 Z1643 32),(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),(R u32 Z1643 32),(R u32 Z1643 32)⟩,⟨Z2575,(zp false [27,53] [40] 1 0 (by decide)),Z2575,Z2575⟩,⟨(R u32 Z3279 32),(zp false [23,27,30] [] 0 0 (by decide)),(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩,⟨⟨Z1176,(zp true [41,47] [32] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1955,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),Z1955,Z1955⟩,⟨(R Z2782 u86 86),(zp false [3,29,33] [] 0 0 (by decide)),(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3531,(zp false [29,39,54] [] 0 0 (by decide)),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 28 5 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1196,(zp true [11,14,22] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨(R Z2044 u111 111),(R (zp true [21,55,61] [] 0 0 (by decide)) u86 86),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2823,(zp false [6,17,20] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 53 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1381,(zp true [11,35,59] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk43.2.1.2.1.2.1,(zp true [28,35,38] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z2968 u26 26),(zp false [17,23,53] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u32 Z1521 32),(zp true [14,28,55] [] 0 0 (by decide)),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨bk49.1.1.1.2.2.1,(zp true [41,47,59] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R u127 bk109.2.2.2.2.1 127),(zp false [18,53,54] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.1 127)⟩⟩,⟨⟨Z1063,(zp true [26,35] [32] 0 1 (by decide)),Z1063,Z1063⟩,⟨Z1784,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u102 102),Z1784,Z1784⟩,⟨Z2650,(zp false [3,9,29] [] 0 0 (by decide)),Z2650,Z2650⟩,⟨Z3322,(zp false [23,33,39] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 35 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R (R Z1249 u84 84) u86 86) u96 96),(R (R (zp true [11,19,37] [] 0 0 (by decide)) u84 84) u102 102),(R (R (R Z1249 u84 84) u86 86) u96 96),(R (R (R Z1249 u84 84) u86 86) u96 96)⟩,⟨(R Z2074 u8 8),(zp true [22,35,61] [] 0 0 (by decide)),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2852,(zp false [6,29,63] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u90 Z501 90),(zb 57 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1410,(zp true [11,41,61] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.2.1.1.2.2.2,(zp true [28,41,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z2999,(zp false [17,29,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z883,(zp true [14,55] [16] 1 0 (by decide)),Z883,Z883⟩,⟨Z1586,(zp true [14,38,55] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3195,(zp false [20,27,63] [] 0 0 (by decide)),Z3195,Z3195⟩⟩,⟨⟨Z1104,(zp true [28,59] [32] 0 1 (by decide)),Z1104,Z1104⟩,⟨Z1856,(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),Z1856,Z1856⟩,⟨(R Z2679 u84 84),(zp false [3,18,29] [] 0 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3390,(zp false [24,29,63] [] 0 0 (by decide)),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z176,(zb 39 2 (by decide)),Z176,Z176⟩,⟨(R u90 Z1335 90),(R (zp true [11,21,61] [] 0 0 (by decide)) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [26,28,35] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2870,(zp false [9,27,29] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u16 Z570 16),(zb 61 2 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u90 Z1455 90),(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk109.1.2.1.2.2.1,(zp true [35,38,59] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3065,(zp false [17,53,63] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z979,(R (zp true [19,55] [16] 1 0 (by decide)) u84 84),Z979,Z979⟩,⟨(R u32 Z1630 32),(R (R (zp true [19,21,38] [] 0 0 (by decide)) u84 84) u86 86),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨(R u127 Z3252 127),(zp false [20,39,53] [] 0 0 (by decide)),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z1160,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z1160,Z1160⟩,⟨Z1884,(R (zp true [21,26,61] [] 0 0 (by decide)) u86 86),Z1884,Z1884⟩,⟨Z2734,(zp false [3,23,51] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3501,(zp false [29,30,33] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z343,(zb 47 0 (by decide)),Z343,Z343⟩,⟨(R u90 Z1351 90),(zp true [11,26,55] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2886,(zp false [17,20,27] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [11,35] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1493,(zp true [14,22,35] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3098,(zp false [18,24,29] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨Z997,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),Z997,Z997⟩,⟨Z1678,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1678,Z1678⟩,⟨bk113.2.1.2.1.2.2,(zp false [29,53] [40] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨(R u32 Z3283 32),(zp false [23,27,53] [] 0 0 (by decide)),(R u32 Z3283 32),(R u32 Z3283 32)⟩⟩,⟨⟨Z1180,(zp true [41,61] [32] 0 1 (by decide)),Z1180,Z1180⟩,⟨(R Z1966 u6 6),(R (R (zp true [21,37,55] [] 0 0 (by decide)) u86 86) u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R (R Z2786 u86 86) u102 102),(zp false [3,29,54] [] 0 0 (by decide)),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩,⟨Z3542,(zp false [29,51,54] [] 0 0 (by decide)),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 31 1 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1200,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z1200,Z1200⟩,⟨Z2049,(R (zp true [22,26,37] [] 0 0 (by decide)) u102 102),Z2049,Z2049⟩,⟨Z2836,(zp false [6,17,53] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨Z455,(zb 54 1 (by decide)),Z455,Z455⟩,⟨Z1387,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1387,Z1387⟩,⟨bk43.2.1.2.2.2.2,(zp true [28,35,59] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z2973,(zp false [17,27,30] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(zp true [14,26] [16] 1 0 (by decide)),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [14,35,38] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk49.1.1.2.2.2.2,(zp true [47,55,59] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3169,(zp false [20,23,33] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z1068,(zp true [26,47] [16] 1 0 (by decide)),Z1068,Z1068⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2654,(zp false [3,17,20] [] 0 0 (by decide)),Z2654,Z2654⟩,⟨Z3328,(zp false [23,39,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 35 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1276 u26 26),(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u72 Z2084 72),(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2856,(zp false [9,17,20] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 59 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u32 Z1418 32),(zp true [11,55,59] [] 0 0 (by decide)),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨bk45.2.1.1.1.1,(zp true [28,47,61] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk43.2.2.1.2.2.2,(zp false [17,30,63] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R Z905 u26 26),(zp true [14,61] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1612,(zp true [14,41,59] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.1.1.1.1,(zp false [17,39] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3202,(zp false [20,29,51] [] 0 0 (by decide)),Z3202,Z3202⟩⟩,⟨⟨Z1113,(zp true [35,38] [16] 1 0 (by decide)),Z1113,Z1113⟩,⟨Z1861,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u102 102),Z1861,Z1861⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3418,(zp false [27,29,51] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z300,(zb 41 1 (by decide)),Z300,Z300⟩,⟨(R u90 Z1339 90),(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2176,(zp true [26,28,55] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2874,(zp false [9,29,63] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z582 16),(m.conC 6 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1468,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1468,Z1468⟩,⟨(R (R u109 Z2328 109) u111 111),(zp true [35,41,61] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3074,(zp false [18,20,30] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R Z983 u84 84),(R (zp true [19,61] [16] 1 0 (by decide)) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u32 Z1634 32),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u84 84) u86 86),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨(R u127 (R Z3261 u111 111) 127),(zp false [20,51,63] [] 0 0 (by decide)),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨Z1164,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z1164,Z1164⟩,⟨Z1888,(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),Z1888,Z1888⟩,⟨Z2748,(zp false [3,24,29] [] 0 0 (by decide)),Z2748,Z2748⟩,⟨Z3510,(zp false [29,33,39] [] 0 0 (by decide)),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(zb 47 4 (by decide)),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u90 Z1355 90),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨bk107.1.2.2.2.1.2,(zp true [26,38,61] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2890,(zp false [17,20,39] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,37] [32] 0 0 (by decide)) u102 102),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1505,(zp true [14,26,28] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3102,(zp false [18,27,63] [] 0 0 (by decide)),Z3102,Z3102⟩⟩,⟨⟨Z1001,(zp true [22,35] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨(R u127 Z3293 127),(zp false [23,29,39] [] 0 0 (by decide)),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z1184,(zp true [47,59] [16] 1 0 (by decide)),Z1184,Z1184⟩,⟨Z2006,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z2006,Z2006⟩,⟨Z2806,(zp false [3,30,39] [] 0 0 (by decide)),Z2806,Z2806⟩,⟨Z3547,(zp false [29,53,57] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 24 5 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z1189,(zp true [47,61] [32] 0 1 (by decide)),Z1189,Z1189⟩,⟨Z2021,(R (zp true [21,41,55] [] 0 0 (by decide)) u86 86),Z2021,Z2021⟩,⟨(R u127 Z2815 127),(zp false [3,39,51] [] 0 0 (by decide)),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u72 Z389 72),(zb 48 2 (by decide)),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1360,(zp true [11,28,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.1.2.2.1.1,(zp true [26,47,55] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [11,47] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1513,(zp true [14,26,55] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨(R Z2482 u111 111),(zp true [38,41,55] [] 0 0 (by decide)),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨bk45.2.2.2.1.1,(zp false [18,29,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1006,(zp true [22,55] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1754,(R (R (zp true [19,35,37] [] 0 0 (by decide)) u84 84) u102 102),Z1754,Z1754⟩,⟨Z2628,(zp false [53,57] [40] 1 0 (by decide)),Z2628,Z2628⟩,⟨Z3302,(zp false [23,29,63] [] 0 0 (by decide)),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z88,(m.conC 11 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),Z88⟩,⟨(R u32 Z1210 32),(zp true [11,14,59] [] 0 0 (by decide)),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2055,(zp true [22,28,47] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2844,(zp false [6,23,29] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zb 55 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1395,(zp true [11,38,47] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z2984,(zp false [17,27,54] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [14,35] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1572,(zp true [14,35,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,29] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3181,(zp false [20,23,63] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(zp true [28,38] [32] 0 1 (by decide)),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1840,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1840,Z1840⟩,⟨Z2666,(zp false [3,17,39] [] 0 0 (by decide)),Z2666,Z2666⟩,⟨Z3352,(zp false [23,53,54] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 37 4 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u90 Z1284 90),(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u72 Z2095 72),(zp true [22,41,55] [] 0 0 (by decide)),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2861,(zp false [9,18,29] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 59 4 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u32 Z1430 32),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u45 Z2312 45),(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 bk107.2.2.2.1.1 127),(zp false [17,39,53] [] 0 0 (by decide)),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩,⟨⟨Z936,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),Z936,Z936⟩,⟨(R u127 Z1617 127),(zp true [14,55,59] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3208,(zp false [20,30,53] [] 0 0 (by decide)),Z3208,Z3208⟩⟩,⟨⟨Z1151,(zp true [35,47] [32] 0 1 (by decide)),Z1151,Z1151⟩,⟨Z1873,(R (zp true [21,22,59] [] 0 0 (by decide)) u86 86),Z1873,Z1873⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3489,(zp false [27,33,53] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),(zb 42 1 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u90 Z1344 90),(zp true [11,22,61] [] 0 0 (by decide)),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2202,(zp true [26,35,41] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2879,(zp false [17,18,27] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1475,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1475,Z1475⟩,⟨bk45.2.1.2.2.1,(zp true [35,55,61] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3087,(zp false [18,20,63] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨Z990,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),Z990,Z990⟩,⟨(R u32 (R u16 Z1639 16) 32),(R (zp true [19,22,59] [] 0 0 (by decide)) u84 84),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨bk113.1.2.2.2.2.2,(zp false [24,53] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3276,(zp false [23,24,29] [] 0 0 (by decide)),Z3276,Z3276⟩⟩,⟨⟨Z1169,(zp true [38,59] [32] 0 1 (by decide)),Z1169,Z1169⟩,⟨(R (R Z1939 u69 69) u102 102),(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2762,(zp false [3,27,53] [] 0 0 (by decide)),Z2762,Z2762⟩,⟨Z3524,(zp false [29,33,63] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 26 4 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z1193,(zp true [59,61] [32] 0 1 (by decide)),Z1193,Z1193⟩,⟨Z2035,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),Z2035,Z2035⟩,⟨Z2820,(zp false [3,39,63] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z398 72),(zb 51 2 (by decide)),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1368,(zp true [11,35,41] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨(R (R u107 Z2241 107) u111 111),(zp true [26,55,61] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2952,(zp false [17,23,33] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R u16 Z732 16),(zp true [11,61] [16] 1 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1517,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1517,Z1517⟩,⟨(R (R Z2486 u80 80) u111 111),(zp true [38,55,61] [] 0 0 (by decide)),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨bk109.2.2.1.2.2.2,(zp false [18,33,39] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨Z1010,(zp true [22,61] [32] 0 1 (by decide)),Z1010,Z1010⟩,⟨(R (R Z1780 u66 66) u102 102),(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2647,(zp false [3,6,39] [] 0 0 (by decide)),Z2647,Z2647⟩,⟨Z3317,(zp false [23,30,53] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 33 3 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk1.2.1.1.1.2.1⟩,⟨(R u32 Z1219 32),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2063,(zp true [22,35,41] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2849,(zp false [6,29,51] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R u78 Z492 78),(m.conC 9 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1407,(zp true [11,41,47] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk107.2.1.2.2.2.1,(zp true [28,38,59] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u90 Z2990 90),(zp false [17,29,33] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u32 Z1577 32),(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3185,(zp false [20,27,51] [] 0 0 (by decide)),Z3185,Z3185⟩⟩,⟨⟨Z1099,(zp true [28,47] [32] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1850,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),Z1850,Z1850⟩,⟨(R Z2676 u84 84),(zp false [3,18,20] [] 0 0 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3382,(zp false [24,27,53] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 38 3 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1299,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z1299,Z1299⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [22,55,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2867,(zp false [9,23,29] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 61 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u90 Z1442 90),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk109.1.2.2.1.2,(zp true [35,38,41] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3052,(zp false [17,51,63] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z959,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),Z959,Z959⟩,⟨(R u32 Z1627 32),(R (R (zp true [19,21,26] [] 0 0 (by decide)) u84 84) u86 86),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨(R u127 Z3241 127),(zp false [20,33,53] [] 0 0 (by decide)),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨Z1155,(zp true [35,61] [32] 0 1 (by decide)),Z1155,Z1155⟩,⟨Z1879,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z1879,Z1879⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3496,(zp false [27,51,63] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),(zb 44 1 (by decide)),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u90 Z1348 90),(zp true [11,26,38] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2206,(zp true [26,35,61] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z2883,(zp false [17,18,53] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R Z616 u80 80),(zp true [11,26] [16] 1 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1488,(R (zp true [14,21,61] [] 0 0 (by decide)) u86 86),Z1488,Z1488⟩,⟨bk109.2.2.1.1.2,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3093,(zp false [18,23,51] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨Z994,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),Z994,Z994⟩,⟨(R u32 (R u16 Z1644 16) 32),(R (R (zp true [19,26,37] [] 0 0 (by decide)) u84 84) u102 102),(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨bk49.2.1.2.1.2.1,(zp false [29,33] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨(R u32 Z3280 32),(zp false [23,27,33] [] 0 0 (by decide)),(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩,⟨⟨Z1177,(zp true [41,47] [32] 0 1 (by decide)),Z1177,Z1177⟩,⟨Z1960,(R (zp true [21,35,61] [] 0 0 (by decide)) u86 86),Z1960,Z1960⟩,⟨(R (R Z2783 u86 86) u102 102),(zp false [3,29,39] [] 0 0 (by decide)),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,⟨Z3536,(zp false [29,39,57] [] 0 0 (by decide)),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 29 2 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1197,(zp true [11,14,26] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨(R Z2046 u111 111),(R (zp true [21,59,61] [] 0 0 (by decide)) u86 86),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2828 127),(zp false [6,17,27] [] 0 0 (by decide)),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 53 2 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1382,(zp true [11,35,61] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk43.2.1.2.2.1.1,(zp true [28,35,41] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z2970 u26 26),(zp false [17,23,57] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (zp true [14,21] [16] 1 0 (by decide)) u86 86),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u32 Z1523 32),(zp true [14,28,59] [] 0 0 (by decide)),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨bk49.1.1.1.1.2.1,(zp true [41,47,61] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,23,27] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1064,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),Z1064,Z1064⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u84 84) u102 102),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2651,(zp false [3,9,39] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3324,(zp false [23,33,51] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 35 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1254,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z1254,Z1254⟩,⟨Z2080,(R (zp true [22,37,38] [] 0 0 (by decide)) u102 102),Z2080,Z2080⟩,⟨Z2853,(zp false [6,30,51] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zb 57 3 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1411,(zp true [11,47,55] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.2.1.1.2.2.1,(zp true [28,41,61] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk43.2.2.2.2.1.1,(zp false [17,29,54] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨Z895,(zp true [14,55] [32] 0 1 (by decide)),Z895,Z895⟩,⟨Z1609,(zp true [14,38,61] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3196,(zp false [20,29,30] [] 0 0 (by decide)),Z3196,Z3196⟩⟩,⟨⟨Z1106,(zp true [28,61] [16] 1 0 (by decide)),Z1106,Z1106⟩,⟨Z1857,(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),Z1857,Z1857⟩,⟨(R Z2680 u84 84),(zp false [3,18,39] [] 0 0 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3412,(zp false [24,30,53] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(zb 39 4 (by decide)),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u90 Z1336 90),(zp true [11,22,26] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2155,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),Z2155,Z2155⟩,⟨Z2871,(zp false [9,27,53] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z576 16),(zb 61 3 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1464 u84 84) u96 96),(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨bk109.1.2.1.2.1,(zp true [35,38,61] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3067,(zp false [18,20,23] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z980,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),Z980,Z980⟩,⟨(R u32 (R u16 Z1631 16) 32),(R (R (zp true [19,21,41] [] 0 0 (by decide)) u84 84) u86 86),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨bk113.1.2.2.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨(R u127 Z3255 127),(zp false [20,39,63] [] 0 0 (by decide)),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1161,(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),Z1161,Z1161⟩,⟨Z1885,(R (zp true [21,28,35] [] 0 0 (by decide)) u86 86),Z1885,Z1885⟩,⟨Z2736,(zp false [3,23,53] [] 0 0 (by decide)),Z2736,Z2736⟩,⟨Z3503,(zp false [29,30,39] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z345,(zb 47 1 (by decide)),Z345,Z345⟩,⟨(R u90 Z1352 90),(zp true [11,26,59] [] 0 0 (by decide)),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2887,(zp false [17,20,29] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [11,35] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1494,(zp true [14,22,47] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3099,(zp false [18,27,29] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨Z998,(R (zp true [21,61] [16] 1 0 (by decide)) u86 86),Z998,Z998⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨(R u32 Z3284 32),(zp false [23,27,63] [] 0 0 (by decide)),(R u32 Z3284 32),(R u32 Z3284 32)⟩⟩,⟨⟨Z1181,(zp true [47,55] [16] 1 0 (by decide)),Z1181,Z1181⟩,⟨(R Z1967 u6 6),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2787,(zp false [3,29,57] [] 0 0 (by decide)),Z2787,Z2787⟩,⟨Z3543,(zp false [29,51,57] [] 0 0 (by decide)),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 31 2 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1201,(zp true [11,14,38] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2050,(zp true [22,26,47] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2840,(zp false [6,18,29] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z459,(zb 54 2 (by decide)),Z459,Z459⟩,⟨Z1388,(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),Z1388,Z1388⟩,⟨bk43.2.1.2.2.1.2,(zp true [28,35,61] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u90 Z2976 90),(zp false [17,27,33] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u16 Z784 16),(zp true [14,26] [32] 0 1 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u90 (R u78 Z1551 78) 90),(zp true [14,35,41] [] 0 0 (by decide)),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u49 Z2505 49),(zp true [47,55,61] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3171,(zp false [20,23,39] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z1083,(zp true [26,47] [32] 0 1 (by decide)),Z1083,Z1083⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2659,(zp false [3,17,23] [] 0 0 (by decide)),Z2659,Z2659⟩,⟨Z3333,(zp false [23,39,54] [] 0 0 (by decide)),Z3333,Z3333⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 37 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1278 u26 26),(R (zp true [11,19,61] [] 0 0 (by decide)) u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u72 Z2085 72),(R (zp true [22,37,61] [] 0 0 (by decide)) u102 102),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2857,(zp false [9,17,23] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 59 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u32 Z1419 32),(zp true [11,55,61] [] 0 0 (by decide)),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨bk45.1.2.2.1.2.2,(zp true [28,55,59] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk43.2.2.1.2.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z906,(R (R (zp true [19,21] [16] 1 0 (by decide)) u84 84) u86 86),Z906,Z906⟩,⟨(R u127 Z1613 127),(zp true [14,41,61] [] 0 0 (by decide)),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u113 Z2521 113),(zp false [17,53] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3204,(zp false [20,29,53] [] 0 0 (by decide)),Z3204,Z3204⟩⟩,⟨⟨(R Z1119 u6 6),(zp true [35,38] [32] 0 1 (by decide)),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1863,(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),Z1863,Z1863⟩,⟨bk49.2.2.1.2.1,(zp false [3,20,27] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3460,(zp false [27,29,53] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z320,(zb 41 2 (by decide)),Z320,Z320⟩,⟨(R u90 Z1340 90),(zp true [11,22,41] [] 0 0 (by decide)),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2177,(zp true [26,28,59] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2875,(zp false [9,33,53] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨Z593,(zp true [11,14] [16] 1 0 (by decide)),Z593,Z593⟩,⟨Z1471,(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),Z1471,Z1471⟩,⟨Z2329,(zp true [35,47,55] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3075,(zp false [18,20,33] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R Z984 u84 84),(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u32 (R u16 Z1635 16) 32),(R (R (zp true [19,21,61] [] 0 0 (by decide)) u84 84) u86 86),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨bk113.1.2.2.2.2.1,(zp false [23,27] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨(R u127 (R Z3262 u111 111) 127),(zp false [20,53,54] [] 0 0 (by decide)),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨Z1165,(R (zp true [37,61] [16] 1 0 (by decide)) u102 102),Z1165,Z1165⟩,⟨Z1889,(R (zp true [21,28,55] [] 0 0 (by decide)) u86 86),Z1889,Z1889⟩,⟨Z2749,(zp false [3,24,39] [] 0 0 (by decide)),Z2749,Z2749⟩,⟨Z3517,(zp false [29,33,51] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),(m.conC 10 (by decide)),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨(R u90 Z1356 90),(zp true [11,28,38] [] 0 0 (by decide)),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨bk107.2.1.1.1.1,(zp true [26,41,47] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2891,(zp false [17,20,51] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1506,(zp true [14,26,35] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨Z2435,(R (zp true [37,47,61] [] 0 0 (by decide)) u102 102),Z2435,Z2435⟩,⟨Z3103,(zp false [18,29,30] [] 0 0 (by decide)),Z3103,Z3103⟩⟩,⟨⟨Z1002,(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),Z1002,Z1002⟩,⟨Z1731,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1731,Z1731⟩,⟨bk113.2.1.1.1.2.2,(zp false [29,63] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨(R u127 Z3295 127),(zp false [23,29,51] [] 0 0 (by decide)),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z1185,(zp true [47,59] [32] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2015,(R (zp true [21,38,55] [] 0 0 (by decide)) u86 86),Z2015,Z2015⟩,⟨(R Z2808 u63 63),(zp false [3,30,51] [] 0 0 (by decide)),(R Z2808 u63 63),(R Z2808 u63 63)⟩,⟨Z3553,(zp false [29,53,63] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 26 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1190,(zp true [55,59] [32] 0 1 (by decide)),Z1190,Z1190⟩,⟨Z2022,(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),Z2022,Z2022⟩,⟨Z2817,(zp false [3,39,53] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(zb 48 5 (by decide)),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1361,(zp true [11,28,61] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.1.2.1.2.2.2,(zp true [26,47,59] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,23,27] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zp true [11,55] [16] 1 0 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1514,(zp true [14,26,59] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨(R (R Z2483 u80 80) u111 111),(zp true [38,47,55] [] 0 0 (by decide)),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨(R u127 bk109.2.2.2.1.2.2 127),(zp false [18,29,54] [] 0 0 (by decide)),(R u127 bk109.2.2.2.1.2.2 127),(R u127 bk109.2.2.2.1.2.2 127)⟩⟩,⟨⟨Z1007,(zp true [22,59] [16] 1 0 (by decide)),Z1007,Z1007⟩,⟨Z1755,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1755,Z1755⟩,⟨Z2635,(zp false [53,63] [40] 0 0 (by decide)),Z2635,Z2635⟩,⟨Z3304,(zp false [23,30,33] [] 0 0 (by decide)),Z3304,Z3304⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 33 0 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R u32 Z1212 32),(zp true [11,14,61] [] 0 0 (by decide)),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2057,(zp true [22,28,59] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2846,(zp false [6,23,51] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z486 78),(zb 55 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1397,(zp true [11,38,55] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [28,37,61] [] 0 0 (by decide)) u102 102),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u90 Z2985 90),(zp false [17,27,57] [] 0 0 (by decide)),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [14,37] [16] 1 0 (by decide)) u102 102),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u32 Z1573 32),(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,39] [40] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3182,(zp false [20,24,53] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R Z1094 u69 69),(zp true [28,41] [32] 0 1 (by decide)),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1843,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1843,Z1843⟩,⟨Z2668,(zp false [3,17,51] [] 0 0 (by decide)),Z2668,Z2668⟩,⟨Z3353,(zp false [23,53,57] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 38 0 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u90 Z1286 90),(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2096 u102 102),(zp true [22,47,55] [] 0 0 (by decide)),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2864,(zp false [9,20,23] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 59 5 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u32 Z1431 32),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,39,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z941,(R (R (zp true [19,37] [32] 0 1 (by decide)) u84 84) u102 102),Z941,Z941⟩,⟨(R u127 Z1618 127),(zp true [14,55,61] [] 0 0 (by decide)),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨bk49.1.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3209,(zp false [20,30,63] [] 0 0 (by decide)),Z3209,Z3209⟩⟩,⟨⟨Z1152,(zp true [35,55] [16] 1 0 (by decide)),Z1152,Z1152⟩,⟨Z1875,(R (zp true [21,22,61] [] 0 0 (by decide)) u86 86),Z1875,Z1875⟩,⟨bk113.2.2.1.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3491,(zp false [27,33,63] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),(zb 42 2 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u90 Z1345 90),(zp true [11,26,28] [] 0 0 (by decide)),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2203,(zp true [26,35,47] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2880,(zp false [17,18,29] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1477,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z1477,Z1477⟩,⟨bk45.2.1.2.2.2.1,(zp true [35,59,61] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3089,(zp false [18,23,27] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z991,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),Z991,Z991⟩,⟨(R u32 (R u16 Z1641 16) 32),(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨bk113.1.2.1.2.1,(zp false [27,29] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨(R u32 Z3277 32),(zp false [23,24,30] [] 0 0 (by decide)),(R u32 Z3277 32),(R u32 Z3277 32)⟩⟩,⟨⟨Z1173,(zp true [38,61] [32] 0 1 (by decide)),Z1173,Z1173⟩,⟨Z1944,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1944,Z1944⟩,⟨Z2771,(zp false [3,27,57] [] 0 0 (by decide)),Z2771,Z2771⟩,⟨Z3525,(zp false [29,39,51] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 28 0 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1194,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z1194,Z1194⟩,⟨Z2038,(R (zp true [21,47,61] [] 0 0 (by decide)) u86 86),Z2038,Z2038⟩,⟨(R u127 Z2821 127),(zp false [3,51,53] [] 0 0 (by decide)),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(zb 51 4 (by decide)),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1369,(zp true [11,35,47] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨Z2242,(zp true [26,59,61] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z2958,(zp false [17,23,39] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z750,(zp true [11,61] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1518,(zp true [14,28,41] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk49.1.1.1.1.2.2,(zp true [38,59,61] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R u127 bk109.2.2.2.2.2.2 127),(zp false [18,39,51] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.2.2 127),(R u127 bk109.2.2.2.2.2.2 127)⟩⟩,⟨⟨Z1014,(zp true [26,28] [32] 0 1 (by decide)),Z1014,Z1014⟩,⟨(R Z1781 u66 66),(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2648,(zp false [3,6,54] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3318,(zp false [23,30,54] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1224 u8 8),(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2066,(zp true [22,35,47] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2850,(zp false [6,29,53] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zb 55 4 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1408,(zp true [11,41,55] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.2.1.2.2.2.2,(zp true [28,41,47] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u90 Z2991 90),(zp false [17,29,39] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,47] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u32 Z1578 32),(R (zp true [14,37,61] [] 0 0 (by decide)) u102 102),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk113.1.1.2.1.1,(zp false [6,29] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3186,(zp false [20,27,53] [] 0 0 (by decide)),Z3186,Z3186⟩⟩,⟨⟨Z1100,(zp true [28,47] [32] 0 1 (by decide)),Z1100,Z1100⟩,⟨Z1851,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1851,Z1851⟩,⟨(R Z2677 u84 84),(zp false [3,18,23] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3385,(zp false [24,29,51] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(zb 38 4 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1306,(R (zp true [11,21,55] [] 0 0 (by decide)) u86 86),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [22,55,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2868,(zp false [9,23,30] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨Z559,(zb 61 1 (by decide)),Z559,Z559⟩,⟨(R u90 Z1443 90),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk109.1.2.1.2.2.2,(zp true [35,38,47] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3054,(zp false [17,53,54] [] 0 0 (by decide)),Z3054,Z3054⟩⟩,⟨⟨Z960,(R (zp true [19,47] [32] 0 0 (by decide)) u84 84),Z960,Z960⟩,⟨(R u32 (R u16 Z1628 16) 32),(R (R (zp true [19,21,35] [] 0 0 (by decide)) u84 84) u86 86),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨bk49.1.2.2.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨(R u127 Z3244 127),(zp false [20,33,63] [] 0 0 (by decide)),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z1158,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z1158,Z1158⟩,⟨Z1882,(R (zp true [21,26,55] [] 0 0 (by decide)) u86 86),Z1882,Z1882⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,23,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3498,(zp false [27,53,57] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),(zb 44 4 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u90 Z1349 90),(zp true [11,26,41] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk43.2.1.1.1.1,(R (zp true [26,37,38] [] 0 0 (by decide)) u102 102),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2884,(zp false [17,18,63] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R Z617 u80 80),(zp true [11,26] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1489,(zp true [14,22,26] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp true [37,38,61] [] 0 0 (by decide)) u102 102),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3096,(zp false [18,23,53] [] 0 0 (by decide)),Z3096,Z3096⟩⟩,⟨⟨Z995,(R (zp true [21,55] [32] 0 1 (by decide)) u86 86),Z995,Z995⟩,⟨(R u32 (R u16 Z1645 16) 32),(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,39] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3281,(zp false [23,27,39] [] 0 0 (by decide)),Z3281,Z3281⟩⟩,⟨⟨Z1178,(zp true [41,55] [32] 0 1 (by decide)),Z1178,Z1178⟩,⟨Z1964,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u86 86) u102 102),Z1964,Z1964⟩,⟨(R (R Z2784 u86 86) u102 102),(zp false [3,29,51] [] 0 0 (by decide)),(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩,⟨Z3539,(zp false [29,39,63] [] 0 0 (by decide)),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(m.conC 5 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1198,(zp true [11,14,28] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨(R Z2047 u111 111),(zp true [22,26,28] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 Z2831 127),(zp false [6,17,29] [] 0 0 (by decide)),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 53 5 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1383,(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),Z1383,Z1383⟩,⟨bk43.2.1.2.1.1,(zp true [28,35,47] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z2971 u26 26),(zp false [17,23,63] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1528,(zp true [14,28,61] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk49.1.1.2.1.2.1,(zp true [41,55,61] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [20,23,29] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1065,(zp true [26,38] [32] 0 1 (by decide)),Z1065,Z1065⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u84 84) u102 102),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2652,(zp false [3,9,53] [] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3326,(zp false [23,33,53] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 35 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1266,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z1266,Z1266⟩,⟨(R u72 Z2082 72),(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2854,(zp false [6,33,54] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨Z512,(zb 57 4 (by decide)),Z512,Z512⟩,⟨Z1412,(zp true [11,47,59] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.2.1.1.1,(zp true [28,47,55] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk43.2.2.2.1.2.2,(zp false [17,29,63] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨Z896,(zp true [14,59] [32] 0 1 (by decide)),Z896,Z896⟩,⟨Z1610,(zp true [14,41,47] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,27] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3198,(zp false [20,29,33] [] 0 0 (by decide)),Z3198,Z3198⟩⟩,⟨⟨Z1108,(zp true [28,61] [32] 0 1 (by decide)),Z1108,Z1108⟩,⟨Z1858,(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),Z1858,Z1858⟩,⟨Z2681,(zp false [3,18,51] [] 0 0 (by decide)),Z2681,Z2681⟩,⟨Z3413,(zp false [24,51,63] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(zb 39 5 (by decide)),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R u90 Z1337 90),(zp true [11,22,28] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2174,(zp true [26,28,41] [] 0 0 (by decide)),Z2174,Z2174⟩,⟨Z2872,(zp false [9,29,51] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z577 16),(zb 61 4 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1466,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z1466,Z1466⟩,⟨bk109.1.2.1.1.2,(zp true [35,41,47] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3070,(zp false [18,20,27] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z981,(R (zp true [19,59] [16] 1 0 (by decide)) u84 84),Z981,Z981⟩,⟨(R u32 Z1632 32),(R (R (zp true [19,21,47] [] 0 0 (by decide)) u84 84) u86 86),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨(R u127 (R Z3258 u111 111) 127),(zp false [20,51,53] [] 0 0 (by decide)),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨Z1162,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z1162,Z1162⟩,⟨Z1886,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u102 102),Z1886,Z1886⟩,⟨Z2738,(zp false [3,23,57] [] 0 0 (by decide)),Z2738,Z2738⟩,⟨Z3505,(zp false [29,30,53] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z346,(zb 47 2 (by decide)),Z346,Z346⟩,⟨(R u90 Z1353 90),(zp true [11,26,61] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2225 43),(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2888,(zp false [17,20,30] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [11,37] [16] 0 0 (by decide)) u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1497,(zp true [14,22,59] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp true [37,41,61] [] 0 0 (by decide)) u102 102),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3100,(zp false [18,27,39] [] 0 0 (by decide)),Z3100,Z3100⟩⟩,⟨⟨Z999,(R (zp true [21,61] [32] 0 1 (by decide)) u86 86),Z999,Z999⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.2.1,(zp false [29,53] [46] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨(R u127 Z3291 127),(zp false [23,29,30] [] 0 0 (by decide)),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z1182,(zp true [47,55] [32] 0 0 (by decide)),Z1182,Z1182⟩,⟨(R Z1969 u6 6),(R (R (zp true [21,37,61] [] 0 0 (by decide)) u86 86) u102 102),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2797,(zp false [3,29,63] [] 0 0 (by decide)),Z2797,Z2797⟩,⟨Z3545,(zp false [29,51,63] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(zb 31 3 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1202,(zp true [11,14,41] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z2051,(zp true [22,26,59] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2841,(zp false [6,20,29] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(m.conC 3 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1391,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z1391,Z1391⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z2978,(zp false [17,27,39] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(zp true [14,28] [16] 1 0 (by decide)),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u90 Z1552 90),(zp true [14,35,47] [] 0 0 (by decide)),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨bk113.1.1.1.2.1,(zp true [47,59,61] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3176,(zp false [20,23,51] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(zp true [26,55] [16] 1 0 (by decide)),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2660,(zp false [3,17,27] [] 0 0 (by decide)),Z2660,Z2660⟩,⟨Z3337,(zp false [23,51,53] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,(zb 37 1 (by decide)),Z139,Z139⟩,⟨(R Z1279 u26 26),(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2092,(zp true [22,38,47] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2858,(zp false [9,17,27] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 59 2 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u32 Z1420 32),(zp true [11,59,61] [] 0 0 (by decide)),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨bk45.1.2.1.2.2.1,(zp true [28,59,61] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u127 bk107.2.2.2.2.1.2 127),(zp false [17,33,51] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.1.2 127),(R u127 bk107.2.2.2.2.1.2 127)⟩⟩,⟨⟨(R Z907 u26 26),(R (R (zp true [19,21] [32] 0 1 (by decide)) u84 84) u86 86),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u127 Z1614 127),(zp true [14,47,55] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2522,(zp false [17,63] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3205,(zp false [20,29,54] [] 0 0 (by decide)),Z3205,Z3205⟩⟩,⟨⟨(R Z1121 u6 6),(zp true [35,41] [16] 1 0 (by decide)),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1864,(R (zp true [21,22,41] [] 0 0 (by decide)) u86 86),Z1864,Z1864⟩,⟨bk49.2.1.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,⟨Z3464,(zp false [27,29,57] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(zb 41 3 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u90 Z1341 90),(zp true [11,22,47] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2178,(zp true [26,28,61] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2876,(zp false [9,51,63] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨Z599,(zp true [11,14] [32] 0 1 (by decide)),Z599,Z599⟩,⟨Z1472,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1472,Z1472⟩,⟨bk45.2.2.1.1.2.1,(zp true [35,47,59] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3077,(zp false [18,20,39] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R Z985 u84 84),(R (zp true [21,35] [16] 1 0 (by decide)) u86 86),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u32 Z1636 32),(R (R (zp true [19,22,37] [] 0 0 (by decide)) u84 84) u102 102),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨bk113.1.2.2.2.1,(zp false [23,29] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨(R u127 (R Z3263 u111 111) 127),(zp false [20,53,57] [] 0 0 (by decide)),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z1166,(R (zp true [37,61] [32] 0 1 (by decide)) u102 102),Z1166,Z1166⟩,⟨Z1890,(R (zp true [21,28,59] [] 0 0 (by decide)) u86 86),Z1890,Z1890⟩,⟨Z2750,(zp false [3,27,29] [] 0 0 (by decide)),Z2750,Z2750⟩,⟨Z3519,(zp false [29,33,53] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(zb 47 5 (by decide)),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R u90 Z1357 90),(zp true [11,28,41] [] 0 0 (by decide)),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨bk107.1.2.2.2.1.1,(zp true [26,41,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2892,(zp false [17,20,53] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [11,38] [32] 0 1 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1507,(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),Z1507,Z1507⟩,⟨(R u16 Z2455 16),(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3104,(zp false [18,29,33] [] 0 0 (by decide)),Z3104,Z3104⟩⟩,⟨⟨Z1003,(zp true [22,41] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1742,(R (zp true [19,28,55] [] 0 0 (by decide)) u84 84),Z1742,Z1742⟩,⟨bk113.2.1.1.2.2.2,(zp false [39,53] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨(R u127 Z3296 127),(zp false [23,29,53] [] 0 0 (by decide)),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z1186,(zp true [47,59] [32] 0 1 (by decide)),Z1186,Z1186⟩,⟨Z2017,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),Z2017,Z2017⟩,⟨(R Z2809 u63 63),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2809 u63 63),(R Z2809 u63 63)⟩,⟨Z3555,(zp false [29,54,63] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
