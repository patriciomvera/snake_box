import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s24392 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 197939) (lf 3589) (lf 3589)) (node (lf 8104385361822854) (lf 23129511976) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17062723119) (lf 5991120222297100) (lf 17062723119) (lf 17062723119)) (lf 117443)) (node (node (lf 27022140041) (lf 197987) (lf 27022140041) (lf 27022140041)) (node (lf 31855037069) (lf 50393152) (lf 31855037069) (lf 31855037069)) (node (lf 20746823) (lf 9023985899595790) (lf 20746823) (lf 20746823)) (lf 66444011)) (node (node (lf 74257) (lf 55674452) (lf 74257) (lf 74257)) (node (lf 46489233) (lf 7259960945171500) (lf 46489233) (lf 46489233)) (lf 6020685853350202382) (lf 17350255036596)) (node (node (lf 9857674860046344) (lf 7259819748120592) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 64843443) (lf 16786641692174) (lf 64843443) (lf 64843443)) (lf 126663) (lf 17346916929))) (node (node (node (lf 75399) (lf 203071) (lf 75399) (lf 75399)) (node (lf 46486183) (lf 26888671276) (lf 46486183) (lf 46486183)) (node (lf 25954186911) (lf 8314800625960972) (lf 25954186911) (lf 25954186911)) (lf 30722629)) (node (node (lf 53288587) (lf 203119) (lf 53288587) (lf 53288587)) (node (lf 14910510607) (lf 33876932686) (lf 14910510607) (lf 14910510607)) (node (lf 14114132489) (lf 7330053738222628) (lf 14114132489) (lf 14114132489)) (lf 62758575)) (node (node (lf 19499129481) (lf 14041901471788) (lf 19499129481) (lf 19499129481)) (node (lf 5516420955310679586) (lf 8951009841290284) (lf 5516420955310679586) (lf 5516420955310679586)) (lf 23100635779088) (lf 6777925770117435480)) (node (node (lf 5155429569463331854) (lf 8950868644239376) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 50680473) (lf 9016838268655624) (lf 50680473) (lf 50680473)) (lf 56988313) (lf 206083))) (node (node (node (lf 37032581) (lf 214345) (lf 37032581) (lf 37032581)) (node (lf 6556273527833738) (lf 34136980526) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 34275679903) (lf 8388193027661836) (lf 34275679903) (lf 34275679903)) (lf 27577895)) (node (node (lf 27560059533) (lf 212349) (lf 27560059533) (lf 27560059533)) (node (lf 25681548967) (lf 11840987879454) (lf 25681548967) (lf 25681548967)) (node (lf 61709003) (lf 8174891259944998) (lf 61709003) (lf 61709003)) (lf 67478193)) (node (node (lf 47003283) (lf 8947295231422480) (lf 47003283) (lf 47003283)) (node (lf 8527424342803602) (lf 8879679292342318) (lf 8527424342803602) (lf 8527424342803602)) (lf 43603) (lf 129661)) (node (node (lf 85667) (lf 6062590089247768) (lf 85667) (lf 85667)) (node (lf 49112747) (lf 8174062599686152) (lf 49112747) (lf 49112747)) (lf 17209452237978) (lf 214297))) (node (node (node (lf 43851399) (lf 211285) (lf 43851399) (lf 43851399)) (node (lf 10558616212359180) (lf 28501911606) (lf 10558616212359180) (lf 10558616212359180)) (node (lf 35395) (lf 8315213211259918) (lf 35395) (lf 35395)) (lf 28628523)) (node (node (lf 21378702983) (lf 11841667356696) (lf 21378702983) (lf 21378702983)) (node (lf 6589012497) (lf 8881051534403614) (lf 6589012497) (lf 6589012497)) (node (lf 31867640517) (lf 8600952555753514) (lf 31867640517) (lf 31867640517)) (lf 125557)) (node (node (lf 14592728181380) (lf 6062589015505936) (lf 14592728181380) (lf 14592728181380)) (node (lf 125621) (lf 8950600208781376) (lf 125621) (lf 125621)) (lf 8600134121530516) (lf 6886012574028586078)) (node (node (lf 30781295237) (lf 8950869717981208) (lf 30781295237) (lf 30781295237)) (node (lf 66415277) (lf 9019312169836552) (lf 66415277) (lf 66415277)) (lf 57782480) (lf 197927)))) (node (node (node (node (lf 5639) (lf 207155) (lf 5639) (lf 5639)) (node (lf 6587436581) (lf 26887622696) (lf 6587436581) (lf 6587436581)) (node (lf 17062196791) (lf 8313288797461516) (lf 17062196791) (lf 17062196791)) (lf 124651)) (node (node (lf 7048439726935172) (lf 207203) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 6589011495) (lf 27701320776) (lf 6589011495) (lf 6589011495)) (node (lf 54366919) (lf 8598475701782548) (lf 54366919) (lf 54366919)) (lf 66443981)) (node (node (lf 10876100109) (lf 99960) (lf 10876100109) (lf 10876100109)) (node (lf 50684585) (lf 7049267027929132) (lf 50684585) (lf 50684585)) (lf 16383207118022) (lf 17350251358388)) (node (node (lf 79387) (lf 6345163505949712) (lf 79387) (lf 79387)) (node (lf 64843431) (lf 16383598451748) (lf 64843431) (lf 64843431)) (lf 111193) (lf 131839))) (node (node (node (lf 99979) (lf 213313) (lf 99979) (lf 99979)) (node (lf 61166245) (lf 45150252) (lf 61166245) (lf 61166245)) (node (lf 25954180767) (lf 6696731814679564) (lf 25954180767) (lf 25954180767)) (lf 64344805)) (node (node (lf 72205) (lf 199029) (lf 72205) (lf 72205)) (node (lf 14914706959) (lf 34146942036) (lf 14914706959) (lf 14914706959)) (node (lf 5912387943877871624) (lf 8174890991509540) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 62773969)) (node (node (lf 28097979021) (lf 14594751899712) (lf 28097979021) (lf 28097979021)) (node (lf 25146780339) (lf 17340426154028) (lf 25146780339) (lf 25146780339)) (lf 54894281) (lf 13238136269754456)) (node (node (lf 25543126158) (lf 23393754136) (lf 25543126158) (lf 25543126158)) (node (lf 25817600152) (lf 6694807132445704) (lf 25817600152) (lf 25817600152)) (lf 42571) (lf 206089))) (node (node (node (lf 39131781) (lf 216397) (lf 39131781) (lf 39131781)) (node (lf 8245948290253962) (lf 26890768436) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 8950050333482142) (lf 8595176361568270) (lf 8950050333482142) (lf 8950050333482142)) (lf 62770855)) (node (node (lf 14041896524426) (lf 221565) (lf 14041896524426) (lf 14041896524426)) (node (lf 32128196267) (lf 6767377853209630) (lf 32128196267) (lf 32128196267)) (node (lf 14649955909) (lf 8176265649489958) (lf 14649955909) (lf 14649955909)) (lf 17624191836336)) (node (node (lf 11422413333) (lf 23391656976) (lf 11422413333) (lf 11422413333)) (node (lf 15717393941) (lf 7472305203609652) (lf 15717393941) (lf 15717393941)) (lf 108179) (lf 13378874296035420)) (node (node (lf 7125357093) (lf 6766964731039768) (lf 7125357093) (lf 7125357093)) (node (lf 65894059) (lf 6696456399899656) (lf 65894059) (lf 65894059)) (lf 32815693) (lf 213279))) (node (node (node (lf 70153) (lf 218453) (lf 70153) (lf 70153)) (node (lf 31856089771) (lf 25818595386) (lf 31856089771) (lf 31856089771)) (node (lf 100933) (lf 8316587600804878) (lf 100933) (lf 100933)) (lf 62772939)) (node (node (lf 27824824975) (lf 51204136) (lf 27824824975) (lf 27824824975)) (node (lf 8737020457) (lf 6345166727175208) (lf 8737020457) (lf 8737020457)) (node (lf 8318658068976836) (lf 9023990462998576) (lf 8318658068976836) (lf 8318658068976836)) (lf 16808995381)) (node (node (lf 40185491) (lf 10877036149776) (lf 40185491) (lf 40185491)) (node (lf 47532693) (lf 8880643780942912) (lf 47532693) (lf 47532693)) (lf 45639) (lf 6885977045520137278)) (node (node (lf 8033879178167428) (lf 23395327006) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 33873294508) (lf 7331836686534664) (lf 33873294508) (lf 33873294508)) (lf 52837) (lf 208167)))) (node (node (node (node (lf 34315) (lf 210231) (lf 34315) (lf 34315)) (node (lf 14105727527) (lf 44101672) (lf 14105727527) (lf 14105727527)) (node (lf 8470158879) (lf 6906326220285964) (lf 8470158879) (lf 8470158879)) (lf 117349)) (node (node (lf 3938827) (lf 209257) (lf 3938827) (lf 3938827)) (node (lf 8468586023) (lf 34143796296) (lf 8468586023) (lf 8468586023)) (node (lf 14112034373) (lf 9023986704902164) (lf 14112034373) (lf 14112034373)) (lf 122479)) (node (node (lf 21242383) (lf 66160252) (lf 21242383) (lf 21242383)) (node (lf 91699) (lf 8878854390179884) (lf 91699) (lf 91699)) (lf 107089) (lf 33353271)) (node (node (lf 41760395) (lf 7050087903559696) (lf 41760395) (lf 41760395)) (node (lf 48065193) (lf 17620136928848) (lf 48065193) (lf 48065193)) (lf 31765065) (lf 67500737))) (node (node (node (lf 68101) (lf 222127) (lf 68101) (lf 68101)) (node (lf 87595) (lf 25010140206) (lf 87595) (lf 87595)) (node (lf 25684700831) (lf 8385581687526412) (lf 25684700831) (lf 25684700831)) (lf 62245573)) (node (node (lf 4830535838627795972) (lf 213369) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 23802500751) (lf 6344753068134430) (lf 23802500751) (lf 23802500751)) (node (lf 8177645701663940) (lf 8177090014781476) (lf 8177645701663940) (lf 8177645701663940)) (lf 67493553)) (node (node (lf 14317311564940) (lf 17344202864712) (lf 14317311564940) (lf 14317311564940)) (node (lf 32664021683) (lf 7471479764576302) (lf 32664021683) (lf 32664021683)) (lf 54893257) (lf 33355371)) (node (node (lf 17055249) (lf 25809682456) (lf 17055249) (lf 17055249)) (node (lf 11052161375425562) (lf 5780425768183816) (lf 11052161375425562) (lf 11052161375425562)) (lf 6237280849675981850) (lf 208141))) (node (node (node (lf 51718789) (lf 215375) (lf 51718789) (lf 51718789)) (node (lf 14642600491) (lf 47247412) (lf 14642600491) (lf 14642600491)) (node (lf 33849919) (lf 7329638468569102) (lf 33849919) (lf 33849919)) (lf 16267907625)) (node (node (lf 6316368399) (lf 215423) (lf 6316368399) (lf 6316368399)) (node (lf 32123997839) (lf 7471477617092638) (lf 32123997839) (lf 32123997839)) (node (lf 5984586550283113540) (lf 6697148158074922) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 30729779)) (node (node (lf 28635900563) (lf 25807585296) (lf 28635900563) (lf 28635900563)) (node (lf 21181182003220) (lf 8951423231895604) (lf 21181182003220) (lf 21181182003220)) (lf 6128138514200037396) (lf 66451181)) (node (node (lf 5263726381306497570) (lf 7259820821862424) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 50689709) (lf 6204150064894984) (lf 50689709) (lf 50689709)) (lf 66435797) (lf 220447))) (node (node (node (lf 9808654857) (lf 214359) (lf 9808654857) (lf 9808654857)) (node (lf 45438605) (lf 28502960186) (lf 45438605) (lf 45438605)) (node (lf 5840189336935760900) (lf 8176262428264462) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 121453)) (node (node (lf 23529856647) (lf 51211318) (lf 23529856647) (lf 23529856647)) (node (lf 5478632320136138768) (lf 7190828614189096) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 8318658068973708) (lf 9023993147353156) (lf 8318658068973708) (lf 8318658068973708)) (lf 16807930421)) (node (node (lf 41758355) (lf 7048438636105744) (lf 41758355) (lf 41758355)) (node (lf 8470160935) (lf 17480549986368) (lf 8470160935) (lf 8470160935)) (lf 36375) (lf 17626477227198)) (node (node (lf 5298136284355380230) (lf 25811255326) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740697655) (lf 8599298724896776) (lf 8740697655) (lf 8740697655)) (lf 54887) (lf 204075)))) (node (node (node (node (lf 71301) (lf 212283) (lf 71301) (lf 71301)) (node (lf 14103628297) (lf 24204306476) (lf 14103628297) (lf 14103628297)) (node (lf 5730834862954798110) (lf 6203738284902412) (lf 5730834862954798110) (lf 5730834862954798110)) (lf 27576869)) (node (node (lf 40704651) (lf 207213) (lf 40704651) (lf 40704651)) (node (lf 6319525391) (lf 33876408396) (lf 6319525391) (lf 6319525391)) (node (lf 14114132549) (lf 8174203796737060) (lf 14114132549) (lf 14114132549)) (lf 66969323)) (node (node (lf 21242381) (lf 13216704909347) (lf 21242381) (lf 21242381)) (node (lf 15450532403) (lf 14041890199596) (lf 15450532403) (lf 15450532403)) (lf 10891858449) (lf 66973367)) (node (node (lf 12803069781130) (lf 8879675265810448) (lf 12803069781130) (lf 12803069781130)) (node (lf 48059033) (lf 6905775927597064) (lf 48059033) (lf 48059033)) (lf 56994505) (lf 201607))) (node (node (node (lf 9705989) (lf 206149) (lf 9705989) (lf 9705989)) (node (lf 5372023466279846922) (lf 27694505006) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 34275686047) (lf 7331837223405580) (lf 34275686047) (lf 34275686047)) (lf 60132005)) (node (node (lf 23257750155) (lf 221561) (lf 23257750155) (lf 23257750155)) (node (lf 32124526247) (lf 7048715393062942) (lf 32124526247) (lf 32124526247)) (node (lf 8177645701662856) (lf 8389845516341284) (lf 8177645701662856) (lf 8177645701662856)) (lf 67492561)) (node (node (lf 13380115) (lf 20438855696) (lf 13380115) (lf 13380115)) (node (lf 6556824359486610) (lf 7050091930091566) (lf 6556824359486610) (lf 6556824359486610)) (lf 107209) (lf 66451131)) (node (node (lf 20003) (lf 28494047256) (lf 20003) (lf 20003)) (node (lf 50165427) (lf 9017388024473608) (lf 50165427) (lf 50165427)) (lf 113307) (lf 198933))) (node (node (node (lf 10228231) (lf 201041) (lf 10228231) (lf 10228231)) (node (lf 6588484109) (lf 25817546806) (lf 6588484109) (lf 6588484109)) (node (lf 50691761) (lf 7329775907523598) (lf 50691761) (lf 50691761)) (lf 61182633)) (node (node (lf 4865508142411944966) (lf 51191824) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8386960926002318) (lf 7261196016713758) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 31863445189) (lf 8177090820087850) (lf 31863445189) (lf 31863445189)) (lf 65924851)) (node (node (lf 28635900549) (lf 28491950096) (lf 28635900549) (lf 28635900549)) (node (lf 64318131) (lf 17479744679994) (lf 64318131) (lf 64318131)) (lf 32941386389) (lf 66443997)) (node (node (lf 24338846373) (lf 8948670694709272) (lf 24338846373) (lf 24338846373)) (node (lf 66418349) (lf 6697143594672136) (lf 66418349) (lf 66418349)) (lf 48671) (lf 202021))) (node (node (node (lf 20573393541) (lf 210267) (lf 20573393541) (lf 20573393541)) (node (lf 46488205) (lf 26893914176) (lf 46488205) (lf 46488205)) (node (lf 8036082504795268) (lf 8599299530203150) (lf 8036082504795268) (lf 8036082504795268)) (lf 12815647313021004)) (node (node (lf 7258857692533894) (lf 52528712) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 23802501777) (lf 8879678487035944) (lf 23802501777) (lf 23802501777)) (node (lf 6020685853485732934) (lf 8390129521055848) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 34021435061)) (node (node (lf 78361) (lf 6345026066995216) (lf 78361) (lf 78361)) (node (lf 10915272581729302) (lf 14311929716744) (lf 10915272581729302) (lf 10915272581729302)) (lf 126681) (lf 131713)) (node (node (lf 5299825684776764422) (lf 28495620126) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740695599) (lf 8390116636153864) (lf 8740695599) (lf 8740695599)) (lf 6381115388755739682) (lf 216367))))) (node (node (node (node (node (lf 5637) (lf 199987) (lf 5637) (lf 5637)) (node (lf 8104935117636742) (lf 23397948456) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17062723103) (lf 6202226456402956) (lf 17062723103) (lf 17062723103)) (lf 120551)) (node (node (lf 5921439234722948) (lf 200035) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 62216845) (lf 33873262656) (lf 62216845) (lf 62216845)) (node (lf 27038279) (lf 8597101312237588) (lf 27038279) (lf 27038279)) (lf 62248621)) (node (node (lf 2285640201) (lf 61475) (lf 2285640201) (lf 2285640201)) (node (lf 46488233) (lf 8948810818018348) (lf 46488233) (lf 46488233)) (lf 28105870991) (lf 17350255028404)) (node (node (lf 40185493) (lf 11839108831248) (lf 40185493) (lf 40185493)) (node (lf 50163367) (lf 16787447004692) (lf 50163367) (lf 50163367)) (lf 102039) (lf 67501821))) (node (node (node (lf 99975) (lf 208191) (lf 99975) (lf 99975)) (node (lf 31319216807) (lf 27425544236) (lf 31319216807) (lf 31319216807)) (node (lf 34276212411) (lf 8385169370662924) (lf 34276212411) (lf 34276212411)) (lf 30722597)) (node (node (lf 44906123) (lf 205711) (lf 44906123) (lf 44906123)) (node (lf 8468057615) (lf 34145369166) (lf 8468057615) (lf 8468057615)) (node (lf 5912387943877872708) (lf 8315216164049956) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 34288279215)) (node (node (lf 23794622093) (lf 14594747181102) (lf 23794622093) (lf 23794622093)) (node (lf 5516420680164066322) (lf 14591646017580) (lf 5516420680164066322) (lf 5516420680164066322)) (lf 54894285) (lf 13238136269760616)) (node (node (lf 21381065870) (lf 21246262296) (lf 21381065870) (lf 21381065870)) (node (lf 25817606312) (lf 5780013451320328) (lf 25817606312) (lf 25817606312)) (lf 48733) (lf 207763))) (node (node (node (lf 39129733) (lf 216393) (lf 39129733) (lf 39129733)) (node (lf 8245948290520738) (lf 24474840116) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 6768549873409182) (lf 8389842295115788) (lf 6768549873409182) (lf 6768549873409182)) (lf 29150759)) (node (node (lf 11839114384516) (lf 213919) (lf 11839114384516) (lf 11839114384516)) (node (lf 23533014671) (lf 8878302755313694) (lf 23533014671) (lf 23533014671)) (node (lf 54367883) (lf 8175853332626470) (lf 54367883) (lf 54367883)) (lf 17624191848656)) (node (node (lf 7400970914441363) (lf 21244165136) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 92725) (lf 8950048037044270) (lf 92725) (lf 92725)) (lf 109267) (lf 17346914925)) (node (node (lf 87715) (lf 6132958833949720) (lf 87715) (lf 87715)) (node (lf 49112731) (lf 8385168833792008) (lf 49112731) (lf 49112731)) (lf 113245) (lf 217369))) (node (node (node (lf 52240007) (lf 212309) (lf 52240007) (lf 52240007)) (node (lf 23801976485) (lf 47771702) (lf 23801976485) (lf 23801976485)) (node (lf 101059) (lf 8385581955961870) (lf 101059) (lf 101059)) (lf 29152811)) (node (node (lf 23526186631) (lf 13423423281176) (lf 23526186631) (lf 23526186631)) (node (lf 8737021481) (lf 17338547105822) (lf 8737021481) (lf 8737021481)) (node (lf 29715958413) (lf 8390121199556650) (lf 29715958413) (lf 29715958413)) (lf 16808995443)) (node (node (lf 8139287) (lf 6766276462525456) (lf 8139287) (lf 8139287)) (node (lf 47532693) (lf 7262025213843520) (lf 47532693) (lf 47532693)) (lf 8599858840176788) (lf 6886012574028577854)) (node (node (lf 30783392389) (lf 8951419473799192) (lf 30783392389) (lf 30783392389)) (node (lf 25818654892) (lf 7330599735944200) (lf 25818654892) (lf 25818654892)) (lf 67221720) (lf 200999)))) (node (node (node (node (lf 9735) (lf 212277) (lf 9735) (lf 9735)) (node (lf 5513169417) (lf 27424495656) (lf 5513169417) (lf 5513169417)) (node (lf 8471207455) (lf 8383657542163468) (lf 8471207455) (lf 8471207455)) (lf 120483)) (node (node (lf 7048439728771718) (lf 209251) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8468586027) (lf 28506630216) (lf 8468586027) (lf 8468586027)) (node (lf 52792967) (lf 8599300335509524) (lf 52792967) (lf 52792967)) (lf 62233261)) (node (node (lf 4464137) (lf 66123811) (lf 4464137) (lf 4464137)) (node (lf 46486161) (lf 7190004517333036) (lf 46486161) (lf 46486161)) (lf 14321487285390) (lf 126583)) (node (node (lf 15482395) (lf 6767375974161424) (lf 15482395) (lf 15482395)) (node (lf 25683650215) (lf 16791205094960) (lf 25683650215) (lf 25683650215)) (lf 23374409) (lf 67501761))) (node (node (node (lf 83603) (lf 215361) (lf 83603) (lf 83603)) (node (lf 61170345) (lf 33868019756) (lf 61170345) (lf 61170345)) (node (lf 34276212399) (lf 7330050516997132) (lf 34276212399) (lf 34276212399)) (lf 61196997)) (node (node (lf 10346570253) (lf 205173) (lf 10346570253) (lf 10346570253)) (node (lf 5444222897855681574) (lf 66123896) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 31325523653) (lf 8315628480913444) (lf 31325523653) (lf 31325523653)) (lf 62773937)) (node (node (lf 12114126772360) (lf 17343530989632) (lf 12114126772360) (lf 12114126772360)) (node (lf 24609384083) (lf 17477865631788) (lf 24609384083) (lf 24609384083)) (lf 107215) (lf 13238136269230168)) (node (node (lf 13078081645710) (lf 24199063576) (lf 13078081645710) (lf 13078081645710)) (node (lf 25817075864) (lf 7328125834763272) (lf 25817075864) (lf 25817075864)) (lf 63059) (lf 198925))) (node (node (node (lf 43326085) (lf 218445) (lf 43326085) (lf 43326085)) (node (lf 88621) (lf 27427641396) (lf 88621) (lf 88621)) (node (lf 98881) (lf 5851894829828110) (lf 98881) (lf 98881)) (lf 64868007)) (node (node (lf 14041895736452) (lf 210303) (lf 14041895736452) (lf 14041895736452)) (node (lf 32123999887) (lf 7048852832017438) (lf 32123999887) (lf 32123999887)) (node (lf 14651005509) (lf 8177090283216934) (lf 14651005509) (lf 14651005509)) (lf 17624190787760)) (node (node (lf 9716666117399556) (lf 24196966416) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 15717386773) (lf 13218330214452) (lf 15717386773) (lf 15717386773)) (lf 109141) (lf 13378874296031324)) (node (node (lf 13569905189) (lf 6345027140737048) (lf 13569905189) (lf 13569905189)) (node (lf 25684698795) (lf 7329775102217224) (lf 25684698795) (lf 25684698795)) (lf 113365) (lf 215327))) (node (node (node (lf 5509489161) (lf 221525) (lf 5509489161) (lf 5509489161)) (node (lf 45438629) (lf 26892341306) (lf 45438629) (lf 45438629)) (node (lf 11428729413) (lf 8598062579612686) (lf 11428729413) (lf 11428729413)) (lf 62772907)) (node (node (lf 27829019279) (lf 51207214) (lf 27829019279) (lf 27829019279)) (node (lf 6588486161) (lf 6767379195386920) (lf 6588486161) (lf 6588486161)) (node (lf 7754883078391948) (lf 8389847395389490) (lf 7754883078391948) (lf 7754883078391948)) (lf 16271067733)) (node (node (lf 41759383) (lf 6063276210278416) (lf 41759383) (lf 41759383)) (node (lf 64318117) (lf 14594330372160) (lf 64318117) (lf 64318117)) (lf 61017) (lf 34560925375)) (node (node (lf 8034428933981316) (lf 24200636446) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 33871718572) (lf 8177086256685064) (lf 33871718572) (lf 33871718572)) (lf 54885) (lf 197931)))) (node (node (node (node (lf 34323) (lf 213303) (lf 34323) (lf 34323)) (node (lf 14103629321) (lf 33866971176) (lf 14103629321) (lf 14103629321)) (node (lf 17062194735) (lf 8313701114325004) (lf 17062194735) (lf 17062194735)) (lf 28627557)) (node (node (lf 11278859) (lf 199021) (lf 11278859) (lf 11278859)) (node (lf 6589009423) (lf 27702369356) (lf 6589009423) (lf 6589009423)) (node (lf 9816541705) (lf 5992772710976548) (lf 9816541705) (lf 9816541705)) (lf 17074789935)) (node (node (lf 4463113) (lf 66668158) (lf 4463113) (lf 4463113)) (node (lf 7933291059) (lf 8949223134881836) (lf 7933291059) (lf 7933291059)) (lf 10892384841) (lf 66973427)) (node (node (lf 49102491) (lf 7190825392963600) (lf 49102491) (lf 49102491)) (node (lf 48065177) (lf 5005819820644360) (lf 48065177) (lf 48065177)) (lf 23368217) (lf 131777))) (node (node (node (lf 3412485) (lf 198981) (lf 3412485) (lf 3412485)) (node (lf 7931189803) (lf 25815449646) (lf 7931189803) (lf 7931189803)) (node (lf 34275686071) (lf 6697144131543052) (lf 34275686071) (lf 34275686071)) (lf 62245541)) (node (node (lf 9434640309819914) (lf 214393) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 32124526251) (lf 6766965536346142) (lf 32124526251) (lf 32124526251)) (node (lf 7614145052117128) (lf 8317827504185380) (lf 7614145052117128) (lf 7614145052117128)) (lf 62759601)) (node (node (lf 14317311564936) (lf 17345813477460) (lf 14317311564936) (lf 14317311564936)) (node (lf 25146779283) (lf 6767929756511278) (lf 25146779283) (lf 25146779283)) (lf 107213) (lf 33355323)) (node (node (lf 17052177) (lf 26883428376) (lf 17052177) (lf 17052177)) (node (lf 11056284949046314) (lf 6202638236395528) (lf 11056284949046314) (lf 11056284949046314)) (lf 113363) (lf 203023))) (node (node (node (lf 51726981) (lf 216399) (lf 51726981) (lf 51726981)) (node (lf 6051088909) (lf 33870116916) (lf 6051088909) (lf 6051088909)) (node (lf 22007429495856) (lf 8174063404992526) (lf 22007429495856) (lf 22007429495856)) (lf 12674634408839208)) (node (node (lf 10611335695) (lf 217471) (lf 10611335695) (lf 10611335695)) (node (lf 32128196239) (lf 8878852511131678) (lf 32128196239) (lf 32128196239)) (node (lf 5984022775292528652) (lf 8315629286219818) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 64875251)) (node (node (lf 24333593221) (lf 26881331216) (lf 24333593221) (lf 24333593221)) (node (lf 92851) (lf 8950049110786102) (lf 92851) (lf 92851)) (lf 6128983214411523092) (lf 67500789)) (node (node (lf 5263725831013024772) (lf 7470927055968280) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 66421435) (lf 6696731277808648) (lf 66421435) (lf 66421435)) (lf 66435789) (lf 205089))) (node (node (node (lf 4758337232222555140) (lf 217431) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 62216875) (lf 48820282) (lf 62216875) (lf 62216875)) (node (lf 28642218693) (lf 8177087061991438) (lf 28642218693) (lf 28642218693)) (lf 16805844557)) (node (node (lf 27824823943) (lf 51213370) (lf 27824823943) (lf 27824823943)) (node (lf 10700453750265896) (lf 7261197358891048) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 106063) (lf 8319482677219408) (lf 106063) (lf 106063)) (lf 6705727369736931412)) (node (node (lf 48049811) (lf 7259544870211600) (lf 48049811) (lf 48049811)) (node (lf 7395364375) (lf 14595940984908) (lf 7395364375) (lf 7395364375)) (lf 6165082517612825622) (lf 17626477223102)) (node (node (lf 5299825684777029154) (lf 26885001246) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740697647) (lf 9021511193108488) (lf 8740697647) (lf 8740697647)) (lf 58983) (lf 207147)))) (node (node (node (node (lf 75397) (lf 220475) (lf 75397) (lf 75397)) (node (lf 14105727497) (lf 24472742956) (lf 14105727497) (lf 14105727497)) (node (lf 5733016363415923758) (lf 6696319497816076) (lf 5733016363415923758) (lf 5733016363415923758)) (lf 30726757)) (node (node (lf 44898955) (lf 209261) (lf 44898955) (lf 44898955)) (node (lf 14910510631) (lf 34144844876) (lf 14910510631) (lf 14910510631)) (node (lf 10890807817) (lf 8385310030842916) (lf 10890807817) (lf 10890807817)) (lf 66969319)) (node (node (lf 12853769) (lf 13216730873896) (lf 12853769) (lf 12853769)) (node (lf 7933290003) (lf 8880503657633836) (lf 7933290003) (lf 7933290003)) (lf 11827525788405776) (lf 17487962426550)) (node (node (lf 81439) (lf 8950044010512400) (lf 81439) (lf 81439)) (node (lf 50686633) (lf 7327988395808776) (lf 50686633) (lf 50686633)) (lf 56994457) (lf 201987))) (node (node (node (lf 18094597) (lf 209221) (lf 18094597) (lf 18094597)) (node (lf 5372024290913567754) (lf 28499814446) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 25683648159) (lf 9020687096252428) (lf 25683648159) (lf 25683648159)) (lf 8601235784829092)) (node (node (lf 27552717451) (lf 199555) (lf 27552717451) (lf 27552717451)) (node (lf 25682075279) (lf 7189452882466846) (lf 25682075279) (lf 25682075279)) (node (lf 104011) (lf 8390120394250276) (lf 104011) (lf 104011)) (lf 67492529)) (node (node (lf 40708755) (lf 6062176698642448) (lf 40708755) (lf 40708755)) (node (lf 8527424343074466) (lf 7261198164197422) (lf 8527424343074466) (lf 8527424343074466)) (lf 54891153) (lf 66975475)) (node (node (lf 22051) (lf 39907352) (lf 22051) (lf 22051)) (node (lf 50165419) (lf 5851894024521736) (lf 50165419) (lf 50165419)) (lf 108187) (lf 202005))) (node (node (node (lf 10231303) (lf 203089) (lf 10231303) (lf 10231303)) (node (lf 14642600485) (lf 26891292726) (lf 14642600485) (lf 14642600485)) (node (lf 67470015) (lf 8174200843947022) (lf 67470015) (lf 67470015)) (lf 16042568028328)) (node (node (lf 4866635141830415366) (lf 13216054804496) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8386960790473870) (lf 8950045889560606) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 27567950477) (lf 8388197054193706) (lf 27567950477) (lf 27567950477)) (lf 64874163)) (node (node (lf 12389946041476) (lf 37810192) (lf 12389946041476) (lf 12389946041476)) (node (lf 47539877) (lf 7472856570040384) (lf 47539877) (lf 47539877)) (lf 32939281045) (lf 9024618900871388)) (node (node (lf 30781297317) (lf 13214572118040) (lf 30781297317) (lf 30781297317)) (node (lf 50686637) (lf 7330462296989704) (lf 50686637) (lf 50686637)) (lf 67484369) (lf 204069))) (node (node (node (lf 27017941637) (lf 212315) (lf 27017941637) (lf 27017941637)) (node (lf 62218925) (lf 27430787136) (lf 62218925) (lf 62218925)) (node (lf 8036632260609156) (lf 8319473818849294) (lf 8036632260609156) (lf 8036632260609156)) (lf 12815647313020972)) (node (node (lf 7259957204161670) (lf 53577292) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 46489261) (lf 8950047231737896) (lf 46489261) (lf 46489261)) (node (lf 6020121941324106766) (lf 8601373194116200) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 34021427925)) (node (node (lf 6565397) (lf 6556132301101072) (lf 6565397) (lf 6565397)) (node (lf 50163379) (lf 16785836385800) (lf 50163379) (lf 50163379)) (lf 111255) (lf 17347443321)) (node (node (lf 24607806119) (lf 41480222) (lf 24607806119) (lf 24607806119)) (node (lf 8740695583) (lf 9023985094289416) (lf 8740695583) (lf 8740695583)) (lf 118501) (lf 198961))))) (node (node (node (node (node (lf 9733) (lf 202035) (lf 9733) (lf 9733)) (node (lf 8104935922943110) (lf 24203257896) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8471211567) (lf 7328126371634188) (lf 8471211567) (lf 8471211567)) (lf 124647)) (node (node (lf 7047339141565572) (lf 202083) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8315629705185420) (lf 34141699136) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 27041351) (lf 8598063384919060) (lf 27041351) (lf 27041351)) (lf 34019333805)) (node (node (lf 4464141) (lf 83576) (lf 4464141) (lf 4464141)) (node (lf 50684589) (lf 6556685815015468) (lf 50684589) (lf 50684589)) (lf 27836386959) (lf 16868812368052)) (node (node (lf 56963733) (lf 8878300876265488) (lf 56963733) (lf 56963733)) (node (lf 64847543) (lf 14525353983012) (lf 64847543) (lf 64847543)) (lf 126615) (lf 67501821))) (node (node (node (lf 75403) (lf 209815) (lf 75403) (lf 75403)) (node (lf 61166247) (lf 27693980716) (lf 61166247) (lf 61166247)) (node (lf 25954184863) (lf 7329775639088140) (lf 25954184863) (lf 25954184863)) (lf 26511909)) (node (node (lf 53302923) (lf 209263) (lf 53302923) (lf 53302923)) (node (lf 14914706983) (lf 55636052) (lf 14914706983) (lf 14914706983)) (node (lf 5911824443228325896) (lf 8385584908751908) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 62773993)) (node (node (lf 28089589389) (lf 17343526271022) (lf 28089589389) (lf 28089589389)) (node (lf 5516420955041973266) (lf 8881053413451820) (lf 5516420955041973266) (lf 5516420955041973266)) (lf 54894285) (lf 13238136269760600)) (node (node (lf 25543128214) (lf 22588444696) (lf 25543128214) (lf 25543128214)) (node (lf 25817606296) (lf 5850382196022280) (lf 25817606296) (lf 25817606296)) (lf 47691) (lf 209815))) (node (node (node (lf 43324037) (lf 211277) (lf 43324037) (lf 43324037)) (node (lf 8245123388097674) (lf 25011713076) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8950050334534830) (lf 9023435875342348) (lf 8950050334534830) (lf 8950050334534830)) (lf 61198023)) (node (node (lf 14038137640068) (lf 215421) (lf 14038137640068) (lf 14038137640068)) (node (lf 32123999911) (lf 8948671500015646) (lf 32123999911) (lf 32123999911)) (node (lf 8247326714725514) (lf 8316590822030374) (lf 8247326714725514) (lf 8247326714725514)) (lf 17624191848624)) (node (node (lf 76309) (lf 22586347536) (lf 76309) (lf 76309)) (node (lf 7126927893) (lf 8950597792862254) (lf 7126927893) (lf 7126927893)) (lf 108227) (lf 6849983639570143324)) (node (node (lf 91811) (lf 7258858749180952) (lf 91811) (lf 91811)) (node (lf 65894067) (lf 5992768952880136) (lf 65894067) (lf 65894067)) (lf 24422989) (lf 218393))) (node (node (node (lf 43855495) (lf 214357) (lf 43855495) (lf 43855495)) (node (lf 46488235) (lf 33870641206) (lf 46488235) (lf 46488235)) (node (lf 102083) (lf 6697144399978510) (lf 102083) (lf 102083)) (lf 62248619)) (node (node (lf 27821153927) (lf 17343520503832) (lf 27821153927) (lf 27821153927)) (node (lf 6589010449) (lf 7189454224644136) (lf 6589010449) (lf 6589010449)) (node (lf 31863442061) (lf 6909217270168624) (lf 31863442061) (lf 31863442061)) (lf 16271074901)) (node (node (lf 14430743) (lf 7047751441333264) (lf 14430743) (lf 14430743)) (node (lf 64318117) (lf 7473268886903872) (lf 64318117) (lf 64318117)) (lf 8600133718083732) (lf 6886012574026480702)) (node (node (lf 6345029317903492) (lf 22590017566) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 17343126792364) (lf 7331424369671176) (lf 17343126792364) (lf 17343126792364)) (lf 67221712) (lf 202023)))) (node (node (node (node (lf 34311) (lf 214325) (lf 34311) (lf 34311)) (node (lf 14103629349) (lf 27692932136) (lf 14103629349) (lf 14103629349)) (node (lf 17062196783) (lf 5780426305054732) (lf 17062196783) (lf 17062196783)) (lf 124611)) (node (node (lf 7048439728771716) (lf 199017) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 6589011471) (lf 52490312) (lf 6589011471) (lf 6589011471)) (node (lf 54365831) (lf 8389843368857620) (lf 54365831) (lf 54365831)) (lf 34019330733)) (node (node (lf 10876100105) (lf 66143868) (lf 10876100105) (lf 10876100105)) (node (lf 50684561) (lf 7260373262034988) (lf 50684561) (lf 50684561)) (lf 16383207117966) (lf 33354359)) (node (node (lf 15480331) (lf 6556682056919056) (lf 15480331) (lf 15480331)) (node (lf 8668436843023510) (lf 16793889455684) (lf 8668436843023510) (lf 8668436843023510)) (lf 31765077) (lf 67501761))) (node (node (node (lf 99987) (lf 217409) (lf 99987) (lf 99987)) (node (lf 61166217) (lf 34136456236) (lf 61166217) (lf 61166217)) (node (lf 34276212383) (lf 8174475453420556) (lf 34276212383) (lf 34276212383)) (lf 61196965)) (node (node (lf 9432437527680004) (lf 203659) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 23802500775) (lf 66649208) (lf 23802500775) (lf 23802500775)) (node (lf 28104297097) (lf 7331428127767588) (lf 28104297097) (lf 28104297097)) (lf 62771921)) (node (node (lf 14313150027912) (lf 17480969944128) (lf 14313150027912) (lf 14313150027912)) (node (lf 32662973107) (lf 8954170937243692) (lf 32662973107) (lf 32662973107)) (lf 54894225) (lf 33356411)) (node (node (lf 8139281) (lf 24467500056) (lf 8139281) (lf 8139281)) (node (lf 95803) (lf 8172550771186696) (lf 95803) (lf 95803)) (lf 42523) (lf 203021))) (node (node (node (lf 51714693) (lf 210255) (lf 51714693) (lf 51714693)) (node (lf 6588487205) (lf 27696077876) (lf 6588487205) (lf 6588487205)) (node (lf 17071665) (lf 5992632319232014) (lf 17071665) (lf 17071665)) (lf 60657319)) (node (node (lf 14041896524420) (lf 211867) (lf 14041896524420) (lf 14041896524420)) (node (lf 25681546895) (lf 8948808938970142) (lf 25681546895) (lf 25681546895)) (node (lf 14651005453) (lf 8319477040074790) (lf 14651005453) (lf 14651005453)) (lf 17623922352304)) (node (node (lf 24333593235) (lf 24465402896) (lf 24333593235) (lf 24333593235)) (node (lf 21181182010404) (lf 8879680097648692) (lf 21181182010404) (lf 21181182010404)) (lf 15725791765) (lf 13378667733375068)) (node (node (lf 13566757381) (lf 7048714587756568) (lf 13566757381) (lf 13566757381)) (node (lf 8809174868251802) (lf 8174200038640648) (lf 8809174868251802) (lf 8809174868251802)) (lf 113357) (lf 217375))) (node (node (node (lf 9804456457) (lf 210263) (lf 9804456457) (lf 9804456457)) (node (lf 23264578189) (lf 27429214266) (lf 23264578189) (lf 23264578189)) (node (lf 5840188786643076100) (lf 9020275047824398) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 65918635)) (node (node (lf 23529856651) (lf 51210292) (lf 23529856651) (lf 23529856651)) (node (lf 8737020433) (lf 6556685278144552) (lf 8737020433) (lf 8737020433)) (node (lf 8317833031813260) (lf 8177093504442430) (lf 8317833031813260) (lf 8317833031813260)) (lf 16271059509)) (node (node (lf 40185479) (lf 6133644954980368) (lf 40185479) (lf 40185479)) (node (lf 64318101) (lf 8881056097806400) (lf 64318101) (lf 64318101)) (lf 61011) (lf 17626477227246)) (node (node (lf 8034429470852228) (lf 24469072926) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 33873291436) (lf 8317823746088968) (lf 33873291436) (lf 33873291436)) (lf 58981) (lf 199979)))) (node (node (node (node (lf 4650039322884967428) (lf 214327) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6587435529) (lf 34135407656) (lf 6587435529) (lf 6587435529)) (node (lf 17062194719) (lf 8595176093132812) (lf 17062194719) (lf 17062194719)) (lf 30724709)) (node (node (lf 11279883) (lf 200045) (lf 11279883) (lf 11279883)) (node (lf 14911036967) (lf 28507678796) (lf 14911036967) (lf 14911036967)) (node (lf 14114132551) (lf 6203878945082404) (lf 14114132551) (lf 14114132551)) (lf 12886153764588590)) (node (node (lf 10876099081) (lf 66684542) (lf 10876099081) (lf 10876099081)) (node (lf 15449483827) (lf 13767012290604) (lf 15449483827) (lf 15449483827)) (lf 10892384785) (lf 64874167)) (node (node (lf 49100435) (lf 7261194137665552) (lf 49100435) (lf 49100435)) (node (lf 50687657) (lf 5216926054750216) (lf 50687657) (lf 50687657)) (lf 31765017) (lf 199555))) (node (node (node (lf 9703941) (lf 200005) (lf 9703941) (lf 9703941)) (node (lf 5370334616419582986) (lf 26889195566) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25684696735) (lf 8315625259687948) (lf 25684696735) (lf 25684696735)) (lf 64342725)) (node (node (lf 9434640309031940) (lf 215971) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 25682075303) (lf 6345027946043422) (lf 25682075303) (lf 25682075303)) (node (lf 8177095005538440) (lf 8388196248887332) (lf 8177095005538440) (lf 8177095005538440)) (lf 67492585)) (node (node (lf 14317311563912) (lf 17483252431956) (lf 14317311563912) (lf 14317311563912)) (node (lf 32664022707) (lf 7471617203530798) (lf 32664022707) (lf 32664022707)) (lf 54893201) (lf 66976507)) (node (node (lf 38671498256) (lf 27420301336) (lf 38671498256) (lf 38671498256)) (node (lf 11056284949046298) (lf 7328538151626760) (lf 11056284949046298) (lf 11056284949046298)) (lf 113355) (lf 206095))) (node (node (node (lf 69127) (lf 221519) (lf 69127) (lf 69127)) (node (lf 14641550885) (lf 34138553396) (lf 14641550885) (lf 14641550885)) (node (lf 99007) (lf 8314800894396430) (lf 99007) (lf 99007)) (lf 12673603213496360)) (node (node (lf 10615529999) (lf 219519) (lf 10615529999) (lf 10615529999)) (node (lf 8386960926004390) (lf 8949221255833630) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 5984586550283113484) (lf 8316591358901290) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 65923827)) (node (node (lf 28628560517) (lf 27418204176) (lf 28628560517) (lf 28628560517)) (node (lf 47539877) (lf 8951423500331062) (lf 47539877) (lf 47539877)) (lf 6128982939130169364) (lf 67500781)) (node (node (lf 5263726380768838660) (lf 11840182573080) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 49113773) (lf 7330049980126216) (lf 49113773) (lf 49113773)) (lf 48719) (lf 198949))) (node (node (node (lf 20573393543) (lf 218455) (lf 20573393543) (lf 20573393543)) (node (lf 31855040141) (lf 33871689786) (lf 31855040141) (lf 31855040141)) (node (lf 8036632798268098) (lf 8317824551395342) (lf 8036632798268098) (lf 8036632798268098)) (lf 14657821229)) (node (node (lf 27829026447) (lf 50415168) (lf 27829026447) (lf 27829026447)) (node (lf 10699422554935312) (lf 7472303592996904) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 14919441935) (lf 8389851421921360) (lf 14919441935) (lf 14919441935)) (lf 6705727163172169780)) (node (node (lf 41758343) (lf 8948394743058448) (lf 41758343) (lf 41758343)) (node (lf 15986353703) (lf 14311926571016) (lf 15986353703) (lf 15986353703)) (lf 111315) (lf 17626476174526)) (node (node (lf 5299825134215644166) (lf 27421874206) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740697631) (lf 8319473013542920) (lf 8740697631) (lf 8740697631)) (lf 58987) (lf 208171)))) (node (node (node (node (lf 99973) (lf 197951) (lf 99973) (lf 99973)) (node (lf 23800925861) (lf 25009615916) (lf 23800925861) (lf 23800925861)) (node (lf 5733016363415919646) (lf 7329638200133644) (lf 5733016363415919646) (lf 5733016363415919646)) (lf 28625477)) (node (node (lf 53287563) (lf 197999) (lf 53287563) (lf 53287563)) (node (lf 8468059663) (lf 28508203086) (lf 8468059663) (lf 8468059663)) (node (lf 14112033289) (lf 6204153822991396) (lf 14112033289) (lf 14112033289)) (lf 66969295)) (node (node (lf 21242377) (lf 13216705708072) (lf 21242377) (lf 21242377)) (node (lf 15450533427) (lf 14179329154092) (lf 15450533427) (lf 15450533427)) (lf 23100636305424) (lf 17345867369)) (node (node (lf 16530971) (lf 13763254194192) (lf 16530971) (lf 16530971)) (node (lf 50686617) (lf 8172413332232200) (lf 50686617) (lf 50686617)) (lf 111305) (lf 203659))) (node (node (node (lf 9710085) (lf 211273) (lf 9710085) (lf 9710085)) (node (lf 5372024291182003210) (lf 45674542) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 34275684015) (lf 8177086793555980) (lf 34275684015) (lf 34275684015)) (lf 118375)) (node (node (lf 23257750149) (lf 201607) (lf 23257750149) (lf 23257750149)) (node (lf 32128197295) (lf 7259821627168798) (lf 32128197295) (lf 32128197295)) (node (lf 20748875) (lf 8174478943081510) (lf 20748875) (lf 20748875)) (lf 67490513)) (node (node (lf 47000211) (lf 6765864145661968) (lf 47000211) (lf 47000211)) (node (lf 8527149196461202) (lf 7472304398303278) (lf 8527149196461202) (lf 8527149196461202)) (lf 54891153) (lf 66975467)) (node (node (lf 26147) (lf 33862776856) (lf 26147) (lf 26147)) (node (lf 50165403) (lf 6203737748031496) (lf 50165403) (lf 50165403)) (lf 104091) (lf 211225))) (node (node (node (lf 18632199) (lf 204113) (lf 18632199) (lf 18632199)) (node (lf 14642600461) (lf 27428165686) (lf 14642600461) (lf 14642600461)) (node (lf 98993) (lf 7330050785432590) (lf 98993) (lf 98993)) (lf 120427)) (node (node (lf 21378702987) (lf 42807320) (lf 21378702987) (lf 21378702987)) (node (lf 90673) (lf 8950595645378590) (lf 90673) (lf 90673)) (node (lf 31863445133) (lf 8319477576945706) (lf 31863445133) (lf 31863445133)) (lf 65922739)) (node (node (lf 14592728181394) (lf 33860679696) (lf 14592728181394) (lf 14592728181394)) (node (lf 92837) (lf 13769696645184) (lf 92837) (lf 92837)) (lf 8600134121530564) (lf 130687)) (node (node (lf 30780246661) (lf 7472851201331224) (lf 30780246661) (lf 30780246661)) (node (lf 66421429) (lf 8174887233413128) (lf 66421429) (lf 66421429)) (lf 67482321) (lf 207141))) (node (node (node (lf 22722978441) (lf 207763) (lf 22722978441) (lf 22722978441)) (node (lf 45435533) (lf 27699223616) (lf 45435533) (lf 45435533)) (node (lf 8036632797480068) (lf 8389842563551246) (lf 8036632797480068) (lf 8036632797480068)) (lf 12814616116631596)) (node (node (lf 7259959083474570) (lf 54101582) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 46489257) (lf 6345167264046124) (lf 46489257) (lf 46489257)) (lf 6020685853485732878) (lf 34021427893)) (node (node (lf 6565385) (lf 7048713514014736) (lf 6565385) (lf 6565385)) (node (lf 48064167) (lf 16786373256716) (lf 48064167) (lf 48064167)) (lf 108231) (lf 17347443265)) (node (node (lf 6415535501558918) (lf 33864349726) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17062723127) (lf 5780013988191244) (lf 17062723127) (lf 17062723127)) (lf 120549) (lf 201009))))) (node (node (node (node (node (lf 34309) (lf 205107) (lf 34309) (lf 34309)) (node (lf 86569) (lf 25813876776) (lf 86569) (lf 86569)) (node (lf 8471211551) (lf 8172551308057612) (lf 8471211551) (lf 8471211551)) (lf 118467)) (node (node (lf 7048438653193348) (lf 204131) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 89647) (lf 27432884296) (lf 89647) (lf 89647)) (node (lf 20745735) (lf 9020275853130772) (lf 20745735) (lf 20745735)) (lf 66444005)) (node (node (lf 6581132813) (lf 61507) (lf 6581132813) (lf 6581132813)) (node (lf 46488209) (lf 6767792049121324) (lf 46488209) (lf 46488209)) (lf 32132404879) (lf 8883330578753716)) (node (node (lf 14863981684872) (lf 8948669620967440) (lf 14863981684872) (lf 14863981684872)) (node (lf 48058007) (lf 14527769911332) (lf 48058007) (lf 48058007)) (lf 16934037458070) (lf 34560932545))) (node (node (node (lf 83595) (lf 211265) (lf 83595) (lf 83595)) (node (lf 46486181) (lf 28499290156) (lf 46486181) (lf 46486181)) (node (lf 34276212407) (lf 6204150601765900) (lf 34276212407) (lf 34276212407)) (lf 62247653)) (node (node (lf 7118946179815563) (lf 218023) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14910508559) (lf 33878505556) (lf 14910508559) (lf 14910508559)) (node (lf 5912387943877872648) (lf 6697147352768548) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 67493613)) (node (node (lf 28089589385) (lf 17343528368182) (lf 28089589385) (lf 28089589385)) (node (lf 5516420955310408722) (lf 8951422158153772) (lf 5516420955310408722) (lf 5516420955310408722)) (lf 54894281) (lf 13237654830239832)) (node (node (lf 25543128206) (lf 23125317656) (lf 25543128206) (lf 25543128206)) (node (lf 24474898584) (lf 6202225919532040) (lf 24474898584) (lf 24474898584)) (lf 63069) (lf 222127))) (node (node (node (lf 51712645) (lf 212301) (lf 51712645) (lf 51712645)) (node (lf 8245948021818506) (lf 25817022516) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8950050334534814) (lf 9023985631160332) (lf 8950050334534814) (lf 8950050334534814)) (lf 61197991)) (node (node (lf 7189451020506244) (lf 219517) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 25681548943) (lf 6415534129699870) (lf 25681548943) (lf 25681548943)) (node (lf 105037) (lf 7331840713066534) (lf 105037) (lf 105037)) (lf 16386971771056)) (node (node (lf 11415071237) (lf 23123220496) (lf 11415071237) (lf 11415071237)) (node (lf 15717393957) (lf 14179597589550) (lf 15717393957) (lf 15717393957)) (lf 124627) (lf 13378874296035436)) (node (node (lf 84517) (lf 8877339877325848) (lf 84517) (lf 84517)) (node (lf 49108635) (lf 6203875186985992) (lf 49108635) (lf 49108635)) (lf 32815701) (lf 220441))) (node (node (node (lf 52252295) (lf 217429) (lf 52252295) (lf 52252295)) (node (lf 23801976461) (lf 34139077686) (lf 23801976461) (lf 23801976461)) (node (lf 104131) (lf 9019312975142926) (lf 104131) (lf 104131)) (lf 65920747)) (node (node (lf 23529857679) (lf 51199006) (lf 23529857679) (lf 23529857679)) (node (lf 8737021457) (lf 8948672842192936) (lf 8737021457) (lf 8737021457)) (node (lf 31867640461) (lf 9020691928090672) (lf 31867640461) (lf 31867640461)) (lf 16808995413)) (node (node (lf 14433815) (lf 7188488930737168) (lf 14433815) (lf 14433815)) (node (lf 64318101) (lf 14182013508672) (lf 64318101) (lf 64318101)) (lf 48729) (lf 6886012573489609790)) (node (node (lf 8034429471640226) (lf 23126890526) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 33873294516) (lf 8175849306094600) (lf 33873294516) (lf 33873294516)) (lf 67219664) (lf 204071)))) (node (node (node (node (lf 9739) (lf 220469) (lf 9739) (lf 9739)) (node (lf 6587436553) (lf 28498241576) (lf 6587436553) (lf 6587436553)) (node (lf 17062196767) (lf 6202638773266444) (lf 17062196767) (lf 17062196767)) (lf 8530729332999330)) (node (node (lf 71179) (lf 202089) (lf 71179) (lf 71179)) (node (lf 14911036971) (lf 33875359816) (lf 14911036971) (lf 14911036971)) (node (lf 102985) (lf 8600949602963476) (lf 102985) (lf 102985)) (lf 8882779749193900)) (node (node (lf 12853775) (lf 66123843) (lf 12853775) (lf 12853775)) (node (lf 6767586187497616) (lf 12392622745644) (lf 6767586187497616) (lf 6767586187497616)) (lf 16383207115918) (lf 31780407)) (node (node (lf 41760403) (lf 6767788291024912) (lf 41760403) (lf 41760403)) (node (lf 50687669) (lf 16795500062288) (lf 50687669) (lf 50687669)) (lf 23374361) (lf 131837))) (node (node (node (lf 6836920372497540) (lf 220481) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8174891678910600) (lf 24204830766) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 25684700847) (lf 8315212942824460) (lf 25684700847) (lf 25684700847)) (lf 64346853)) (node (node (lf 9434636550935556) (lf 211321) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 25682075307) (lf 34157427836) (lf 25682075307) (lf 25682075307)) (node (lf 31329718981) (lf 8386959298296868) (lf 31329718981) (lf 31329718981)) (lf 62771889)) (node (node (lf 7330463521249416) (lf 14595423774792) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 25146254995) (lf 6556686083450926) (lf 25146254995) (lf 25146254995)) (lf 54894225) (lf 32831035)) (node (node (lf 17055257) (lf 25004373016) (lf 17055257) (lf 17055257)) (node (lf 8471209515) (lf 8383657005292552) (lf 8471209515) (lf 8471209515)) (lf 63003) (lf 206093))) (node (node (node (lf 43330181) (lf 213327) (lf 43330181) (lf 43330181)) (node (lf 6588487181) (lf 28501387316) (lf 6588487181) (lf 6588487181)) (node (lf 17331158577) (lf 6696319766251534) (lf 17331158577) (lf 17331158577)) (lf 119401)) (node (node (lf 73231) (lf 213375) (lf 73231) (lf 73231)) (node (lf 32128196263) (lf 6415946446563358) (lf 32128196263) (lf 32128196263)) (node (lf 14649952781) (lf 8389845784776742) (lf 14649952781) (lf 14649952781)) (lf 124531)) (node (node (lf 28628560531) (lf 25002275856) (lf 28628560531) (lf 28628560531)) (node (lf 21181182010388) (lf 8950048842350644) (lf 21181182010388) (lf 21181182010388)) (lf 6128983214411523140) (lf 13378874294458460)) (node (node (lf 5262036981152760836) (lf 7189452077160472) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 50689717) (lf 8385306272746504) (lf 50689717) (lf 50689717)) (lf 129757) (lf 218399))) (node (node (node (lf 9808650761) (lf 213335) (lf 9808650761) (lf 9808650761)) (node (lf 31855040165) (lf 27697650746) (lf 31855040165) (lf 31855040165)) (node (lf 5840189336398889988) (lf 7331837491841038) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 61707947)) (node (node (lf 27824823947) (lf 47793718) (lf 27824823947) (lf 27824823947)) (node (lf 8737018385) (lf 7050091124785192) (lf 8737018385) (lf 8737018385)) (node (lf 8318658068976780) (lf 8599306777960516) (lf 8318658068976780) (lf 8318658068976780)) (lf 16807938645)) (node (node (lf 48050839) (lf 6766963657297936) (lf 48050839) (lf 48050839)) (node (lf 93751) (lf 17343110508608) (lf 93751) (lf 93751)) (lf 60999) (lf 9024756340350142)) (node (node (lf 7394316839) (lf 25005945886) (lf 7394316839) (lf 7394316839)) (node (lf 97855) (lf 8388192490790920) (lf 97855) (lf 97855)) (lf 51779) (lf 203051)))) (node (node (node (node (lf 69253) (lf 219447) (lf 69253) (lf 69253)) (node (lf 14105727525) (lf 23398997036) (lf 14105727525) (lf 14105727525)) (node (lf 17062190623) (lf 5992632050796556) (lf 17062190623) (lf 17062190623)) (lf 27576901)) (node (node (lf 37558923) (lf 203117) (lf 37558923) (lf 37558923)) (node (lf 8468059687) (lf 53538892) (lf 8468059687) (lf 8468059687)) (node (lf 14112034313) (lf 7329778860313636) (lf 14112034313) (lf 14112034313)) (lf 12885122300288046)) (node (node (lf 12853773) (lf 14594742986782) (lf 12853773) (lf 12853773)) (node (lf 7932765715) (lf 8880228779724844) (lf 7932765715) (lf 7932765715)) (lf 10892382737) (lf 66973415)) (node (node (lf 49100427) (lf 13213498376208) (lf 49100427) (lf 49100427)) (node (lf 50687641) (lf 6202088480577544) (lf 50687641) (lf 50687641)) (lf 111317) (lf 199939))) (node (node (node (lf 18092549) (lf 202053) (lf 18092549) (lf 18092549)) (node (lf 5372024291182269986) (lf 27426068526) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34275686063) (lf 9019312706707468) (lf 34275686063) (lf 34275686063)) (lf 64342693)) (node (node (lf 9434640309819908) (lf 219513) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 23802498703) (lf 6767240414255134) (lf 23802498703) (lf 23802498703)) (node (lf 8177645701663880) (lf 8319476771639332) (lf 8177645701663880) (lf 8177645701663880)) (lf 62247601)) (node (node (lf 75283) (lf 17488621141116) (lf 75283) (lf 75283)) (node (lf 32664020627) (lf 8949360842271790) (lf 32664020627) (lf 32664020627)) (lf 54893201) (lf 66451187)) (node (node (lf 18979) (lf 27688737816) (lf 18979) (lf 18979)) (node (lf 11056284949042202) (lf 8595175556261896) (lf 11056284949042202) (lf 11056284949042202)) (lf 128733) (lf 216337))) (node (node (node (lf 3936775) (lf 198993) (lf 3936775) (lf 3936775)) (node (lf 14641550861) (lf 25012237366) (lf 14641550861) (lf 14641550861)) (node (lf 50691761) (lf 8385169639098382) (lf 50691761) (lf 50691761)) (lf 61196969)) (node (node (lf 10615537167) (lf 221567) (lf 10615537167) (lf 10615537167)) (node (lf 8386960926004366) (lf 8949358694788126) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 5984586550283110412) (lf 8176266186360874) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 64349875)) (node (node (lf 28635902613) (lf 27686640656) (lf 28635902613) (lf 28635902613)) (node (lf 47539861) (lf 8954172279420982) (lf 47539861) (lf 47539861)) (lf 29718055573) (lf 66448109)) (node (node (lf 5263726381305709572) (lf 8878301950007320) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 66418357) (lf 8174474916549640) (lf 66418357) (lf 66418357)) (lf 65119) (lf 199973))) (node (node (node (lf 27017941639) (lf 221527) (lf 27017941639) (lf 27017941639)) (node (lf 46488229) (lf 34140126266) (lf 46488229) (lf 46488229)) (node (lf 7473132551373956) (lf 8388193296097294) (lf 7473132551373956) (lf 7473132551373956)) (lf 16805829165)) (node (node (lf 6132957785691270) (lf 51216448) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 10700453750265872) (lf 13216719601704) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 14918915655) (lf 9023994757965904) (lf 14918915655) (lf 14918915655)) (lf 34021435093)) (node (node (lf 48053911) (lf 6133919832889360) (lf 48053911) (lf 48053911)) (node (lf 10915272581735446) (lf 14527762571272) (lf 10915272581735446) (lf 10915272581735446)) (lf 111303) (lf 17557085609150)) (node (node (lf 5299825683971458054) (lf 27690310686) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062723131) (lf 8389841758244872) (lf 17062723131) (lf 17062723131)) (lf 54851) (lf 212269)))) (node (node (node (node (lf 71303) (lf 201023) (lf 71303) (lf 71303)) (node (lf 44388005) (lf 25814925356) (lf 44388005) (lf 44388005)) (node (lf 25954186935) (lf 8174063136557068) (lf 25954186935) (lf 25954186935)) (lf 28625445)) (node (node (lf 44899979) (lf 201071) (lf 44899979) (lf 44899979)) (node (lf 14914706987) (lf 54063182) (lf 14914706987) (lf 14914706987)) (node (lf 11966648841) (lf 6696735035905060) (lf 11966648841) (lf 11966648841)) (lf 66969263)) (node (node (lf 4902734445166467080) (lf 14041878648867) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 5514450355327091730) (lf 8880641096588332) (lf 5514450355327091730) (lf 5514450355327091730)) (lf 23100636303376) (lf 17345866345)) (node (node (lf 16530959) (lf 8880225021628432) (lf 16530959) (lf 16530959)) (node (lf 47534745) (lf 8313150821636104) (lf 47534745) (lf 47534745)) (lf 111257) (lf 205711))) (node (node (node (lf 18106885) (lf 213321) (lf 18106885) (lf 18106885)) (node (lf 25144679083) (lf 33868544046) (lf 25144679083) (lf 25144679083)) (node (lf 34275683999) (lf 8317824282959884) (lf 34275683999) (lf 34275683999)) (lf 29151847)) (node (node (lf 27552717445) (lf 211325) (lf 27552717445) (lf 27552717445)) (node (lf 32124526223) (lf 7470927861274654) (lf 32124526223) (lf 32124526223)) (node (lf 54368971) (lf 6697147621204006) (lf 54368971) (lf 54368971)) (lf 67490481)) (node (node (lf 47001235) (lf 8876926486720528) (lf 47001235) (lf 47001235)) (node (lf 8527424074368146) (lf 13217524908078) (lf 8527424074368146) (lf 8527424074368146)) (lf 107153) (lf 66975419)) (node (node (lf 84643) (lf 34131213336) (lf 84643) (lf 84643)) (node (lf 65896123) (lf 7329637663262728) (lf 65896123) (lf 65896123)) (lf 128667) (lf 213273))) (node (node (node (lf 37556871) (lf 209233) (lf 37556871) (lf 37556871)) (node (lf 14641547789) (lf 27696602166) (lf 14641547789) (lf 14641547789)) (node (lf 131777) (lf 8174475721856014) (lf 131777) (lf 131777)) (lf 29153899)) (node (node (lf 27821153931) (lf 51195928) (lf 27821153931) (lf 27821153931)) (node (lf 8737021485) (lf 14589766969374) (lf 8737021485) (lf 8737021485)) (node (lf 31864494733) (lf 8389846321647658) (lf 31864494733) (lf 31864494733)) (lf 8813030826419378)) (node (node (lf 14592727393412) (lf 34129116176) (lf 14592727393412) (lf 14592727393412)) (node (lf 92821) (lf 8880231464079424) (lf 92821) (lf 92821)) (lf 7755433910044820) (lf 17347436095)) (node (node (lf 24338844293) (lf 8950594840072216) (lf 24338844293) (lf 24338844293)) (node (lf 66421421) (lf 8597099701624840) (lf 66421421) (lf 66421421)) (lf 34417520848) (lf 208165))) (node (node (node (lf 27017945737) (lf 220075) (lf 27017945737) (lf 27017945737)) (node (lf 62216869) (lf 28504533056) (lf 62216869) (lf 62216869)) (node (lf 101959) (lf 8600948797657102) (lf 101959) (lf 101959)) (lf 6561611424266754092)) (node (node (lf 7259959083474566) (lf 55658068) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 50684591) (lf 7189592200469548) (lf 50684591) (lf 50684591)) (lf 6020685853485730830) (lf 17350255036628)) (node (node (lf 6564361) (lf 7189451003418640) (lf 6564361) (lf 6564361)) (node (lf 48064151) (lf 14521858541582) (lf 48064151) (lf 48064151)) (lf 126675) (lf 17347441217)) (node (node (lf 8104935923207842) (lf 34132786206) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8740691487) (lf 5850382732893196) (lf 8740691487) (lf 8740691487)) (lf 124645) (lf 203057))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf197b60df83da2fe8c223198c7231b97da5f497e22308da244597aa454813612381861dd82025f285ea1b88ffe0f995cb3ce8fc9454c37e0f68c725f48c665f683c65ed9736276899e57292fd445dac63308fea2fc8f4a4454ceb1a183c65ed837e1258cea45497a933ac49611497d610f97963209aae37997c610386860df9ac233a97de6b483da2fe8c223198c7231b848e5f697d25f88cbe2308da22fc877644197ca3cc86e23f183e56b4c6866b0849611497d610f97963209aae37997c610383c65ed837e02583ba02797365da84ba1a482725f697e23328eae12387765f286e238083e63678fce6a3864d33ac6866b0849610f97966ab8de65f1840e0df8cd6122859616497565f280b61b883e23f08fc63ca8f32419911a3cb90064418cea0f6806202580a602797365f4976a04888c209c802933ac4525f5843e5e58c8237997c61038c223198c7231b97da5f497e22308da23298bf21938dda33a800a2385ac312583c65ed837e00c81360f6973631984ba5f65aaf0f19aae10f9a316abc50e0f197b60df9aae5f2843e5e5852a14997de5d58cd604f87761244fa74518fa56abc3c65ed852210f9795379c6860df8de65da809e6b083da2ff9aae67f5acf1289acb1e097a96abc27a1a19aad6b1ccc211b5ac3379976a10386860f1837e13597aa10f84526ad979668c97d61b7850232099fe3f68fde3678dae3cc8f3a5f88fc64428c2a0fa801a2fc871733084fe5f6450312583c614097b5145d7aa5ed9a3214587165f25ab75ea849610383c66ad97b56aecfc245d8ff56abc7320ad4de737997aa13586860df9aae2fe8bfe1e0867e012848d6abc6860df83da00c80361e0867e304848d69fc0965cd80320f197b60df84ba5f69a471e09a7d379c6860f197b60df9aba379915312784a25cd97da0258c660f64de71a19aae1b79aba11497d611883c610f9a325e5840e5ed837e3798bfe3198c720ee9a4619e97da5f4898e0128cc2267846e5cd8fd60638f2a0808ff617a4de71a19abe5f88c2a32083c65ed837e0f680360188096029867a5cd97d23048d9e6a98a9a6948fd6263899e3ca97da4548d1e3a08eaa3798e3e5f95abf0df8c6e36b83da00d86796aec46210386860f184960ed843e114979668c97d632084fe5f68cc2309846e3f58f2a44691263299a0e3a08dd25f88dae3805aaf118840e0f197b66ab84966adc43e114979668c97d632083e63f18f323f685036a9846e5cd8cc214097d96accea63805aaf1a19aab118840e0f197b60df843e114979668c97d632083e63f18f323f69aa65cd80960f68c665f68cc2128846d6a9c12612784690f1c4ee0f15aa33f189e345e8fd910ec43a0df855a6a783d22fd8bfa2785a9f00b80321008c061225a9b09c863d6a5c12611e8cc633097de6a4cd565f65a8f3cf900d6a2c3e668fda7218f46b70df86b668f5a8723180a631c88f16a0c8c60298c7223d5a7f332848d69ed1763f55a770f9864269ccfc645e9005278c40200f8489276c9e22da89d969bd13269ad0fa3d75a4f3f58f2a6935a63456906d113cdae19f43c7113837e69797d269883c6699c6ba0f343c7027976a0259736018803600c88c20df8bfa2ff8c223168c6631b83c65f597da5f8899e2a688e2419906e3ca8f3a3f091023d69a665ea812612b8169699c48a1438566158855a5f797565e58cbe31f80b60dc8bf20fc8da21b7867a5f15a63113837e1ae83c9697c37e0298c720f45a5b4568fb157fcc3e01e83ad490d616490868a5df95fe0f683ce5ed845210f923e5f55a57337814a12355ff57f976a11383ce0f28bfa31b80325f8848e1a487825f155ff027844e0f255cb04f85ba32792420f68bfa319848a1658d8d48fd5fe5e58c9e16e842257286ba5858c82143923e490803601880960ee97364bf9a525ea85963638d963328eaa3475a530499a4e3ca8fc23f583e611a86de189875a19c97c5693cf5605a55ff5e5924216e95fe68c9a4b149852a5d597de04f8cd61225a473088c665f68cc211b9a4333e8fd645d912568fc77268ec67219d80362ff83d94bfd73616e9756097820e4bf57a72e58b2e2f041ff0dd80b614c83e907ec1fa00f81fd5e8c0b232083e95e4c33e4b04513144978a5e885225e945131449792145978d144c52e14497b168dd16645a9055421d14e4215a335e597b614497a968bcb3a29d8bc168aca862cb8b0d689c4221049781688c95e2558b0d36ccb0e2e08db23078e7a38d49730c8805d0fbcc820fb496b25c8aee25a538b2318ab631a88f94e1c50e0689385333ccd23338b814e1d38606a9389687d18643149a725e89a5686ca4e2448a1d685ce7e3b95a13335849142ccf9e43f91a9051c78e051848d41ac9362368a4241a917a42c5a0f3308cf5682cc7e3318d2d346c5a21024d0b3428d1a3075a070c98349680c6261bb4b470b282920c04acf2ca8e4904eca822b38b462a9413304c813a2e04c173058bfa02783d967fc27a19e59fb0db83a5) (ReplayFast.packedGroup 6 0x1b883e5113c3ba10f979630a87761134c2b0ee840e10f979611497d632090063cc8fc6163807630a97e21b287765974c2b0ee843e5e590063cc8fc60dc840e11497d632083ea02d975604f801a163900e3cf910e0df8c2a3688bf232e84d6122458f0dc850e0f983ea1b880b65f2858e5d5415f0ee840e01d83c65ed837e125815e2fe8c5a3198c6e5f597da5f884ba12897365ea8136122848e143875a6b387765f197ca0de8da210f979632086e269d415f125837e0578062270415f12583c65ed837e05797da12e8e0d057c4960df815e383d73602589c1379ceb23a8813133ac21e5d5429727288f9057c496379976a0ee840e01d83c65ed837e12797aa3328cea5f886d63ab83da6b08d1e69f848a123898e5f1850e1d687760de82725f28296057820e5d5859616197de5e58c861b89a89057cde65da86d601d815d0a5c37a1438012048975616585865f7979632186e268f83f1057c2720de815e0a58f562a58f2a38390023678649379c37e02786d20f64ceb12583c65ed849e5ea837e3328cea270c6ba0f642970a5815e3dd915a3d649b327089b22e04ceb0f197b612797aa12580760df80320299a7e12397d25f1875a2a6837a368827233a43bb0df83ba1259a660ee83c65ed8c665f684ba5cd86331ae863133ac2961928f72310d1764004c2f3d38f8d305ced622243d716697550efc8c623e43bb1ae83be5f8807637997d231083d631997da18c9736276899e58584d65ea83ba0f046330df809613e83c90f0ccc20dd812626783c10f5c3be5f88de65f48c42230837e0f383d613584fa13f806202797aa0ee97365f6976a0dd8126330899e2a684722388fd645d9065145c0c2100444f14383c65ed837e14a85265f7975604f9a110efc44e18a84da31b84de0df85165cd97da01d80a60ef97d2276899e525462b31b837e18a444f31b837e113862b1b283cd145c6ca0f5444f5ea84fe5f68cc20ee83761b584fa37997365f481262678c3a0f0da4211c43bb5ea83c65ed9a3214683ba03097550eed7aa0f197b60df850e68c851e1008c925f74077113863212580765f884fe18a40771a1844e0df80760f5809e5da80965cd806200d86321258de65f49aa60ee875a0f186925f1867213584fe14597aa5f68c2e049899e693847101dc63248f8632125844e3198f465ea83c65f68c6e5f88c2e0f08c222fd868637997d22309aa60df8076049899e33e912644b8f2a3ce8fd641b8472238850e68c8a962a684025da80420af463311386860f197b60df83ce0f28c6602597da4bf8ce9113dab61039aa60ee875a1a183c65ed837e10f84525e597d6320863231b83da00d806202580a611397365f497c630597aa68c875e12797ca69488aa26787ca3ab97d9305c37e6a983ba1d6868631b83da00d844e5f1809e5da80965cd80a600c83c65ed848e33297da12e924118cd7e218c9a3a5f1463311497d630a843e5e58c826ad840e6a983ba1a183c60df863218986925da809e0f68c6631c97da5f488c230597aa68c8cc20f98bf23f1917a4414c171a18c160279aa60ee875a0df848e04d9ac24545a3b6ad9aa60ee875a1a19a3a1a19ab66a983ba1d6872a1f15a3b0df9a396adc40e6a983ba1d686860f1837e12584d65ea9ab65f1843e114979668c97d632084fa13f97365f681263308c266a884721b78fd619d8f2a36b911a44997e23298dd26835ab713597aa1259aa60ee862613e84fe5cd97da0498cc26a85aaf24788f56a8d7aa10383c610f84525e59a325f58c820f99aa211c4f4b3d291356aad1763f05aa70dc979610f83765ea86860df9aa63d18c6613783cd6a9c37a5f183765ea837e1259a7e0f24f471358ce90eec6860f197b60df83ba3d184960f383ca31980965f692ff12e97353d1c6860ee837e3d18c6613f83cd3d1c3ba18a97e233a84d65ea8c2e5f68c361a18de65f48f4648fc4fa5cd4f47049899e6908475379c37e0298c720f54d1b30d88c201d899e2388de233f4ceb18a97e25f686860f197b60df9a5e0f383ca5f48bf6316802e025809e5f59736276976a26792fe1a4923e36397c61be8d1930bd7da1a183c65ed837e32e8cbe33097de5ea84d669783ca5f48032025848a5cd89da165899e4bf462b5f686860df8c6e0f383d6018809602997365f48c2e330862930bd7da30e899e33e91323d18f5e05a812618ac4d65ea450319380160f843bb0ee84d60ee8cea11497d610f97963209aae37997c610397aa6ad850218a8fda3cc8fc60fa801a30b97da309911530bc4fe0eeccea11497d610f97963209aae37997c610386860f197b60df9ad200c8036018809602983ba02797365f4976a2308c2e1a497e26b597aa6aa9aa6694862a3f7898e2678f3a5f6910a3ab8bf232e8d1d6b5c2725f48c2e2308c824908cca3ab848e347877626397ca1b883e63f08fc63ca8f324199006238864e2a58d9e38252435f497365f689da26792416b4ccea11497d610f97963209aae37997c61038686)) (q (ReplayFast.packedGroup 6 0xdb8fde3ce900a07c97960ee83ae0e78c3e30c84120f697d90eecfde3ce900a07c97963f68f323f191264198faa118801a5df807205497ca5bb86860ee97da1428cc230f99fa103841a5f588ba0f097e21a3869634697c65da97d231587461d586fe1c0830a10fda222c38c8a32d43c35e5801a5df8faa01c8c3e67e841a5f5840e1a1912631487461d582de10f97c61c6868a38a976a0f08e0a2ad97d110fcc5236b8e023a09a0d0eec686006977e0db83ba5f88c5e10f99fa2f483e61b786e25f1838a36b8e021ec867510fc01a5df841210683db5ed83c735b97d50eec01a5df8c4667e841213d97b507ccfaa118801a5df807205497ca0e081f25f58c8e0ee97c60f183da67e840e1a1801a10f850a1be88ba1d1443f32383821be84f60ff84060308d4a16b43db1a1801a5df8c2230f8c4631297da5f897d236b88c63428e010f1cc8e0e0801a5df836e0eb8c2230f8c4631297da5f897d236b88c63418c1d0eec1f25f58c8e0e08faa006977e01c836e1d783ba0eb839e2f68c3e3118c4a103864219297da5f897d21b78272101976a00b8d164e243bb07c97d63239126419801a5df86861a2868e5da97e21128c5232d891e0ee97d20258ab63458e125f68e823308c3e33d43bb006977e01c88c231283c223797da2a583b33ab8e1107cd1263ea801a5df80720db8c3267e83ae103842e5ed84f622e81f25f6432f02597d107cccc21a18cfa0f0898e5f480965f186fa1d1415f0338405025c01a5df868a1a3976a5f880a24e2401b0ee843e006402311c80222fc40770cb832a017401b0ee840e057844e5ea97960f19a3211497d6320807602e8f2a3fd97b6025801a17940970ee840e057844e5ea97960f19a3211497d6320807602e8f2a449911a13f84fa5f6973630983c232a8cfa5f4891e2639a85006c01a02586f61ad40970f197b622697c901dc01a1aa844e0f19a325ea815e01d97b63308cc65f697de07c95fa02597ca0ec960e2278d4e5f943b301d801a1aa81f205783ba11497d61ca88be5879abe5f98e3e5f841f311387165ea401b5e583ba11497d6320844e0f19a325ea837610397c60ec8fda3cc8fc60f981fe1b897565f2801a33197de1698c5a136401b5f183ba103844e0f19a320ec8fd63ca8ff605797b600685ea08b923d006c44e0f19a3213697960ee840e11397aa0dd83c668c84525f58c820ec8fda3cc8fc60f986e25f281fe5d583ea02a913e3f58f2a3fd801a05797b616997de17985ea34b889608089e607c886a1ae87c50ecd7960ee84525f58c8211383c668c97aa057840e01d83b20f6875a1d797ca1ae88aa1f1409711397aa0df8cc233197da5f78c6602543db0dd846e11a8bea004801e0fa9a7219243b311397aa3a8812648f40970f685a602584d502ec3763f08fd60fa801211c401b0ec80ba5f1801a012803211383c668c97965ea83760ee840e0df84521aa97d60f68c822ff83e61b786790ecc0ba5f1801a047803211383c668c97aa0dd815e0df8fc63cc8fda11c8cc25f68c661aa83d902ec01a047803211383c668c97aa0dd815e0df80ba3f18f323f6847233097da31989c102ec11e0ec801a137803211383c668c97965ea837605783ba10380765ed837e0f983ea07f86de1b880165d597ca07685a65f78cc611c8fd63f68fde3ca8f323ce8ff644f900a1798d2a2258eba223875a19286c636883da31b97e1006d7960ee86ca11383c668c811e00697c63a88fde3ce900a3f68f3244f8fc63f58f2a4468ff613797965ea837605783ba10380765ed96f25ba83e60fa81fe1b786e21ba86e600580ba5d597ca076845216997d65f78cc634a85e63ae8896223875a1928bda3688caa3298b223bf8ae639290da466915d3a8c44e5ea8376057871611c4e0f3f795ca07f43b35e586ca0ee401b0ee811e012844e0f19a325ea837605784fe5f68cc211c8fda3cc8fc600686de6a8401b13f97da0ee83b211383c668c97965ea815e103837e19c867a1d68d9e36b97e230d86ca0dd83ea0069115137c4de316c3ba0ec844e0f19a3201d945d30accc65f746cb32084525f544df0f1844e68c84db05780761ae95f9135d73605780760f197b65d5825e08392f1113c4d61368cd61ae844e1d683ba11497d6057837e123803204d9151136c6ba0ee84520f1844e1d6837e1368d8e3198cca0f6803212344db1378e0d113c3ba13684520f1844e1378d8d113c44e5f186aa30a44db11397c61aa83ba10f979605780763a886ca136878258244db5d580760f197b6136847e5cd825e08393191b2c6ca1368c593a8ccd61aa83ba10f979601d83c65ed837e04f85961229a1213687965cd97ca148826a08b9311383c3c60ee84523634c5b5cd80760f197b65d5825e08385264c446cb05780760f197b60df9a4a57e444f11386c61358c291b1c3ba10f97960dc80761b286c65f8976a36882721924c2b057807650c444f0ee84525f5843e5e58c820dc840e0f197b64018f323f1844e5f28522) (ReplayFast.packedGroup 6 0x10875a008838a0db83c21e0877222e97aa5f2845211586965f885225f69ac614acfde4568fb20e9840e1d1452322e84f6147ceae1f64457006977e0db83ae3ea91763f59ac611b846a5f68cc604a84f65f7975615f95f9114c50e14b979611083f909fc0220e2801a5df836e1a98452115867619c8bfe3068d9e36b803609e97e25da8c4601e86960eb8fb23ed915a451912e45588ba1f187ce13284f63a097aa5f68dea3308a962a68cfe09f97d1146c442101445711486a6008801a5df836e1bd86fa5f2979622e87c613c84ca13d97365ea97da14b81f3330812607c9a7a11c443f11587563808e0a2e88b3610f8abd137cd5e35b8d7e5f797da5f98c8632f854a3af8d29114c6a600883bb12588ba1f1427f26388f9008c38a006977e0db96ee5ed8022103841210b97965f586fa323840600f8042032827e19c86821a186ae1ac8bfe3048db65da97e2136807a31183ae3ee8cb643e891e68890725f488c22a688dd09fd7b6006977e00884125e5840e1be838a10b97d6323840603280ce01096ee1468bfe36d86622c3874e2d08cb5008d7b60e2801a5df836e0ee86fa09f875a137850e14a97aa1268452148840611286a60f0878a5f5851e3068d9e19b8dae5f8867e3ea91763f591020f6802204a97de168975519fc01a5df836e5bb83a20e98696018807e01c976a01797d25cd81322ab82bd147c01a5df849a143838a0db99fe147976a5f7807a16883a65d58faa04a91763f58469148c01a5df8c0a3248c8e5f797d630c851d114c75a5bb802e01080ce03280c2148975636d8dae1988b0e11497e114ac78209f44df1d686fa0e2801a5df84de14883fa102844a32497d65f78c326b2851f0e2801a5df836e126851e331846e3f7915a3ec83a20e9868601e99fe5da45231be838a010851b1a9867913fc12a0f644df1d686fa0e296ee302866e36d8dae198840a5f8802e03380ca0308b0e5d59aca114c01a5df8c460db851a126812a11a8fde4568fb20e886965da830a0ad427f0ee86fa0e2827e1148c0a1378409114c38a1be845109fc3ba1be838a13f827e137c04213744ff0ee86fa0e28c0a114c6a619d427f5ed83ba1be84520e2801a5df836e101844a5f58c3213f97aa12686a619d86723678dae0a0827e09e97e25da807a1a5839e3ea8fae45d917a3f591023fe80225f7859e16897ca0d5975604a83da17987ea1f8959d008ccc631f802113fc3ba13f86fa162838a1a98676304848e1398d8d13fc6fa0e2804a137c6a619c44530e2850e114803e012840a3028681114c50e0e284de102804203086825d58c121468451137c50e3018c9212497de14797a90eed7b60e297960ee850e1499a3214a85225d597de5f2813e335879612443bb5e597b60e2801a5df836e5bb83ba45d8faa1a984de0f083a60188002001807e01e80725f4976a5cd88c609e82b60af830a0c18aae13f8bfe36e8db604c8b0e017891603188f226d8b821e1833219c86f60d444ff09e838a006977e0db99fe19f86de1d687820f897aa3f189e211a43c31a9801a5df8c465f88dae0f044df0e2801a5df849612c849a12d97365ea97da04d9a450f0c01a5df8c2230f97da3ab8e010a5cc5e006977e018807e01e80725f4976a5cd88c62ad82950eed7965ed83ba1a983c1135d7da5f78cbe33d43bb3f58fc20e2801a5df836e1b783ba0f88be2321801202d97de5d584d611c97aa335859604f878212444d70e2801a5df849612c849a5cd97aa04d878216584810f0d7965ed838a006977e0f08672135801a5df875a0db9aca113cfd63f0846e11a8be200483e90f0cfd65e597b60e2801a5df836e0128036016828209f827a5da807a0f0844e19d8bfe3048d9e36b97e231186960ea8fb23ed915a451912e45584da137848e13997da13f8dea3a08e865f988be1f344ff006977e3118a962a697d223e84fb2638cf9137c01a5df836e1a58fd63f097b65ea80ba11b84723218012049812a5f783e25cd9756137801a5df807a0db869631183aa3ec915a44b8fae45e8ffa14197da1799a0e22587e23a197ca5f985a630544df57e85a65f2880e0d29569136c01a5df8496126848e5ea444f006977e11384d71269ac9113c75a006977e0db846e6b243c3006977e3f58fc25e597b60db8be20f983ea00480b65d583c21d69aca0f6c36e12684690f0ccba006977e09e976a09f828201297b60e2867636e8db636b97e21a583c25f6844e11795d257683da5ea8cc65f785a65f2880e0d295610f0ccba33083c2114c4925ea444f006977e1a58cba11384925ea8cc635297dd113c01a5df836e32e83da5ea8cc612697de11a85a65f287e2203881211388be3b8834a56a444f5a78ee23aa87cd0f6c4e612343c33308cbe5ea85965f743bb006977e0db86de1be979610483e507cc126006977e01c97ca0db8faa07c847211a8bd6330875a1d799fa0eb97da5f1840e1a184f60e297b610b84125f5979632386fa101804219c41f33ea801a5df8072))) (q (q (ReplayFast.packedGroup 6 0x1b0874509bc01a5df8c465f88c3e5f68c4a5f480ba0e68bde2f5850e0db80a22ad938a26389ca5cd812611c8fe643e8f5e05882825ed856a15d97965d580b600a86ce09b82bd0a0c0ba006977e104820e0f5979502ec0225f1801a5df836e02e979615a8582167859a5ed97aa5f797561268cc610f8fde3fa915a4128fb244d839e1a1868a1a3976a5f881fe3088c4a30f82775f497da2ad83b107fc0225f1801a5df839e1a397e21a2976a0db83a6018807e0a597d25f684fa4e240bb14380225f1801a5df836e0cb97aa07f97da30f8cc212a80ba1a1868a1a3976a5f8827618980024568fde11c800600483a614683e1000c36e3ec8fca0e980020f84277006977e12a8c3e0db96ee6b1844e3f791764568faa3f283a6018800201f80720fa83e25f4973631e8c821b788c631a8ab64e289c65f588f60b089b60af895e2558306015827636c41ff0cb97aa143801a5df836e07f875a0a0849a5ed857615e97565f7812a3318c8638384790a0c1fe1df877a1d6832e5ea850e00897c6006977e0db80ba113868a1a391765da97e23ea846a0a583a507fc0225f1801a5df81fe02e86861a397e23ab88aa1f340bb0cb97aa006977e0e782823ea975645d85a602e97dd07fc32e5ea80225f1801a5df836e125849a5ed857615e88ae5d597de3318c8607f8fc23f1917645e8faa441853214d97e23118da20ea800f0038bf114dceae1f4453300897c6006977e1a1868e1f2852f3ab97e10cbc0225f1801a5df838615785925ed97de321858e3f091764498faa0cb84b212d97365f6877614a432f5f780225f1801a5df836e0e786861a397e21dd88aa0e897da30f8cbe33e83a6263807e0cb43a31398eae1f2439f006977e0db839e0e8806201f807a01c8c3e31197d25da97365f697e2272938914accca04d84ea12345231688ce9137ceae3178d1d11ac01a5df96ee11a419b15e8c2a006977e0db850e15d847204a9755064c19200c819905ac89605a446b3128c3e5f497da02889b24e244573a087cd02eccc602e44535f7975610fccc6150812a11c428302d85320db84520fa8bd22f883a20a0843d114c36e3f08fc645d917a3ea8fda0e88bd610f41f3125801a5df836e13d84f25f681f25cd443f04a853211c40bb14d8c8602e43c32e58ac109fcbe20fc427b5e98e0505ac33e20c402305a86fa5e586f65f2827e199866a1c086fe194875a008838a006977e0db96ee0f087821e2878622e97aa14b827a11497da3309ac63f78fea456904a3ec9136115973613c846a10f80921f681960af8ba204c443f006977e0db96ee5da807a57f86960e997e210697d6314843d11ac4f22638cfe3a087d9115c01a5df836e5f2979614b9ac63f6917a44f8fde4568fb201c83a610684de5f5445322e801a5df836e5bb84f611484565cd807216d846a3f7915a3ec83a611dc41a0f144571528309114c01a5df976a148807a5f88696115427b05a86f65f2827e1e097aa00888ba1e1878a194801a5df96ee125866212a97365f6854a0c2976a14897e21a5827a065809a5f48a9a1f68eb23aa8aca5f988a25a4430b024819609ecde61f6416b09f801a5df816a5f6827a12a9ac909ec16a5f6801a5df827a19b97e2311827e1d680220db830a5cd80721a9878222e97aa330812614a84750c2c02213c827a09f80220e2801a5df96ee0c2806201f807a5f4976a1ab99fe36e86ae1e188ba1f682be2e88b8204c86750c2c27a19b97e2008838a006977e5bb867211486861a5867a5da8dba22e80920af82b61f6830a2e88b8204c8aba19dc9b60654453006977e09e866e5f88c4609f836e0eb9aca3ea91763f5816a5f6801a5df827e1d680220e2836e6b184521dc97c919cc78609f428369e8fa905ac27e0a0878605a466f0e286b236b8679114c53a14b84525d580c25e542831e2827d05ac27a09f80220e2801a5df96ee0a0898e26c854a5f49736312807e16d816a198c01a5df84a66b2416b1d6838a006977e0db816a3d68f5645691763ec8fd60e983ae103868619e8c0a1e087725ea97ca11a850e14b83fe5e545b7047812604897aa5d584d23328562122428300884f609f87820a0451b6aa8fa90a0c27a09f80220e2801a5df96ee5ea828200b803214684a65cd86a61dc809a024867a5f297d25da8bfe3048dae1148d1e5f88eb21a58a9a0648aca1809661146c28200b97aa09e827e008838a006977e1a9877219e97ca2ff8c0a3048db6114851a34797963aa8d6e35597e63b797d65f78ebe106960617e95cd0a0d7aa09e827e008838a006977e5bb828200f86a61dc867a5f28bfe3028c1236d84521468d1e3ac8eaa3798d562e097e63b797365f781423af84a616d96050a0d7aa09f875a008801a5df836e1dc97ca35b8d7635597d65f997de0658ebe31f8cc614f973634a84a6452846e4128fe909ec27e006977e5bb804a00d828209e84961e0878a5ea84a612a97365f68196152c9ba2738b8109ec01a5df827a5da807a09f865e) (ReplayFast.packedGroup 6 0x5f68cbe30f80721d6850e0db80aa17b8ffe3fe915a45e8fb244a83ae33d868611540ab006977e00380265f280225f1875e5ea8586004811e09797b65cd84b25d5820e066840e10b97d632381f25f68c3e04880721628386143836e1fa87ee07f84061d180aa1a181b20eb9a5a3d941ff5f68c8e5cd96ee1c3871209b97d2276899e4b381fe4d0426f3159a2232d41ff3bb8b7e0d541f35d597ca00897c61d797aa0e1875a33284e6051848e00f84061c383565e4419b00497b600397ca00897c61d797aa00985865d5811e5cd820e006977e01c84b2097836e06683a630f8c325f697d6139844a4b5419b00497b600397ca00897c61d797aa00985865d5811e5cd820e006977e12c850e3eb917a3fe85e9047c00e5f280225f1875e5ea802616183861d680125ed801a5df852a04797da32e8c3e12d819a3ec915a44b8cfa26384e20998191066c0125ed801a5df800e5f280225f1875e5ea83861d6852a5f684b630f811e3048bfa13881360098586162836e06683ae0188266061419b006977e00897c61a1868e5f89ab2364402700397ca00897c61d797aa0e1875a00497b6143801a5df836e5e586e210480265d585965f78c860f98fc245d91263ea819a5cd852a04797da32e8c3e12d81fd066c01a5df841200897c60db84b201c839e0e986861a2868e3088c4a30f976a09d97e1009c0125ed801a5df979610480225f1800e5f286e21d797aa1d6850e0db819e02d85b20f88cd63f08fc645d917a3ea8f2e009839e18b811e5cd807204883a62f78029047c38604d84e212340270e1801a5df84b213681365cd401300397ca14380225f1801a5df836e04797e21a38c4636880121d6875e5ea856215685665d597965f780b61b88c860fc8fc23f1917645e8faa401864600282720eb976a1af83b9004c0225f1811e5f88da2006977e311868e143836e06697aa004979615c856e07c97de5d5812a11e8fde4568fb2402910a192800a00983ae2fc84aa31f826d004c19a5ea80225f1811e5f88da2006977e1a3800e5f2850e0db86e2190900e4518fce3f8827a5d5857e5f78cc6321801109ec12a02d827e11e419b00897c604797e2368801a5df868e00397ca143836e158855a15997565e597de1b880b6321864269c83f1047c01a5df811e0668c3e30c826f0f197d905acbda2f4836e3f2900a0f98396190411f2f8811e5f7827a6a4411f00897c600397ca07c97961b88be22fb8cba143801a5df836e3318cbe5ea97da0e1856213482965d580b60fc8fc645e8f2e05a875a123811e00a827217f976a1b683a105ac50e006977e0db81f25e58be200897c600397ca1b88cc65ea85625d580b60fc8fca45690423f1917a4018cbe5f684d22fa864205a868614741f3156857230a97a9066c00e5f2850e00897c6006977e0db819a07c86de1b89796156857215b84425ea97de5d5875e31f812a5f5847a3f78d6e45697da17f8fb212a830907cc1f25f785725e58c8235797d507ccbe600397ca14380225f1801a5df836e3218c7e5e597d6156856e11197aa5d5875e04a847a3f78fda456917a402903e190816a1a181f21d18d6e1c397da35f84aa5f983520cf88a255b419b06697da09e826e5f7427b00397ca14380225f1801a5df836e159857215f97aa5e597560a086e202d8fde57283f109bc19a5f6800e5f2850e00897c6006977e0db827a45e8fda0a097aa158855a5d5979602d86e20fc8fca456914209b432f0db863e00283ad0a0c36e1d784aa6b1427b00397ca143913e09bc26e3a986c20a08bfe09e42831b082475e98e11066c00e5f2850e00897c6006977e0db8d6e5f5819a5ea875e091979615c856e5f7975604a847a3f6917a44f800e5f2850e35d826f34a8ebe5f9424700397ca00897c635b97d60a584f606697aa1d7850e006977e0db86e210683e63f08fc645d917a3ea8fda0ea9a9611e868a5cd811e04a976a5d580920918185066c00e5f2850e00897c6006977e0db856215685665d597965f780b61b8841a35d83ee5f98fca3af915a4508d2902ec68638040130fc801211e400f006977e02e819a5ea800e12684aa5ed97da15a84765e5419b02e801a5df855e16097b61049795003c0ba006977e0db800e4568fde06697b61049796167859a114400f02e840e14380225f1801a5df836e3ec8fca442826e0a0856a15d857a5e597565f780b63318c860fc88b21b7800e5f8830a1d197da1a182960eb400f0db868e368800e0eb430b006977e0db832d0a0c26e3ec80ba103801a5df836e5ed84125e58706167859a5f7975610f8fea41291360a097da135830a5f88d9222d832f1d186861b395fe5da430b00897c6006977e0db868e3a195fe5f9976a22d83071af87450a0c0225f1801a5df836e5bb82825f8868e0eb807e01e80725f4976a5cd89ca22a86be14183090a0c706006977e0db82960eb868622a874509bd00a3cd80ba10380225f1801a5df836e2f68c460e597e209b976a09c86461b788aa)) (q (ReplayFast.packedGroup 6 0x25481f343181b3461907d066d16a432416b21882ee681415f2eb8e5a3be80263b1811f460918646740ab43191863df40973708e9101fd0fe3e7407b466904d009cefa008ce5a3a4401f0b59a05006c3220d240173268c962c3401339f800f38c8ee1002c382326815d000c0225f1801a5df836e5bb80125ed8026000849612684b612c97aa5f697360e18cca14a81360518792152800a5da807a1a2827200380160ea8faa45d90021928da213797e1005d6ee00497b6006977e00084b65f6849a5ea84960e18cca05184b25cd852a1e4854a3088c4614b8d1d003c0125ed801a5df800212d97da10b97d635280125ed801a5df800212d97da10b97d612596ee12697aa0e18cca05184b25cd852a1e4854a3138d6a5f98d1e1eb87a617480225f18136002976a1a2800e5f297de6858ebe5a7400b0248195000c02600497b614380225f1801a5df836e02a8002005979600297d610b839e3ea91763f59002025864a00783da01f409700080125ed801a5df800a5f5842e0e78fb2456912e3eb917a3fe8faa45d913a4008fd60059796009800e5f2850e00897c60db8bea2f9846e5ea858a5f78d2a17987fa6a6976a00080165e580aa080802600497b6143801a5df836e11b97aa161975608397360248136061818a13a898e5f68c3e33e407f5ea858633a406343f8f89002c0225f1800a5f88da2006977e311800200597961128c8e0e080aa00980125ed80961128c8e00897c6006977e0db96ee1b7870e1c4864209b900e5f4914601f811d002c00200597961128c8e00980125ed850e00897c6006977e0db96ee1b0800a1d186de1c3871209b97d2312807e0eb816a3ea801e09c91765da8fd606681b20f68d9216297a9002c00200597960e080aa00497b600397ca22f97e608b821e5cd975616880c25f78d921018ebe14187123ba9625000c0aa00497b600097960e0800a1b78062323844a025c4060308ce9018c01a5df80aa080802600497b600397ca143836e5f5842e30c80965f981f23ff8ff645691763ec8fd60e9806200180720f697365ea84e204d8185025c01a5df97d630c80125ed842e00897c61a397e21a2976a1a180aa0db8ea622f81fe5f4807e0e9822e3ec9736456809614187d9002c0025e580225f1801a5df868e5f8868a5da868600980125ed850e0db800a0a58eae31781b25f5842e30c83a63ea8fba45d90fa3f5900241c81fe3808e125f48c123678a96230864e238801e26383da34784e65ea41f322785e506ccc5e3ab829600980125ed800e5f2850e006977e323844a0668cb607f8e125f98d4a24797d22a5889e5f788c23128ebe237883641d904a411400b000979600897c6006977e1a397e21a180aa00497b6002819a1488d91066cea607c400b006977e5f68c3e00897c61a397e21a2976a00980125ed836e5f5842e025915a3ec900a44783a6018800a01f864e5f48be62318c6a2ad9aae32a409700497da006977e000979600897c600397ca1438fde0a097aa1628d8d000c0225f1801a5df868e5f8802600497b600397ca143836e1b8841206697d630c8c8200083e64568fc23f1912e45d917a3ea90060e9800a01f829619397d25f68bea13e8095066c0225f1800e5f286e2006977e1a397e21a2976a1a180aa08080125ed850e5bb8c5206697e622781b25f68eae3848e022ac8daa08b9736141809204c818506cc41230f8002179915a3ff419b00897c6006977e1a397e231480125ed841200397ca1b8868a5da8686009850e0db8ea66ac81fe36797d2312807e0e98faa45d8fc2400850102ac0125ed800e5f2889a02a401700497b6006977e10480225f1800e5f286e2009850e0db839e3ea91763f090020f8801618f416b32380225f1801a5df836e5bb86de1c3871218f826e40397d24518c4a047cfb60eb40ab00980125ed800e5f2850e00897c6006977e0db80aa5d5811e5e585a216197de5ea8cc611b8fda45e8ffa17b411f1b884121788ffe456816a00040ab00497b600397ca14380225f1801a5df836e02a97961b8841202d85e26ae83e102ac11e00497b600897c6006977e0db80aa5f981b24568fb206686861a2868e5da97e23a981fe5f48c4a01f83a610b81f25f541ff31a8ab638441f3314824506cc0125ed850e3ff85ed066c02600497b600897c6006977e0db8fb2402839e10b97d6066839e10380225f1801a5df8d6a5f68c3e0c286de0cb40ab00980125ed800e5f2850e006977e02a8ff645d8fd640e84fe5ea858a5f78ebe0cf8839066d7e23118da20eb800a192411f00980125ed800e5f2850e00897c6006977e22f97e60cf80aa3fd91763f5903a20e88323af86e25f7979616284fe5ea40ab00497b614385ed009c0125ed800e5f280225f1801a5df875e5ea802616285865d5811e5cd825e12c820e066840e10b97d632381f202a88be36440ab00397ca00897c61d797aa009858a5f78586004811e09797b6006977e5cd84b25d5820e066840e10b97d632381f2) (ReplayFast.packedGroup 6 0x2a74deb2a7852e3904de7397899d36fcb3e36ecb9a36dca662f04db323d916d36bc2ce13e8dab3888d8f23e91a119ed17e1f786792afcabe4644d6f2448a1135ac97a2674d5f026889d355c09a31a88dd2f8c9022f84d4f072805d352c356078c1da078805d19acca219a4c4b3888c4931ccc720ef47973c2879534bc87e0d241ff2358b8a07f864534ac2b22a94ceb33a91a5346cb8e0a48de22a94d0b02f8109341c87233f4d0304280420ad4cff39f8ee133dd1a20b288f9196c4d23e643cf38a865a0f3494f25790862534bd32cb8bd133ac4d227e4ccf3968e1a2b1427b09e84ea1a54c2b2a0896e25a88fe23488f26878a9d254c95207cc1f22a742e70b98c291e1c7862a74a0f3338a0e2284ccb24089f532ec08e2274c9b185810232c826a099896a026812e0654c9713589f1323c8d619189a2322caae4334c7b27f84d62b24c5b0b8805d314ce1a312ce5a2b34c470d183262224c2b1958285226cc6a2264c2314b8a9d2ffce122ff8e05305c2e20a149b707c894900ac02a26d4c0b3998acd2fbcf0a2fb4bf33c285492b7cade3904bef38c848d2b7cade2514beb34e8be739a8ed92f8c97a27c4bdf02888992f6cc562384bd7021808e22c4bd32e58bbd2d8c9a227c88c3167908919cc8c241a46531948671199cb16199458338885812d1c35a4d84ae72c78b45107c41e689464b10997a111ec3866a7436f0db95fd0dec37a19243eb0dc83e90ddc37611e48db23088d92aaca822aa49f72ea89f52a9ca822a94a9f2a08a9d2b3cbae3b143432ec83412b2cbae3b24ac72eb8ec12b0cbae3b44a032ea8a0127fcbaa27f49f32ea89f127ecbaa27e43ab0db83a92afd06240d4abb418901d23dd0fe23d49b345e89b12add17a3eb4ab345e91292abd14e4244aa34538f6d23ed16a23e4a9b45a91652a5d16a406498b46189892a4d1864234a8f4619015298d1863fb499f466899d278d04a44849cf41290bd272d0fa3da49c743e8f51270d17644e49bb4438bf126dd1122fc49b34418bf1267d0f22d8498b43d8b61257d0e62b9495743b8ae523ed0e22b948f743a8ae523cd0de2b948ef0b5834923acbae3b346973878acd11bcf1e11b45172d0869510fc37610f43830e08515238c8c623a48df23188f50f3ca8e36f41470e181450a1ca920a1437f0df83cd0f4c37e0f443cb0df83c9102c38210244830e18481100c38210043ff0e083fd0fec3820fe48b72a18ac922cca862af48af2a18ac5228c8ce262489f23188ed226c8c623c44930e18491121c386121448b0e184891bfcb3a1bf456721385650e9ce260e944c70e19a5510ec4c610e466728c8665223c97a268483f073883b0c9886a0d3483713a8e4920cc87e0c246f30b286f11facdf637b83951e5ce6a198478b1408f911e1c8d225947832da8bc11ded18e1dcd0fe425475f16d918d06cc902269894a06c908d1c5ca722f3470314b8e4d06ec1ba070805d1bfcb9a2988bc11bace1e39246e715c8e911b8d16239046df68d88a51b2c07a22946c721d83511adcb223288e511acd16a42046af3438d0230746970b580fe0c3468f3c7868b2e784e11a0cd223278d9519fce52457867b4668bae4658ec519dce662eb88123888ec519ccd3a3b68ee62c08e3222181d60fb466f3c2864119ace1e394466732880de2358951198c87e003465334e81d23b68b020fb464f167907905fc17e01746472a08aa1190cb9e16c463f240894d18bc8d6672402b00a90fa3d045ef0c382de1d145e72d080fe09a826604b8196026809225985e32c1830d174d0863e145b743f90d116ccb3e2f145a703181f5168d7ee5e1841a5e7459f4669099166c0d60379399160c82616043f32e78b3e0fc45973288b22037890228b894d164cd3e3b9458f21c801d162d7b265f841665345830f786f115fd14e3fc44072a1840515ece4a15cc57246042b314b8e490a8c2b20a8805d004c83e3c6801115cd186458456f3748e91159ce32158cf0e123455f2a08dce2a9454b219801114dc6be1d5430b2dc830914ccf2611a452f687916114ac0f203a805d148cdda392451f386815d146c76a4098503461903113fca822358a9d13ece5a09e44f7466902113ac28245744e746690da2b944e329c8b3a2ef44db418905d135d1a6134d14e429448f39a8ee111dcdd239244733879a01111cf26111446f2e7846b29f8bc9115cb0a0d2445329f97a5113cf22103444b3c4844729f8bcd110c87268144133c2840f2e78bc5101c2ae2b043f33c78bc50fbca5e28743e72109a050f0ca860f043e34188fa10f6cb9a29a8bc10f5c6ee0f1d16a40a43bb45a8f8101ec07a46543b32168ee22df83490ebce7a39d8c1d0e9ca8e39d8dbd0e8ca862b0439f2a18ab9046cd3e3ba4117045802e046439b3978e910e5cd3234d8c1d0cbc84a0c2c2ee0d242970c881ba0d14283466919509fcbae38887fa3b1427b2eb8e2220a8ec509dce221fe815d09bd186460425f4328e9245a9189091c6261a741ff)))) (q (q (ReplayFast.packedGroup 6 0x10884365dd4bdb2f68432106978d2f6cbda5de4c2f014803a0654c170cc8b812aec0621d345631588af211344c74358aba1a841471318cd60518b81302ccd61214bdb10999292e8d4a253986265314b5301282bd2d2cc660df4ae72e58b2e2f14ae32e88d0e37d8eb5291ce1a30249fb2d488f927cc12e06249b702780a622c49870188b2e2e58f262f144eb3bd8e5a39284ea2b14973261805d255ca1e2868b062de835524ac09202688b1248cd26240897a3258ac106ec2e206e42eb134895d06ec1ba0b883520d382ea25c48f732a89e23ef41cb24681ca285431f1e287690b8c31e0b88349238ccee0be48430c78c15146c316397851911cc80e0b384720c5902e01f8341102c8420d342fb39285723a7424729e8c9904ec97a27e40633c98061023c2ea31640631ca87361d08eee023937655294a25318a822c782ca04e8de25558b9e11387a62f284e22bc94e65468f6e189955a2eb8e2220486ee40b806223d8ae624080da54f8a5a4ad413b55294a20a48b1e04e92b62238f7654b951a3d190d630b8ae629f8bca1028b9e2ff824504ec2ca55294a20a48b1e2a0871654680da0c08f7a3df8c2e1679a1e04e8aa63d18b862d2952e2f28a22291953e240895627d8e22069955a0be93f5091c8d62508245102c40a2f2488f2e68f69146c626203851a11c46132c68b224ee440b2e78bfe645408f023840a1d0872a4dc935a2a08b1a3768e1e1848f261c58eca4d9936a2e288d62a790c24339a1e13d82822ab91623928e4e327888e4d788e24d18bb20b384e6240936e3b48a562e78d964de8d3a3bd937d238c3e60be8af64df844e3bd9379223cf263b2936a38784724d182fa4df88123998ef62b0937a3488b9e3658d8a3b48a22338888e4db46973c682f9117ce1e38694cd0ecc85207383510bec2fa2f18af22bd83b1116cdb239444572ce8a7625b42fb2dc8b6e21684562168ee1091d9122f6991d023c61210287421cd872a02394c20918b6a2db8b722e78bfe5538dd23c987165458eca54a82fa23f890254e8a56284845a34e92b25548a323bd99ed0bec2ca3878f261c595163b2952a2ca82fa4ac8a7e2f38aee2bc845a54e8baa289897a5c799ee23e8ef6428955227c8d223b6445b2858a120748d3a4fc8eba55442fb3c987165458eca54a8a320be953a2958bce67b8aee3bd8a1234e95510bed5160368a322ea897a0be90a227d819e06a81a651d93f2214834d0bec2020b28e1e2ca88fa5c596f608b821e5be97020208d09091c2ca3c987165458eca54a8bca2f185323b48a222bc8af64ac953a240897a09189f642883c60d693f20f983b25388ec6554424706781aa06994764fc88520d4408f3c98eca1c586122ca840a3bb87361ca8dda0a4808e52d950e38782ca2e28f461c08d2a4358c9e2ae8c2e0c082fa2db8b9e2ff951e6418ef6091823654894d64a9884629f8ee22bc8bcd0becf261c58eca5438f46430859e2f285323b48a224a99512085822625e8c8a27e8ce2344408f10282923768f263b287161848b2a3bb87361ca808e2e78bca14c8ed228882fa11680da0c08f7e6878f462488e1e52e445b2ca929a4ab8e1e2ea892d0becae20b294ba4a688d63d180da26d408f2ca8bfe6489706117892e0b282fa53294ba5db8ef623594ce644845a023445f3878e3a52e991e2358cae2389911102c7421cd872a3c98f722a08b1a18487163b2949652193565248b8a2358e1e0b2840a2e78bfe5298dce2a790c268791621a58e4e3bd8c9e52a808e5c684e6240892a3b09499102c7165248bca14c8ed2288929652680da2ea8902139907a252408f2279a86238802e023845e2fd8c621028d3e3624ecb2e68ec93ddcb3a29d8bcd253cbaa240894d1c0cb1a1c08aa53dcc7365274f6f22a85613daca6a2f247172ce871511cc2ce11c465b06b865a0d049af2e288d626b447320384713d9ce1e3b34f5f6968f593d5ccee3a54f533878e1a5ab4f4f2bd8bc524bca8224890c24359a1e1398c2e458830224b8e4d2aac1d6099492723a84ea39449232a0813a2aa89260c08f7a30b84e645c8921249c92624e84e64578e4d3d1cb8a2a94c8b2e289aa3228aa53d0d9d208799013cfcdda2e28d293cec8d61914f371d780213ccc5720084f2f2e38b925b94f2b374883739688362b34f0f3868e1e5aa4eef1d087360ae4edf066918a3a64ed72358ded3b4ca562f24ecf2c68dce2e38d293b2ca662f24ec720484713b0ca566774a531a584ea19d43d719d88120b2862638883d646849132448a5225b4d133488d892e9c82206898d90b0cba634489d10aec2c200d82b93afcdce3924c8f2c58c8d27fca563508d95196c65a27f4ebb3968ef609e4bbf2da8bbd3acc1361224eab3508a4b2928a193a9c2925854ea32338b8139ec84639dcd3e68549232488e4d38fcd3a3ba4d472158d463ba4e2b2c28355384ce1a39243230c881de0d14e0f29c97a5382ca665e94e070698cc926bca9e32289ad37bcb8a2698c8a) (ReplayFast.packedGroup 4 0x184cb2a1844d2f0bb8d2d346cb1e3464b5f2cb8b5d3a3cb3e1134e2f39987ee389ce1a2b349732878a1a24689710ebce2e38983ae0e58ee539ccdce0acc2b22a74a0f2e08142283457b386857a0084b6325e8b6138ec3260d1425f378825e2a94df7467826e008439f2cb8b960e745a337d85a2109843264d48b32318c1a3008b3622c839e0ab8e0137dd7ee667841665c443746f835a46c442b29e8e39107c43637d841e64c842a5e64db338c8db1393ce722e042c323188ce0b04e3b23188ca03f8b422594df710d97ba65484166604db30b78b0d2d7cb9622c47673be827d1d8c7662d787612d3ce8e2d38e9d368c1aa4b04d9736596020689301365c1ae06992ed237c8de2744d1357b95ea37395f1343d6e234996cd335c4821218032335464b0dc8649342cc061224cd72fe83d132bc13612049c73688379039c0e62718fb9030c0c20fe4c9b59d81a64c54c9732f8cf920ac80620a9665324c9ea6824c8b3d78159321c7062244c6732183e9318c3ea316ccaa278c9e23f44383324838127cc06a67e45eb01c99f9149c0b6320852617a9aba0fa43db2cf83d9090cd262b24083020824227c4c533bd8c5126bcb1626b4bdb3878ca239344372f6842e)) (q (ReplayFast.packedGroup 2 0x49f4ee70d4834e2bd8ec72dc8bc11f8c7ee1f894cd1b1c2ee1b14ec32e48dce235839a1d78a9d3aed2760d893812d5cbae0a084e62d58e252deca5a2f08aee2bd8a162de83453a7cb8a3ce4527108852513ace1a13a41ff2c581fd20ac82e20a4b470d88b4538bcefe38b47673968765) (ReplayFast.packedGroup 0 0xeef4e38362))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(2,26757124263),(3,17626477198519),(4,34276210359),(5,15903245291158),(6,25543126155),(7,25550470809),(8,13378874565257308),(9,13378805574973505),(10,276136600307031751799606276),(24,55673513),(29,6838640511356036),(30,196417),(31,219935),(32,27417975433),(35,6836922120737924),(37,13386914878256220),(42,174873),(46,17350255036469),(48,12530342776463),(57,5280754788997532676),(69,13766483845257),(70,17626476149935),(71,196477),(76,17209452206731),(78,11759150178277902),(81,4512023838819178667),(87,2292234781706977854),(90,49114783),(95,1894291770786889143430),(100,27425579149),(102,215893),(108,435270817099997948942344),(110,6838846670840452),(114,14321487258247),(120,3500961729889246852),(124,11583642247670340),(126,14179607584911),(127,1876493624525727752),(144,6886012574018337839),(145,14045796192913),(151,1182847719358516718100),(155,213885),(157,4477020783280695),(158,1182883750152150728217),(159,13449243308622391),(160,211839),(161,12252775786643),(165,21380014731),(168,3843905110712587398),(172,1182775522676795550276),(174,28501422229),(176,34011716291),(184,49888915),(185,12599998097555),(186,6038981728046451734),(190,1182847685964615170136),(193,25817600149),(194,29712019103),(199,10106306902647834),(200,27824827531),(203,25952075418),(208,10066995192540174),(219,10281334063778325),(221,10492234943714826),(222,10774259677816338),(223,15692245061797),(224,16447352950415),(229,8988677133927586),(230,13378874294450235),(231,64072388),(232,16797136956052),(233,34289608370),(234,10280715587439108),(235,4620675037673389218),(236,13286388870289),(238,215833),(239,15696548432516),(240,32805857940),(241,215863),(242,12392635386500),(243,17212682104501),(244,15691170269828),(245,4512334934207001),(246,53818001),(248,221983),(249,25953123990),(250,10351220965264902),(251,16383070511758),(252,129689),(254,12530342776454),(255,15829952975015),(256,15828877659782),(257,8600134121515673),(258,13287999485070),(259,67238616),(260,66976472),(263,8174891275718697),(266,27028959889),(269,26212376607),(270,23801450149),(271,20493313791503),(272,34274623126),(273,56722065),(274,66957457),(275,66433217),(276,109201),(277,15969948344968),(278,605581067188444294843414),(279,34139075191),(282,67221649),(283,129681),(284,4261370867760654),(285,6777926045398511669),(286,6133923488812677),(288,12805221734026),(289,16105367754923),(290,16103756617354),(291,17626478013630),(292,16105367754378),(305,23448924735508),(308,217935),(309,196431),(310,222017),(311,16868142848172),(312,67221705),(313,7444104811786046486),(314,4477021460683864),(317,211767),(318,13449243309403679),(319,6128983214411520585),(320,213819),(324,3428939870916075016),(325,13833995626641),(326,4406369501080095),(327,2292234987865408062),(328,6777925770110085685),(329,3697732239499279),(330,3500503712831706249),(331,193365),(332,57770641),(333,25813921941),(338,34426681015),(343,6129301867162806804),(344,34291942078),(345,34291942071),(347,6849983639571445813),(348,195449),(350,2310320030674368600),(351,217903),(352,10915890115400214),(354,1755617073034107052073),(355,34274623129),(356,17626477198511),(357,11548799724179985),(358,3608941865172476425),(359,211791),(360,4295601049061874729),(361,7261679217876618),(364,67221657),(365,219989),(372,168729),(376,14870156486792),(377,3754186338160685713),(378,10280714513697293),(379,3897877869583739016),(388,14595412521561),(394,32928518309),(395,1811209853241334725680),(396,44124813),(399,5912387943879447048),(400,67238553),(401,11969020535539732),(402,20217631100425),(403,171849),(404,4620675241012720785),(406,520199608483264574796822),(408,17626477194911),(409,5912985871642284561),(410,6777925766079606313),(411,66976409),(412,1804295017032847876),(413,26268053304887),(414,13418388399125622),(415,1182883750152432037950),(416,17620149526121),(418,67238601),(419,129737),(421,66945695),(427,8918308121838754),(428,215881),(429,13238136269738537),(433,24607800974),(434,26336756530224),(439,25924439669808),(440,7498501710496714840),(441,13273321179768924),(442,13238136269221943),(444,10915272581729305),(447,105161),(448,2183901960995908116),(453,131273),(471,195413),(472,21586252686378),(473,26267918565943),(476,219981),(478,195405),(480,56729803),(481,823091510587501315481448533),(482,161567),(485,34291936927),(504,17479191789115),(506,4602590134462153890),(522,6767929773030943),(524,34283548319),(525,1182883855705551450174),(526,25144671886),(527,25144671889),(528,23932512403),(547,67213969),(550,16863704746628),(551,14595962014340),(552,16108059989642),(555,16796599290004),(556,17346891974297),(557,16797136160916),(560,171853),(566,11406618723912196),(567,1116585389422719347036292),(568,605618015213880818571821),(570,13449243307596862),(571,25543128217),(572,7498148007314492438),(573,10316250283544616),(574,7588219999861902358),(580,15971963998856),(584,600867923232154303364143),(585,1182883714760827777086),(586,15147331820165),(587,293118359199330689163209748),(595,558200063828146558086152),(596,548755403131451269744648),(597,8388202041261710),(599,7642263195390348310),(602,15970888681608),(604,2198916836179791387780),(609,98985),(610,7516303143849202714),(615,7444245549811274778),(617,5984022775561750540),(619,2093475991198667276),(620,7083676930625537058),(621,15147331832453),(622,7173748923172946978),(624,199535),(625,10774465836246546),(626,207631),(627,208721),(630,16245767637132),(632,185127),(636,10280714513697289),(637,11757088458443790),(638,7588219999860067350),(639,17623378911407),(640,11759150042745870),(643,4512023838823888015),(657,13449243308358715),(658,16383072375950),(660,2310319755110411801),(664,213805),(675,213813),(676,213837),(677,215861),(678,215929),(679,11970670340647492),(680,217873),(681,11970670340647444),(682,7332597994431112),(683,217933),(684,201581),(685,201509),(686,14594480892056),(687,195387),(688,13449173917031486),(689,13449243308649582),(690,13449243308645438),(691,13449243308649534),(695,910662335332033865887814212),(696,17626208783061),(697,131285),(721,25809665553),(722,16310720352421),(723,26130613856364),(724,14592727389828),(725,1951520241139921339317270),(727,55937172),(728,1016519721563463126084),(734,15146109706894),(744,12806297546803),(745,2364610982135948131857),(751,34416468171),(756,67218128),(757,15147331818117),(758,6777679131877600809),(759,15695473642133),(760,11759150178277961),(761,17626478013678),(762,17626478013647),(763,34291940535),(764,34291938999),(767,33887201460),(770,16448965138603),(773,2309813579510258934922),(776,13272492107934276),(778,147315368538553383839426681022998),(779,27431622797),(784,199475),(785,2346201994620342971534),(786,13449243309407287),(788,26267918594622),(790,10386619027722280),(792,970295055908914351622),(793,10351839440555526),(796,14595961211524),(798,605636479688402410175502),(801,8950050331381406),(802,10312046829900804),(803,997784500822728020500),(804,6597182546201040399),(805,12814753958238252),(806,1903479536090854473231),(811,12805221734029),(814,14595962014345),(818,11757088458445326),(819,13449243309437550),(821,6556273527836837),(826,13483184410629134),(829,3534680502528812543513),(831,17626476149947),(832,3609223354269110916),(833,17626476148383),(834,15897598187146),(835,4582918412333514799),(836,4547100727991107624),(838,23381421615641),(842,1182775522676795550228),(843,34273574554),(849,9024755793232559),(850,917894696594268122326148),(851,1912738514860599219332),(853,16864778488461),(855,14595962014349),(858,3811453721503374023194),(859,16383207118025),(867,6903672856501586966),(869,3717100012785647119),(872,1589271337288258829327),(874,3534842632115397881366),(875,605636533169198143663647),(876,8986886527348377),(877,57782477),(878,110797),(879,105113),(889,3811507764698901149210),(890,605581067611344493128260),(891,1071499419523797518348),(893,13484427681523804),(897,6019629290724015633),(898,109261),(899,109257),(900,13238137075853400),(905,13449243308651070),(906,16999253881998),(907,26267917517371),(910,25140472974),(911,17626476158654),(915,8916792662128282),(924,1182847685961388698180),(925,17626461468335),(926,17626462254767),(931,66421401),(935,11968745252885012),(936,17209452234394),(937,1884816544813447918101),(938,14252499361422),(940,16103756617357),(942,3104046139125815320),(943,6777926045398511701),(944,1182847683898861982267),(945,56729755),(946,131277),(947,4512205833284116),(948,67221711),(949,1071499419523797520908),(951,12006477221910620),(953,27967176334),(955,4545198019899851288),(963,8951423499038292),(970,1182883855705544096821),(971,14595942314077),(972,13273321448990812),(973,12006684053792860),(974,6128138514198729236),(975,1182775520751707777556),(976,4620283118937499665),(977,11970669802986004),(978,208749),(979,67221655),(980,8954172278895223),(981,6849983639563835949),(983,150285),(985,4512205824618004),(989,67211921),(1001,204577),(1057,217929),(1068,196383),(1249,3716535675418321423),(1513,109264),(1662,10280714513697284),(1665,25550470806),(1669,17626474052795),(1670,31998186126),(1671,213845),(1674,33073499286),(1675,57774737),(1686,203557),(1687,26486067365),(1688,203589),(1690,207629),(1691,187149),(1696,28506688165),(1697,27432946341),(1699,204595),(1706,199463)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24392,get4 s24392 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24392 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x545947617c817103bd0264688a9a386873e1c9904e2cf902646883c62a6919e09b8e5a2018e1a53091fe480952a50782ce1bb85823d5866a1889476513951668b8a7603b8b720a1903d3d9cf864dc4ec30d88ec23db8f664af8b3e36e92aa3c48ae61c590093d9cf6e0f68b3e3b086a2424828a0ab905e29d844a4108f6653341730f68b3e29d80fe315826a179891605c89ba3d98dc9424cec23db83da2cf8452417908f3dd8a7603f85e21158966315809a35f8269420c17a315505f1129552417953541fcb1a2e38dce1ba85720e6466b2c8866940dca6e09a4f6f3b0835e4df935a3df8e1e0d7836249c936a2e48f121128ae63dd8b124dc8f6e4d94ec31a887260d783624df9272403935e3c48f7e1128ae63dd936a2c490363b09365301d54e54788d654c432b0ca8c0541dcf121c5507329a97a5098c0ea3e8826141bcdce0e6506b29b8261410d7a64108bcd413cb1a3af501b5458a2654e500b41392b13ebc8d63eb8be13bbc92a0624db74028d3a2958b6a2db8a122c08ed92f8ca262f846a31a88db63bb8b3e36e9495157cb8e1574eef36d835e4d54db741c8b9a36d901a41b83360d78eed406d06e40690722e6906a36dcb3e36d506b38286fe184906a0d8835e4a0507341b86a20d892a941bc6a2080906e0d7904941bd01a1148dd241c83da0d7937241b937d41cd01a11486a2374953654a906f2e38f8941ac8063ca504b54c92ba0f69379406d04a0d886a22258f123b2874a2cf9019419cb8e0e6504b225900e1f3501b11292a93dfcf123b246a31a88f7e0d884524a54f7f3df8b921a88dd23e2901a0d884524af501b40686a13dfc6a20d884524ae46a31a8878722587cd1a8c6a21e183620d792b2545949e55393722c88b922cf8f7e11295511e1c6a22c68b8a1e1835e4d593664de8f7e3dc937e387900e4d647871a8878641250632cf84491e1cf860d88b3e1e1904e112905f2c694ce39d9521413cb1a4a98e764a64787373900e1e1504b54794a637682b23088e1e50987325324787548873230894291a8c6a21e190370d793711e1c6a240d83623e1835e49c87864df5047234896940dc35e4de46a31a890362e483624ac949e3dd8dd23e290433c4955140dd54e1a8cbfe40d83623e186a24a594aa1e1cf123dd46a33e183621a88b8a2d0871629c8f124af94ce03f8e1e1e146a33e183620b787321a8503f03f85f23e882691a8cdce2e28b1a2d087163c492be50a80fe0c3828a2a984c61a89a1e51691621838e4610b84325ef50372e28b420d892ba5298a763dd80fe1e18e1a3c4955d3ebcfae40d437b09c837940ec8d640d502325e902140dcb1a2e28a9d40cd86e5f082066334adf2c88add221ce6a3c18d3e2218ee140bce1e0be4f572e48f5537ecb920e64c1f37e8df23074deb2c68de940acf1e3b44adf2a790ce68790864588add409c806314502328a89f5381ca3225e8e0539dce1e3dc486f21b8f1239d501f2cb83c13fdcdd23fd501b3c48ae5405cb2e24a8899403cf12152411b38c887a046500b3c48ed13e4c98a3e450073c484e1400cdc20e74fff0a4825d375c97a3754abf2e48abd3fecdce3a4476f3978b921db4faf13490cd38dcc0e3068e363eb4ff737396a134acb1a34a4c732ec83163978991029c0a631c4ff33548ed93fbc5ca5d34feb3868e66207867d380da860e74da73698e022fd8e35032c3fa0ff80ca005489b2cb83c22268b5d3f8c35a4c24fdb2ca82c60c0455f2c6855d3f5cbfa3048e013eed3c623593bd003cf1a213800d39ecbfa3048dfd13acd2613a4d4f38c8ee90b6cbb20b64b4f3c58e792a5cfba39246a31a88b4d06fc1be35346a30e4918a2a586a12d3ccee2d34f2b3868f293f4c8226364ba707e8ba5238cdd223845af11f85ad075cd420758a1916ac47e16a4c233288b8a2358c213f3c8466854fcb2a68e113d1c2923768f451dbcabe119876d2afce5e3d5476f2af876d291c81e2914e8b2118cfd26accee05589a9264c26e6878b922c68dce2a789923754c6f31b8e01264c9923a24fc3119876d3efc57239149132ce8911394cb2a394448f3c2848d3eec5723a24fb73878e1a5a94fb33ec8dd237396913ecd69a37696d93ebc8ca2a28b0d3e8c17205e805d308cb1a3084c071978285131c4c63d14b4b2fe8c0632d42870b482850dfcb4a0df8c6e3ad4f9f38682b13cfd82660684b660745e32bb85e1315c96e2598c560ef4d3f39a8d3e3c18ed9148cb1a1484e5729c8bc1375ca822e28989372d1fe480805d26ed1e2477805d251cb222e488d637381f307c89450decdd6372837a6a389b91e1cb1a3768f3e392828a458830e6878b061e14e473918ad63954f8f3868b92374815d379c8ea1358139308cc2239542db0c58de503bc2da03b830d0accb222e288d637682b13e0c7ee3e04f4f21a9a050d3c34e0d48b723d34f8b38688060574f873738b1a386880620d4f833868b8a373815d3dfcdd215e4f732e48f6f2358e713dacb2a0a48f3d) (ReplayFast.packedGroup 6 0x1cf8a064ea846e0d99305281d43e3bc8efe28193b211b8d3f0d9930d281cb9e2818d3d21ecef2271943e2e7887a3bf8e9e56085b23a8c35e4ea4e9f21d86421d2487b2258c821d2887621e93b20d79589320cb9e3bc85b10ddd42e0dd874250f8c5b5158f02514437731683761cd943e3be8f024ea96562208c630d79581316d3ae5948c5a50f8efe59688820d79585316cef227143773bc8376271cae6018437750f874a3be8f0221e965506dc12a15089ea06d8375192c426320893a30e8c5a19240b71068c8202d8c6109cc27227149e332089e13a5ceae3f58d1d35bd2b6055952d2efd29637492b9293cb3a2938bbe35b4e57395898d39dc1ce1b1408f0238b0d095c90225e82562694c7b3498c7926ac97a26a4e6f2c688373738e1a20d4e6321a801d0f3ce6e0f34e57430859e2f84e4b3bc8ae5390cf222f242a307982a1334cb223738ed520cccd2228478b1e2883138fc97a0b690c1329cca664b842618f4ca70e3843218f49e30fa89e23294e2b3bf8e1a23a49272008d263bf8e1a2494ceb3868efe33a451f2e38dce1474daf3c5811934ace8203b49fb3e684d23e58bb224081ae27e8a0133acdda34a438b36b8ce90e1c38a0e18799203cb8a34a431f2038ad60c5831d389c2d60d14ceb33a95a537ac14207d4daf36b95c637895bd36bcdd237695c134bc216082972d33acdce5684cdf12b9939336cfb25b796d6378969532cd74e0899805302ce1a148448715284863028ed926fc9be0644c73211856117acc3e12f85e92ddc2d638e4ac734981aa33a8ac5292cf261c5465b2408659281caf22f149df3c98ec920cce5e3f045a71988b7e34b43e32ec90a242a88fa0f88a49006cb3e0bb8e3221f8d2e20c89de0068b762f08b0e28185a5033c0ce1004bd72e58bd62264c4739f8e6a1f248db26589362364c2b2cf8bcd28dc9ea28d49db34589d90dbc4aa0db49cb0d892ba4ad80ef3c080ed043c03e00c810d06dc1b62728fe50eacc320ea4c233be89052f6cf263b4485b2168561074ca5a0744b7b22a87492d6ceba2ccc3660d792c1010c04201281f5124cf262f3413f04f8491025cbd24078ef20254ae34628a9a413448304f84812b5c3160b3880e0d04acf02f810a2aec03207d4a0f2838e29101cb36101491b3c68ae507bca12286891a07b448733684852a5cfba4f04a770b58c4627741d30748b7a2da8b722858b060d14a4b2d6834127bc8ea1358a01277c2d60d4425f378825e2b5815d267ccde12249932ae8749215cb222f645932158591263cb163a7492f2c9892d248ca26248497f2eb8dad254cb1625441b328981b119cc06e19c494b06981a25a347f71fd87fe59b49073968e95164cf16164482f20b8c5122dca8a3a8485f34589dd1facd723fc46a332c896119fc97e292466b25f8ea9194ce322138ee9191ce322138e3d18fd7d6658841666543a742c83410e5ce6a3c18ae21fa83a60e545f342886b217445af0b4829a0c3425705482550e8c3a222d8b326a143af0eb8ee1157c28a0c044f76aa83e9123c85e16b445b386867d05cc46e05c432b0a68329095c25609a819e28889f5104c4122bc848d09ed4aa0a4955105cc172541845a0f68279116c17253d827a2cf845205c8a7e11284f63ed94fe2c6845a3dc94f1116cb3e2e480fe2c68dce3ed8bb252c950a0b384fa30a91a2327845913dc27a2cf844a2e4845205c82de1cc84f617c855e53c45f303f830e0a294fe3b38e1a54245d32408a26252455f53f940e54288d63288e1a37a44f709e845205c87263ec427b05c827a4d8433b0c085d218f427b05c95062ca81722ec8a7e09e8b9a13d85f23968e1a1578c520ce8dce2e38a8239c8a9639288d2338915e274897626745f33df950913dca7e5e9817253f427b29f97a605c94fe37384f617c950a396827a52c45f32ca8f121c594b253d8e7653c44f705c8a7e5e994fe3738b2a0b18bb213d900e5428e5a386855e3148ac60ce8e4a3488b8e2a0915e45884e6267899223f897627b8a125b1455f2ca855d13dc17229f97a653f8b2a5348e5e13d950a386881e2b3855f4688a9a3af44f729f97a638c8f122f2871653f94f62db94f231c86523b6909e53e8d222f8445b2a68e410decb8e3ff41730d880ee4ae836203b835e412937a1a8837a0ab954e2e28b1a2a082a60a28b3e2638bb21128a7e5578e1a201872653282ce05c80fe31588fe2d5845a4308c9e411864505cd54e48792161a1951e05c83c31cf94250dec0ee0d7937a2cf8362412898e48792161a886861cf872650994ca1fd9062114955e5538172423951d05ccb8a2c68a820b38e1e2ec8ca2308866a3fa845a457916224184f60a09a1e1bb8e263ce8e620de40ef0d783621a88ec240991a22a680ee49c8b3e3e192b22e587260ab83c2395929a37092a62c886e903bcec240991a20f18a9a467826e6878e5a0d786a21148f6636f80ee0a282a60a6855e54a8f56513872653082ce05c85831cf941d05cd4c219a8582)) (q (ReplayFast.packedGroup 6 0xced28e19083390fcce22387965507fc1fe50d4397515846e51583063a3943e4a383624f343074f384924a341ff51581fe51685663c28e6a50f86620c1846e2d643072fc85661c987c507fd4560e5859a16283f20c18e76510928e036801a0d9943e3c8871e2b981fe0ae97721ca81150c1c59a510858a4f3835e50f8f222b9871e0c1459b2478245162c3f24d343cf37c83cd0e5d4562e78f1e16c934e515858a11b83962cc458b515839650f871e515943e3c882462b983072eb81fe4f382c651494325138e1a0c143970bc942e006839650f8f22212816a2b9871e07f82ba643881a50e439711b8395145cf1236d44470ab88ad0c2cb3e1114307376892d091d4420c2858a292943e091836200693ce163801e51687de1a38a7251494565e98e6e5134247292801a091928e05c9451091ca4a4f3928e05a85161bf82460c1458b5108a4a510945241d9442162868e515458b50f86fe5168e0e511943a3e0944d14bc2d60d2834607388890c2c30a51045132c68dce40b430b2ce851250f801a1c5868e29c8f1251497a62f0934e515945a2ca944e03b88364f387de1fe830a50d45132929441124c35a4d344872958491095c5d20348255104d73632e98710e2ce2220989210e0c4e643090390ddc3163e48ad50d5cdce3eb433b0d9934d07ccb162358a2624081f10adc05a00e82b622643333498a01021c08634041b323581b1028c0a222741ff21e943102ac052016833222d401b00683763bc80aa225875216c8b9e31640ab02a943d046c35a4ac40ab00683765008ef2514943602a8e8e51494022e784e25108ca22f28a222b9944e2c68a8250d8e1e4d382ca038894e40a944902acef22b9944e5158dce1c589de5109446215852e40e401b0068ef21a280aa1cb871e006856651483765008ef251694324d394423868ca22b989de513887a5118dda2e2870102ad4520068ef250f8efe5168b9e1e593ce0d785b24d3401b514801a50f872e0ce942e0e0871e0dd8ef202a811a10495860e2963e07f83550e2d43e17f8d4229589fe3648a4e2d28c4e2778d1d046c01a50f833a50b872e0e080aa3bc8e321a58d4658f81fe12140ab3bd871e36b841256280aa04643834ea93ae3bd8dae4ec433b006943e1cb83765008ef2143833a4ea93ae3bd93b221386960038d4e4e08b6e34e853213881fa365927604588ba1668fed0ced4520ce8382006943e3bc85120e2835638c884e3ba8d3a0d69301144cef21a5884a144830a3b445135908ef658f438b3bc958655e8ef619195890e0c01a50f871e3bc84125148382561957a3bd8a5a56285122f2438351580ab3bc8f762b9871e0dd94023bd858a51080e250c829234680aa3f6433b006943e1c783765008ef20e08ae63dd841207f961e594964658a95820a48d1a2c780e20b180aa0c041ff3bc801a50f871e1048f762238ae60dd940207f833a0e241ff588964a58b96360a480e23288a2607f433b3bc8ae61c783765008ef60ce858b5938532144cb6e003433b0b18f7622394420388ca20ce8a26511433b2408b2a0ce89463a9438b561957e0e2957655c8b8e28988d60388ca22544383006943e1c79452104838206b8da1104c16a1f54383279850e1cb83765008ef207e84120e0884e0038b6e14492c203585ca138811622e974d144d4020d692f6138881604592fa0389751121d30a0d69585104cef215283830d5958a3bd95850d5c11a3bd8fe1046c35a4c3401b3bc8866152801a21f873604688962d687261f2411b3bc8a7e30a8741006c3765008ef2219811a50b85c638c88963538ee234e8b6e00687361ff846a07e861e36598c9006ce323b88b6e1388b7e3538d3a500811a50b85c6121854a22582ee11a8356187801a2b383821d5871a14486aa166858a1f992f50ddcef20dd84121ca872250f870a1bd87362198c4619846f72fb86f5219c8663be8efe594470b0dd84121ca87321c2943e1d0d4523c0835e4eb470b50f870a2fb835e4ec470b50f8efe3a8441310487421cf870a1f648675958f0259647375608f02561470b320841351484123bc870a219965a3bf8735219cef23c08737271943d1c2c70a24680611c2d452104943e3c09455104cef21048ae626444131cd943e10486f75148efe516441310483773bc89c60dd873e50f94523c08ef24d394562e7846a0e5c3664a343775148ef20dd874a50f8f0219094550ddd43e0dd8ef21cc86f61c28a063c08efe219939647091c64eb93b21a38bea2f9939a4e88d220e593a63768fae3b2939d219cae650f8866593887e0d7957d219d43e3188a2221982920d78e4a3a78a7e34f4e9f21f8be63488d3a1a38a6655e95723959575219c7de5889626219887e2f9868e2fa960a55a8d22584961a0c582c61964e4b596887e5614c632f28b9e5154a0750f8ef258793aa39296460a48c625958efa5948b9e1a3962a2818bc9318c87e3184a072958a6658e96323498e5521ec292513437750b83763bc89c650f887a) (ReplayFast.packedGroup 6 0x2db8856374811a4fc829226480621948bca13893ca35693e6328991d046cdd22db851a14c811a0a488aa0d6990a2058835215c8262db93f60d685324ad484b246882520dd29236b9299209ce6a39f87cd1f2ce6a2098756541872a21288361f28b6e3c68ae65099556547937a03882ba2ff954e0a48dda5db8532045484b39a87565418b6e3c684e1209ce6a20d8756209950520dcb6e16c8e6a1d58f1a541482724689911f2ce6a52947870d793751d5ce7e39a87851c6d3fa0d881724ae46db1fe86ca31246cf21a8d491a8c95a32e45cb54184bb5578efe55542532d98aea0948bc112ccaea2e044a30868996172449f12884b212e849e65144a31289842126985d128c4a212d982d1a4c9f225088f513fcb1613f46632be8a0a2e045cb172893669890b628d45ff373903911dcb8e11d40ef2e480ed07ccb8a07c45eb2cb8bd5172cc3a23642731a48271163cef6333456f2e79029052c14a26745073868b5511dcb1a39c44472ca847510dcf0211d42c33c0856d0adcb8a323418b2e59015058c0723d785e901cc0722668212058410730f89f103bca2a26a405b09392b9014d0722e686fe23740473bc870900ec1060ad921247e80ee0b091f6111850647c803a306805a0148c0201184363c98a7e2f48dfe0628dc9141ca4a03b444747d922200e805a014804617f8446372872e4788e1e0b3838229291f10e0cb1a2a08baa2408381111c8c63708dd237391da11192010b0c2c203bd1ee04182b648480ee488410704185061e991ed141c2b62e78f1e0d785b246f44432bc8be50adc106473816a14182b647b8f262b9879e26442b74848506473844223188961d285ca0c988961d486a20ad858e48a803a01680520118612478922237287fa20d444347384422c288723c48cfd163cf023bf926d110d1ce11091ce0c982b64848e362c48b2e16383e66819256494925a1f783f1163d2124738e362cb8b3a2c483260ad850647e8f4e68187de16387de48a8f0200e805a014804620d8dc9163cbaa4729266493924a3d4926249b8a820b28d2624088fa4688e29141d1ce0b581061638b3e141458f473858e041c106479450705a8e3510acd2620088e9102cd062c284410ecc80214742c32e685321b342b72338a8a2e78e4d044cb8e198410b0c98409041d2120418f260428ae62778a4a47d92020418c2a2888ae63a38b3e1cb811247386960ad411347e897a47c92221a287c9042c1063c991fa3068c02044810a3dd888e14c8a7e11b8ae62dc8bce37f8af647d82c248b925e49986960ec832e0d28e5e49a92463c387de24842c347c818b2318a2623599de3739221042d1be10a803a011810a1b3810647e8b2a47d8f262b986ce00e805206288c6016804647c8dca46c88d628980da5cc820a159411304181121868435044c4360b081062928f262b9803a0118a7e09a806204442c300e81063c98ae629289de0148c0e3008c2e062860a29f8506366806232d420f2b8906d041d21208391ee0b08b3a231803a01688ca014804604189ba29c868e17f8e1e25892223728c9e2e38b1a3978f021aacdce1b846472e590050b0c2c2041442b231803a23280462ce86a229c8719041c8c600e88ca0118b3a1a88a72259810668b8b9a112875647d42c32a288ca2d0842a36c922a1a386ce48886aa47d42b70b58e35083d1ee47e91f20b0890200e8052011921246c86ce28b818a47d897a0ad922a3bf8e661fb8e2e38686aa46891a624892221ac84d24758f1e16589f6474819e17e864204291be40c80da08397410adc6ce3c482b619b864646f42b747d921223192223c087ca2d7839e17f86da0ad47cb48892122318c1a300920237f88d637399e10b0c8c63068c0229f82c23c48bd2484920211b922237f8f0237399ee678906624c8fbd0b0c2c21d5d21248a86aa11b92211aace2e467826e3bf88c600e805a01480463e08b92008900237242c3080803a016805201186aa46f8b2647d921248a82c23bf87ee488883641c8dc91d0c7ee14747370738e251b3c8c600e88ce01486cd1c7ca6e06089d91c6c106259470b29f8c291bdce1a24846e33a4826e1b846cf2e68a6627486ce27546a323188ca2ce8a721a846cf3458185166c59a653993e12798351aad1f60f691b11a2cb922a088d62c582da42290c22688e862a746633788275193cd2606a975d17cc8d62c78e562f882fe17c46470d991b118ac2ca36a86750decb1e0de42c329982c117fcb9622c45cb2d786ce0e744472cd84450f7c3de662459b16684b212999a1166d8661269851162c4ee18a409f02786d20f242bf0af802e2ae456724088d625e85d219389f5139cef63ca42572ea8255124d722262425728989022a08b8a23588f2139895e2a4907a13482550fccef620d41ff515846e07f439746984d22f8433b1138af60f941ff5158f1e515839607f8b9e00686420ce943e1a5844e0fc82462b98af62c483e640a934e513944a516943a0b28a822ea89023638675))) (q (q (ReplayFast.packedGroup 6 0x21a48b74ae836254148af2e489051b4c0d649e46ab3708df90e8c3a24f892860d993450e8cb46072d2a20d7927106fd2ba4fe835a4de41834da93ea0d692a9053c6d61b483a104fce1a39686a9017cb6a07281be0178fa209884ca053410b183871e1bf8d16060810a22b9a821428982073813d0dece5a0de48b31d785fd025ce5a40780963708fca46248af183818241a41332a18131035c0d64b780e24c840d703680d6577489f3968e5e5ac489b3498a2a06a8de5223c16a1d246e33738ca21b848832c889f901ec5be01e46570a686562104673265867121fc6061d1487b183818240d40a332e80a213f46af30786ae3ad426309882651b7c6de1ba404701181710d4c35216c47971e58749021c08617a420f2e3820d21cc49e25c44a33098c9501bc06e1284163048816101cc4be01c48672e388650fccb1a0fc449b1ef8499110cf0a110475701a875521ac01253f405329a8051083cf0208345132e3851101cc12201c48673c0906d02dcc3202d485f3178e95216c54232448530348ca5213ca26334484b1b0840504cc1323bb483717d85a90e5cd260e5842920ac92a26d85091ecc97a1ec48272b992b11ffcce22684597124859656647b32898cc91e9da86142474f3498396090473729f81ce11a8b722f38af60d146f70d48bc1159cb1628985650a9cb3e1cd8a7e3b1410b2e681090a5c2d60a581d200e82a5196c6be13f452b2ea8d690a9c52a01782a613f4493200849101ec8a601e8429165c7fe1fc95ad124c8961fe882a56340cf2c3801700580cd0f9cf362a9438b1ea94550d4cb720d143232208855079c322079805d0d3ce821ec81fd0cecf12102410b299885d004c10a00493f20b8cf2622a8855004c10a3a380110afd53a0e29475004c2e23bc833a0af92b25538bb20cd810a5528ef65548a4a1ce85160048b4e3a28352545949e2ff953a07e94c238584d22c88dd206989025c082ce25742e30b894c2553834e55484fa46984d20d4c2be4ac810a277952a3c98a4a30a865a545434f0b894c20ce82be4ac83362118b4e3c58fce51d8d3a2e9433b552954e04294e21cb873a530851a52742e31cb8109075ca5e07542bf0c28109047c11e291410b277952a0af8f2629295160b8833a04283e6553819e2bd8bce2888a7e29592b254e897a332909e1e88a9203b944d0b8c2be29295161a59552277952a5388e660b894762068352553856e0d34353277952a0af8a4a545869655494e239982e251d881a12492b228c93720368f262e4859654e8a563b48b72552832e3bd83525f9884e5274597277952a0af8a4a545869655494e239982e251d881a12492b228c8bae25e81aa0e2892233294c22b6909e0cb83122624493074834f55286f654e42e30af8a4a5458f26277952a21487a60d3953a406806206781ce25e941e4ac8cca42886b216595490afd3f20af846e0b842bf4fc954e0af94e212482e1196ce062959539124cf2629f874e2f3954a5548b123868ef6277952a2e487a21e7944e238949d0afd3f20b893f20c5954e4dc82c6277952a3c9853229f8a4a2f38b6a2db954a5458aee2bc82be55485161648ee23b6953a40694761f78d2219642bf0c58e5e2e48bb22078e1a3148ef60af919e54e901a25e84911d3cf1a1e780621d347a721481ea0d3477b20689210f5c316399881e0af42e30b892b10d4d3720f594c10b8c35a4dc41e30b881e20d4417f1fe880259a417705d817d198ce7e0c98872341882668545e703b877a3d545d72e78e41166cb9614c44ff2cf884912dc0c62be8b821988de9053cb6a2dc814d127c8ca2338a1200e449b1ee824a50c44832e284fd06dccc606d44672ea8dd50f2ca5e28542f729e85e5092c24a1ee846e4f592960d68e8e4d5424b22a8e8e21687ba22e824a2e78f221138b2e138834e2f28b120ae81ce07a8a22261811652a94a24d5949e5249296526940a3868a820388ca2175894e0bd9765092c8ba12687a61ef87ba2168b9e3c8844e0d38bca2bd8482261834a2df837e51794aa119881a64f99a216683ca09289bd061c49e061449b1e987ba522418720d818612f8cdd061d83212a984d00dc04a00d81850f2c4b60f2403300c8b510f2c49a66a408b02283c90adc97a0ad4443110840d1d3c54a1d3485723b8b7216c484f1ce898604546fb06a8c790ebcb722db87061be43a739f83ad0afca122858d2206783a62b0404301082bd212c2d60c34837127995666984a661a46e72e38e5a3be8e1a37386e6413416312f8161209cafe283481717188a51f2c39e2f7901d1e6c79a2008806565479b5a287fe56e46fb1be87991d5cc3210c99f9194c16a1d442f331b8e01046c8260468b6e3c685b24dd811a39f88262db8f1a16c935e4d586964d187ca39a8dd2146935a2138dae14c85164d4927207e938620598d62468bfd046c756046948e2db86964f585320d69295046c8261a5882639f8b6e04693de0d685324a7411b39a884a2ff82f20ae88263c687ca) (ReplayFast.packedGroup 6 0x5e98942012989604d812a62696725ad96c25ae96be14f83f1012c94208089ea28f90ba3e9804a0cd8369012c7d227a842610c82020128b6a28694f902cc12200d40af02b81b5012c942012406b5bf989603287121c380cd012c75a02b89ea06d804a15496726869675012c04a05287761e4878e5c28b81012d926321993d00dc0660018f2650f8d8235f8d763588f123c78ef218780b601a804a57c80b263999e600d8cee57840b33c98ef23c78f123588d7635f8d82001806601a804a08e92dd012d43e18780b601d804a024d9e6658885212a855a66c407762998f610584aa62d855a62f404b08689ea012932a02680922448b5e041406b3bc8f1e3c98f123588d7635f8d82001943e019861e1438c7e039923a48c95f24b7822a01a8c32058807663a8cbe12a8cee62e855a62c80b20fa864a05b8fc663798f22ad89b231a83aa36780b901dc9425779a1a5798a2a1bf95e100dd2de48d849e19f95e6069956636f80d625a8b3a25b809a2c189161f4803601d86cd08acf263bc8f1e3c48d7635f8d82001806603992de08a823a628422b3c98ef23c78f1235d8d7e3608006019861e03981630f492dd039d43e10c80e662898aa08e8125039c432187943e03999660f481274cb93324cd8ca233b8e1a4c8932625a88e623484764ac40b702d812608a82ae08692de0e481610abd80e12f98f508ad9e612f9879058c21a27a932e4cc93364c7932a19f89124c981064c886d22e48b220ab8095049d8a6658983e65b89ea086899a4ca867e4c940b71438c7e05892de049840215683fe30c80b608a98ea12f980908ac94208a8caa5ff911a02c84f502dd2de57c80e6081987e6128cee02d95e22478dbe03543ff0ff98a208a97f90ffc0e60819839049c12612984aa60480e661f416310c84260498162039989a1569895058d9421568851049c12603997fa12b98a9049d83a12b9965039c21a27a89424ca89124c8406736080e60198632096406703986020018d8235f8d763588f123c98f1e3bc812609497a606385a2058806604dc13605283fe11e8052065416350f816267c84aa65c418f57c95ee57d95ea344858e2e38df5058c4625e985a210c98ae65a894204a96725ad96c25ae96be14e83f104ada2e2ce87d20eb80c9049c0e6048cd8209640e70018d8235f8d623c48f263c78ef2039858a0279a5e407896a0418632122981608a98ed041d2de4cb93324cd92b24c88e1a3968b162e386e1039cf26001861e50f8d8235f8d763588f123c78ef2039810608e98ed041cef23c78f263c48d6235d8d7e360943e18783d2039d2de4cb93324cd85a21638e1a15691a22a680e667c997212a99bd039c432328904e65d93224ac8cee25a88e64c9406766f8432652400713b84ca13c860e17d84963608d7e35d8d62001806666f994a10c8161019c10604a848a019996a67a8922620406702b8066611988601a843225080e61d5406704a80661658f623d289ce04899f265c8c3e2668cc233e41232508922290899a65d410763e98ee60598ae049822a24840073608d7e35d8d62001812210f8fde696815a086820661f983a61e8432041415b1509291048cd8235f8d763588f12048866a05697fa603843225092da4ba8d26063415b01981260568f5a3d89a5a3d289ce1a498f66298c3e2668c951a4c75625098aa2668a4119ad80a62898e60498921048cd7e35d812208a97fa603981210c8c2631f8691048cd820899809001c402001812227a866a60b985a10c8942063466b01985963d889ce28f8a3a250899a66e412365099b20489855001d8c262f98ba600899a001448b0868206620416367198c661899b60589949100c402615821a6004403081822a62e418f4b89a1a4b941230488921012d1b64ca887219a804a06343ff2fd8bfa12284010fed33203796bd0f4c216088800100bc3fe0fe8bf600b83d100fc3fa0ff803e342495b54b95363bd953112ec4ba3c08efa556495353c950253d886a3eb94f9253d2ba3bd92bd251d50254194fa53c94f621a88c63eb493350894263bd942924acd2a4a144cf4af8efe4a8448b00f8489128d3d223892910dcd5065408ef654240d7035939105bc37231f8cbe31989e23f18ab226c8dc633c41671338eb1001cc26128816e44c800669a8165248c06a322875505bc16e69b8c9506bd46e54981ae4fa48f74a492ae34992bd1fdd28a4d280da50445970488206056449312487f616542c315c82c1095cb16095451333b851123cc5c623d941d206c8f24dc481351994f653c874e53e47e320487e253b87fa52b4813534950a20494b11f9c81a24887e620094ed248d4621fb9481246c36653d43530b58351241c2ae17a41a32418c9a06881ae4ca49074b195b206a959123ed17e2af48f750883f250948f34dd937e0fc937923ac8e24ab81ae4a448e306881a651c48df4fa93e623593f1236d3624f895020d681724a848cf23594d5232d5362359521206d466534881a54248c75408dce)) (q (ReplayFast.packedGroup 6 0x1d2be01992b9000c0363bc8f1e3c98f123588d7635f8d8200197a6000803e508942617d8d2a1f4883a4f2400302797a6002802e01c85f600087d220e83a22cf8dba064806e08882325c9407301c8015027c0ae287407301c8ca251e92b6556864e54f40735fb97d65d6822223d402f5e99a1a25a8b3a25b86fe2c18b022be80a61bd802e17d87da0e886be17840671b992b100bc61e03384ca168802e01984a100bc02e5d640373c9940e3bc8f1e3c98f123588d7635f8d82001800a01c800200d975a02797a60888105027c0025fb975a27a9a1a088932900dcf263c7807217d800636080023bc8f123588d7635f800a02c97a6041809e19f80365ae8a2e5b3409f50f81920278d6e32894f102ccf263c780720018d820008ef23c48d6235d8d7e0029a1a1bf94fa4a88a2a53d409f5cf9726088812501ccef23c78f263c48d6235d8d7e3608006002861e13c84ca01c97ee5f5975a5ce97ae084815901ccf263bc8f1e3c48d6235d8d7e3608006002861e13b80726868b3a25b8b062c08afa033802e1bd81a1019c542153978900bd74a1069745002c60e00b860e18087d200280b2027806502cc6025fb97d65d689ea5e980b254e953e55195420ec9471027c60e18085ba02797a60058ca2555947a55694522008e5a02c953e02482425fc9786469841a12a857e15540b30fb80af2868aee1e040170059469027da1a2ce84562c18b022be80ce16880925e98e3a01a409351e955a349953d002c7d2024800a02d97a6063409350f97ea5e0975a12f84aa5ce97ae1dd81365e997ce5e68546035400b00280735e9950200dcca202c400b6868b3a1158b062c08afa03385a200d8e3a05c800900dcd0e59f400b56c95b63499591001cf263c78006002802f1ae87d9005d522546951e0ec9515002c02e0018d8235f8d763c98f1e002803618780721f49422509801634a8b3a25b93ca2c18f4d01cc61e1f4883a01d8072024407707f945234a93cd01cc076086806f4ad805324a92b900dc02e3608f123c78602019860200280063608d7e35d8d623c98f1e00d85a265c99ea63e99f21f487da1d686861af86a61b0991a67599f609c90123109a6a3ea80720db988604d99bd00dc036180800a00b80063608d7e35d8d623c48f263c78ef2096805263999e6658885204d99b212a854250b405301480e650b81fe514945a0918e5a200893e11640535e987d21d6820227a80ae014806a0748ee654e954655087de147405327a947a546953e153893619f805235799ad01ac1724ff93d24fc83b24fe4037180800a00b80063608d7e35d8d623c48f1e1158b062be8b3a2c080ce168863e247825a5e9824603989ea00d400b00b80063608d7e3588f123c98f1e002940201a861e0059a1a25a88d201b809d005c7d21fd94225098e62005409f5e986fe50794164a29422509941a2c68dce0558ded01bc6fe505928a28a941901ac602019d7a600fd406508942a50983b2507401734a93c9002c02e0018d8235f8d623c98f1e10c80161878066250803e16898ae156856a086800a4cf933a34a8ee64b240673c98006005861e3608d7e214856a019843265698a23b982160cf92d232892c9019cd823c98006187855a35f8f1e002cb3a002896d00fcf26001801610c84263608d7e3588f1e250803e08e92a500fc61e6868b3a25b803e625855a002c00a2ce8bc20eb87d100fc21a27a92ad005c43200b8d8235f8d623c48f26180803e168971265a8016250806a019995d01ac7063218a761d4403f18084320018d8235f806a214970e628801601b85421549942656870600f406f51a8ca251e40172ce84562c1801501ac60210c842600b8006360894201a97a601b406b3c48f2601a98962ce8b3e1d48706019989d01bc6020808d8235885ba3c48f1e3bc89ea28f90ae270885a00d824609681521308a6241488a61f780673b9879900dda1a51c953a54f95465508552147402f0018d8235f8d763c48f263c78ef20198036162809e697901e25a802e041806e02e95f257b95f657a95de2c88b8e04f40bb0fe80de5ad96c203296b901bc06e34495de250893a677406f03780b100bda5e25a809e162901e080860202d802e035806e639854215399b210e999501bda5e162806e63d98fe6388c3619c406f6978542153855201b843a3358776661406f66e806e66b402f697842602c8ca2038894224e93b66638b3e17b872600b40b35ad96c25ae96be012cb8e3738b1a15e403701980063c9943e3608d7e35d8d623c48f1e3bc803618080b209497a602d804a03580e6150855202e99b2676877632b40e762998f610584aa62d813662f40bb18080d60948542153805202e40d759f96865a0967a032cb8e2c6813d02ec9ea66e997a01b812a66b8d5e355867e67096d25b38dce5b2405304d8052666806e664405302681660528bfa01483bd02dd5ee57595f605c8d2655981d2579404b10c804a21498a204d812a650854259f8ca259c404b1098432) (ReplayFast.packedGroup 6 0x462859e0a08a9a1638c5220b84fa34887de51994b212385aa06783f650386b63848e4653c8ad2327891240894f904cd50602c93e2396886a01b812f45f87260a084fa52c40cb386948e4d880ca53d40e70108f263bc8dbe23640b352380b221a40c7017820a159409b22c8021017cb8a06c40430008f123c98f1e010955655681422cf805e1968dbe1f387da528952e05a801e2e494c61dd877e04482765528dc211497a62e581320e78a7235c87a5017c1422cf80423c795563c4955a396920a48480023c98ef24fd88060d892b629f83da1148bc254b826a099954a3cb812e039814a51e809a05e8fa201780c654f8c561d39519026d47a54b955a4fd88061f6945206582f61c985be026951a224862d052c26609a920a4848aaa071953e3e88149039c2d216b830e528828a039414b2a095561f682f61c9951a5318b16240897d050c0423c795563c4955a39680023c98ef24dd814229f835e4fd81d2114826a099953e06781ce51e8092200824246791a609b84d2052952e25e874e3d58a02546945223f8b3a420414b114954a2c78a82074953e55586fe21e951a1f4890205a807a5314143010803504aca5654f40e7396825d02ec75e120407b2eb8e2233d8765010c0023c48f263c78ef201e8b3e36e80e634a80424ff953619682d613f87ce1f694aa681828a2dd816a0c98dd21dd877e117880e5548a8611497a62e58b8204c8a722958d7205088a21428c120bc40433bc8f1e3c98f12000807a0398b3e36e80ba29c8a7e2958d722ed812a19682d613f87ce1f69a062dd8e6205a83261dd877e010874604c84b61429a2a0ed8da61f2412b34a93ea04a93e62e48b2204f884a4f5413f3968e1a0b0843502ecb3e5e98bc22dc812a19684fe23b828a1f780ba04dc0d6527412b34a93f214780ba1fe828a4f682de0c340e72cf8dba557953238680e629c8a7e295951e550839651f88b64fe865a39887cd039d55e1c68b3e2f08b865e9954e19684fe529828a33a408f22d93f901ec0023c48f263c78ef2023937e01e8a7e039407b01e812a54d8b924df8b2a34a93fe5e9955237383664af81d209a82660709546054884e5489a2e2dc813605a845e3b382fa09e8cee1ea945904dd55248a92261f487ce53b8fa2083845e1c885360b9412b48a8d2a4ff9226299812609a8266070887a05d87da1f4865e1af8841049d37e039c3664af408f3bc8f1e3c98f12000807a049812a0398a2229c8a7e2958d722ee8bb600c808e0d98e1a4a992ae4aa839625e929204d816a20e929a06787661358cc904dd2aa2e48e1a1f381364a7408f2a1803a3968e1a46e92724da93664db839617993524d3813e3d3883a11f8b062c281da20a808d04fd36a2e48e1a1f3935e04dc7ee0578dc21af901d00cc03204140e738697a60418b2a1b9952a0d980060748266073953a067947625e88020e58d2624980e600541074dc8106147816a1fe935904acd2a3c980e25e98a7e0e8412701e8d2a2998b9a36e86fe5e98af603880520748266073887a06780161f4832668187de1df8c5214784b2469953a51d897613489020cc405334a8a665e980e236e8af60018052048c366041d3721d0935d014d7a60018f4e0d98051038c6e64fc407b557937a2ca80e201e95320d992ba0418a7e0994107074954225e8e1a073819e51f88020e58d26249951e039c9ee32788fe115407b3868a660d992ba0748266073887a550947e07f880201e40e34fe817222d40df0d992b9035c51e3e39529033c8b22af40cb37484462e48f31030cb9254a40bb2c68dce2e383e502dcd2a4f640b33968c0a15c806d027cf564fa40033c98002027950102bd4f617f94f1027c0023608f123c98f1e3bc809d029c1724f8409f5e9886a541804a542400b2b8806d000c00235d8f123c98f1e002955602792b6185860218387d21f69452029806a19440a7556947a20093f61e1947a50883da1c9952e03088925318cee0f7409f0d893f600b806b19687ce1f6816a21f400b3608f123c98f1e3bc800a185860218397a61f487da01a816a1968751002c00a3608f123c797a600cc366001400b0008d823588f123c98f1e00c800a0148b3e13f8bc22dc86be23b87ce1f6886221f40534de937e4d4880214797a64dc400b3bc8f1e3c98f123588d82000803215d85f607a87d20c98e6249c937a4df934e4db8e5a179936a2e6800a0d240330278b3e01481fa5e98bc22da81ee28485e21af8031014c5f61f680521c983625e993fe4fe93da4fc87fa147409f4de8d2a4d1400b2bd8bc1000c0021818f263c787da1cf80021818f263c78ef23c48d6235f8d8218585fa00287d20e8809e3b98e3a1f78af62c18dba25b95065428073396881101bcb8e3fe40672ca94fa23184e9002c00217e86061858d823c48f263c787d21f6800a4ad80362dd803f0d893f500dd2b600bc3664dd400b0028b7601483625e987264ff93fa4fc8492147400b5e983a23b987de00183664de937e1479371)))) (q (q (q (ReplayFast.packedGroup 6 0x2dd87de1df80be04d8a862e597a62e08a5637a407b052892a0d893d636e80773e393e9011cb3e009802a02c8ef21ea8046007817a1f78141011ce5a02d87664678d2a36e807609b809d009c02a3c48f1e02c8ef255580264dd807a29f8046531816a06340474dd955a1fe87660d791ae5e993f6136954a20f88a6059947a16f804501ec0b200d802702c8f1e5558f12556802a0008ef201e80fe0f68452546952e3cb954a01f94c61c994a237880ba009407f3968766044919e528826e1ea8f56514407b02c802a01e94c605a803d01ec0b24ad8f1e5558f12556802a3bc803e398947a17386d9011c7aa514402b3c48f1e02c88be0008ef21f4802a55594ea5578e2e39987ee38691a246b8a9a0f184da011937a0d78e5222993fa0d992ba0748452042954255395322a0807e5328e7651f88f21d3807901fcb2a05681761088902509807b040951d011cf1e00a9222486955622f87ce3c4800201e804603c80ea4fe829606e82a6195888901ec0b23c48f1e00a94ea22f87ce3bc8073555955e38b91ae13687ee4ae807e0f0402b22f8f1e1f48f1202c80023bc802a06d807204894ee01e845239d810a55487e65209536219918e46485b613685fe2059522040942901ec0b23c4807a049812301c81b600a88be3c787d23c480b20008ef23968122074845239d810a1f986e6314953a51d952a46b874e13695162058102507412322f8f1e1f381a601e81b63c48f1e02c80cb048800501cc07a3c480b201c81b601e80ca29f80b23bc8131071cd2a4ff41b700a88be3c787d23c480b20008ef255694e622787ee01e81b607181d21148e76042953e024947a54b874e2b2951a46b8102136881650841c702c807a00d41b74dd818f0d793f501ec02a3c788be1c987cd00ac8be3c787d21258f1202c80023bc87e200a845e01e81b607181d2114810a070881a0638b2a0808e5a314851e11691a246991ae54e952a0f184d2136815a2298422149941e1ec810254541c706d807a02c8f1200a8f1e22f87ce049812f3c48f1e02c805204b803106dc07a02c8f1200a845e22f87e23c787ce3bc8b3e05e81b629f8ec614b41c3533851e53041b7050818f53b820e5544143314851e46b92b2136807e160407b00a8f1e22f87ce3c480b20008ef201e80ca29f813201cc0724df413303997a603840cb22f83a101ecf121f8807a011818e4ff851e4fc407b3c48ef204c8b3e0128c52467826e34a8dba4f793f24fa8b961aa840500ac0b222f8f121f88f1e1f487ce00080d23bc9206483955a539889e531827e467826e01e80ca0748452042953e5528f2e54b84664198c220c48dde339852e00a9375032cef202c8f12556827e46b84da4ad807e508873e00d407f17788a501ec27e46a807e4678502484920a4fd83160d78ad61da937600f819e1888b3e29f860e2f082622dc829a0a1402b1fb8e220b2876646883c61bb863a18d83ba4678e5a2a08b1e119807a0c0831a242890e0a3802902cc8be05088be3bc95023c4950a02c936206d948e032837a07141b722f950207081b621a41c73828869070cf125428ef201241b704b88be3bc95023c48e0a06cc00a54240b322f8f125428e5a5408e1a02c8e823bc8dbe53d8b9206c948e1f38dd2007867a00841b322f8f125428e5a5408ef205e806e21a41a7382812f5e981b2000406f01b918a2a687263ed904d02cc8be3bc81a64f880b206988be3c4950a38693e23a08ef22cf812e52387da1f38dd236e94f62e4802245f918a0a08a9a314882e16384fa1f7946634894b220d83f650386b601294f2383886904bcb3e22f8f1254293e23bc8dba53d8b9205e88c604b802106cca721af85e9069c8be54041a3524949a4f594aa2408e620078e5a51787de1be41970d893f1063c3da03f890505ecb9621241772eb862905bd556059d4a24dd837a556416355694e620793f5057c15e34b8cb1057c236087822e5c9415b38786f1054cd2a4fa403f00f92b5053d2b6514952e03b953d052c8061fe93d904cd3fe0d892bd039c89602cc1720e840972ca8f4501cc35e4ff40430379379000cf2601095020108f123c9950a04c80e60108f263c78ef2052800219682d613f87ce02c9a0638e8f4e0aa829e5e991ee47a87de0798a7201c40033bc8f26010813205280ca03991ee47a936253d8b9200284524a880021ea943e33b88ae45f918e0a087721638c5203b8d221f794fa295895607782a202540030108f260398ef23c78f120008132052800a11492a22e580ca0538b2e53d936247a91ee3968e1a1f497a62888a722958d7235e94f253e8902036897a2b1946605482ee21d87221b181e2503882a161841d054d4d22ca94b21f882ca29485063708f7a157901d025cb2a025414b0108f26050cf1e54141330108f123c9950a3c78f2629980423bc95065e9800b3968e1a0028869039c0420008f123c98f1e3bc80e654288da541813211493e22e5884a38687ce1f6948e53d92a23748b92008917e) (ReplayFast.packedGroup 6 0x1d879e008806a3bd80e101ac076005802e00085b22e18012035879e00882021ed81923738e8e01a80860268245008cdce3a3953625694da008917e1cb828219d94b9035c01600b80022cf8bce28880122c685b22e18e8e01d95321ce8bfe5298dda0358a4a295951e301954240e897a37b81f23eb90ce0558c9e3488aae006860a1ff8d89035c076000803f22e99d23d0823608b97f6020988d00bc0160808076000802e00f8e821ee87be2e7844e17582ba06481fe00484e22c48a22092815637680964d988d637b856e4db40970928dda0a484c660a88ba0e38eae3cf403f0058012035801600b803e038937e52a809601890ce2928932421866654840e32e2879e1ed955e53b945a3738e5e33b8e9a46385b617f8a4a54840d7005801200f802e00080862ff955e37380d30ae937e09e9921021c01608080761ed955e064945a373806900fc016004803e3bd8e1a00b801602180a32ff8b8a2c694a64de82ba37682921c084c622e8062641842e24c40872c68ef608080761ed937a064801a0558a4a5478c060368a320178412295954100fc01600f801101ec33606f403f00b8e1a005803e012806f5298f6a4de403f2e2820201d80021ed819200f8e5a3738e9246385b617f824601ac076000815601e403f08081924de81fe0558a4a032951d00bc07654a8016080800200b8e821ee87be2e7849a07f82ba1388dda4da953654382922eb8e1a036892e0b282c652e93ea0cb8b7e1ca94160df81160e4976100bc07654d807654a895a0129531005c016540800200b8642000802e00584ba2b9820200f80020d4819e30a954a01d952e29c8a5654680a254f88d615980d208d806a6734017005950a00b8b3e000840e0008ae6005802e01d80d6038808601b40e33368372031d4f6541886a2e28f3602b408700587aa021406f53495060dc886a399806d021c0760808002064943e53d95060dc8156231807b33b988e6228e7a13740170008ae600540734f993d62c8813d005c02e2cf800203a8016103807654d952228c95522c68b8a23284ba5578dce17f8ade6878ca2458942a1ba8732533401700b8b3e000840e01d8086005807206580e203d4073000802e00587ce3bf820221587de01c814255340733bf8202147807253a401701d802e000808603a8016031807a55340c701d80860318a562cf80022f340c72e280c628a80f203dc3624fe40f32c68efe147813e201814a1c981a1005cc2a2158e6205a87de0058a563868efe03c8e5a14782be07040f351f889a55040eb000802e29c8c29038cb8a3738f823e293dd035c0021c540c755080264fb40873bf9532012952900bc02e540802e4d8802e0008b2a0218b9e0358ae62f280e221a8a5603680c653e40e31a394f1035c02e01d94f5032c0da235974232e9875021c02e00083725418ae606c402f00b80ca01d80020d9936a4df935e38b919e4688a921ac80862e78ae61388bca4dc86124d98a222958b8a235936e269822617440874df820200080864de40cb03295020008ae6032886a0359506542837201240d71eb820222383a1032c2020d993760328efe4df40cb0008ae601d83a24da937e4dc8e1a041937a2e787ae13893560ac9365030d53254b95361b9952902ed3e203893fd02dcf020dc40b3046800e264409f2b98011023c37206c9501021cae6032407f05b954901dc0023b240332e380c100ac8b22194027201851d000c0b23c78f12009803255781c601d80b23c48f1e00c955e009802a0008ef205a883e114845e533948255487f22c68dce3b384761b788d216f85c6516942a1ea871e03e810209e8a9501dc0b23c48f1e00c955e00981c602c8f1200c92be3c7955e009802a3bc807652a8dd201f8e62007816a52087de53385ce1b78b1a2c89552383952101fcf12049407702c8f123c78032557802600a8ef21ea945a0498dbe05a817a54d80475338512554403300980b200c8a7e01180765e98d2a03840770118032009802a02c8ef205a883e1148076012949e05f84e60358b1236e40771ea80531b994c251d817e513876616f86c9011c032009802a3c780b222f8ef201081724fe4043386816a20f81d211494ca51f954255387fa10a91a246b8a9a136852222994a616f838900ccf1e02c804601080460098f123c780b222f80020e8807601480325e98a72021407700988be011812e0e8404700a8f1e22f804601d94ca05a808d01dc0b23c780464ae8026386802a22f8ef21fe807652988b64fe8dbe398953251f889a17395422298a5641597a62a68522553407702c87fa0098f1e01192ba488921a386802a22f80020348ef21ea832a07f85da229905a2a888b64fe82d636f8e622dd953251f819e055889a08f954228c81e603d951d011c02600a80b2011816a01f809e34a93d636f8075027c16a3bc88064f5804a4fc8dbe4fa8b9204f8b2238393e501fc726011407b34a93f1011cb3e009802a02c80023bc8046012807a36f8326398801e)) (q (ReplayFast.packedGroup 6 0x19680be07d873e043402f0018002169840a2b980524dd935e4de937200b9359014c006000840a1698ae603780360d98f024ac929e41f9299012ce6a2e78bc62bc8be62218d3634c83ce1ab40433c0847608388cd00cc07600c804211b92a9010c076001866e4da87ba246403301d952e001800254c80324fa8d2a53d879e53680423dd950e418853211285164da8b6e2bc95260b1800e1648eda52e946e06b8d2238788822b5404301d9532000800600c93ea34a94f61ce818100ccae654a869610285a653d94da52e802f3c0907d00ac6d6061402725e8a821e787b64a7928e01182da23e402353587a2510401f03b88c204e401728c8a2a544400b0d893e9001c01601d8002001800a4ad846e528952e555801e12e83723dd859a546954a2ff830a29f861a2358de24dd82ba0a48025007c70a2b9807d002c01e0018016000800a3a38ae60ae846e00080761268ae60048dda1758a221138b122e784e23a087be07f8e8e4aa819249c92a602582921318bda12f82b64ab400b0078016002894e166801e005800a25380023dd800601d80122ff802255788ca3fd830a29f861a0ae937e09e80276448d5e32e8269008c01e0048016002894e01d895a00180023868ef61c280a1002c0022b9801e001801601d80020048bfe008800a5578ff61c280d1002c012386800a1c2806e54c40234af804a4ae401f0058002007802211b800201d8016001801e00880422b9805200c80a600981724ff40273dd817201c40234a192a224a835e4ae864249c401f001801601d80020078f762b9846e1f3802205a8052117802654d94aa55482b254840273dd8ae611b8022014802600a88c6031402b2b98059009d52a52594f604494b9008d4a6547955e54c85ca3e7954d007c0764aa92be4a8929600887ce4ae8b923e3813e1f78b2a0079271008d2964af8e1a13380764aa800219092723da8825001c01601d800200180221e787b600b92b654b94e65148f761668b9233b951a55288d600993f6058831600a830a29f85324dd8bce2da82c62bb804654f83ca075819e51e878a0d0404725e8a261a2402b166954a2a08b9222794525398abe1db917e51e853214a8b6a075953d009c1d254f8a262408b621cd8091008c006005800254092b600893f60d7870a4dd4023001807654b80164ad80023dd81d25468ae654f954a1cd870a02485f24dd40070058076000800600888961ee879e1ed802600a8f76166803221a8dce011895a3bd801a33b94ee5488e5e3b785fd011c89621a800a54d94ee51680ce548400b225800900ad2aa4a192be4a3929e3bd811e2af40274ae93fa557953253a80261c29379009c59a5538f765478e1a0b18a7e14c861a2f38b6a0958aee0f59541008c0022b9802a001801600080221c292864af92a200992b1008c02a014800602e8172008402b0018016000802a2cf840e010d2ba4fe85ca05c402b001802211b93fa17280e6541402300180160729285001c0022b98076008803200188961e7886a3738e820058076000802a3dd81d2010895a3bd95225518fae07c8a7e1868681010cdce010804a53b95220e6875e40e4043012953500ad2be3bd8049001c02200580020018c2a215835219687de09392be4ac851e4a8400700880523a0801601d800201080063dd8046023805a53b955200a9521016c1d23dd8e1a1b9951654e83961cd9475011c0160088e8200181d201d804201487aa20f816a01140533a080b5011c0520119459014c0524d88066519400700192a1010c0c253d40230058076000804200887ba1e7955e4ae953253a8f7638681d2399951e55087361de947d010c0021908c2a0d4805a19640230058022010805e000846e2e792be4ac92a24a792722c68e2e46791a268786b2138856e4a992ae235898e0bf85d1017c5ca0088042005800255792ba54194ea3dd81d21fb8e6654795421d3873651f404300587ae541955e4ae85ca0104023005807600080222e7846a4aa402301d9531005c0022b9807601a80320088016000805e2cf8012556952e2f38a8228880825288de20328a4a54688d62c58dee02640cb54b82260828a4a5468566026c48654f408339680022cf8bce01d952e080879e1ed94e60b893f60c58a5654f814e14a9089017c07601a80323a080220058012556952e4dd8e5a01794a20ae8bfe3788292346819a4628e9a33b9452182990608b8236087982a5db8082624405f00580122c78076008952e08087b6064945235b8a4a54680da28c88d6017812a1044087080945235b819254b801229280ca546406b008801600fc03e3a3955500fc07654b802e080800255587be2e785d6126819251480124dd82ba1388d6e0a4951a03688d65ca86a2608402f1ee9555008c016000802e00480d62cf8bce01d806a0088ef62928a56548954617f884e430859e08287b1008c01600b8e8e0088bfe00080120358dce01d803d01ace8e54d895a01240230358016000802e00485b22e18e8e) (ReplayFast.packedGroup 5 0x98002005800a1f187d63a092b62b9803d002c0160018516002800221b803231c8fce4ad953e51e95563488a2a06a801d00cc0060008016125802601d87da2e7866200bd3f64ad836254040171258026001811a00587c61f5800e3a38b7a1584017001851600284960098076000854a21b80161a5884631c81fa00b92864ae929a4a48bbe23a8cee20898d221798d500bc00200180163a28af2145886e1a581fa3f38c72211803a01d849606480260468ae62f18bce2ff8b723568d66354838605783a61a880620228c75005c00621b8002152802e145800a125802601d87da4a894fa52c94662e7868e005897a38781aa19894f233293e22c889020b388220f8402f0018496009807600088961f687c62e7866200ac66e0e8400b01d952e001851601d92aa0099496046800a53d869600385924fa94ba51b81ae07e85c22088472536884622e98c9002c0760018026125800222587da1f18b9e1988009009c00601d800200a833600987ba1eb802d009c002009800629f844a2f28af22db8ee222a80320008ae6001851600990623dd844a2bc8a7e2f28b6e3b68d22016802a01d835e25140270008ae600a803200180761458716010886a012804e1ce807600c802a001851600087160108ae621a804a01387b601e80260149376539953e5468046021405300c80021c58006145802a2b9804221a8076012804e01e802600587b60cd83063738cee05589ae0d69365009cb8a4a980264ab404f2e28a82541950253e94d238f80ad012c79e1ea95064a8950253c94fa50f81562134043272802900bcb9e39a80aa1458bc60128aea2bc804e0158be620c8c1500ac00200b8b9e2f28a7e000802e1038aea1eb800639a87c22e784420518af22f280760648e821f081fe0018e6a2e780021fa8d6600a8eb500bc0022b980320018076145871600b93f24fe93f64fb93e62378b8a2c68dce25e8a2617f884e07c8fae43090ce3278d2216790862ab87b217489a20818ce24a18a7e361402f000871600185162b9803201d869610285a600b846a418844a29f8b6e2dc8af22bd8b123b68346348819e016805201088c6254405b4dd937a4dc936e0d59365010c0520168042552953e17c9519010c2ca3c08e1e010953a40695162ea897a24089f65c882e9016d4c252f85f252d4053553954217c951d00bc0061a5800216987161458ae600c805200b9502541936252c886a23194fa53c82ca3878381014c00614580020c88352))) (q (ReplayFast.packedGroup 4 0x800600980121f3840a00b40130028026001811a0058696003801e00680124ae929e4a592861469299007ce821ef81fd004c07600980060058696046800e006801e1f58002145859207e802a00c802200488ea11c4013189860a046859214586964fe93ee4f48b923748e5e25e8a2a20281aa00e93e6332909e2a38502687826e1a7869a1d884823a6828a0e384620048ce20628509008c002009801600186960068076046800e0078516164802a00c8e1e07e800a4f794ea537946223a82ce3748a2a208803a00f802100cd3d6529948a5268bb223a8b92397897a0dd8a82027402b04685921a5851607e800e53293da52194ae52f8dd223a897a28a803a52d8ae62ff80121a29901007d49654c94da4fa851a52e401b00980060468016003869600280021e8884650d801a4f3851621b88ea07e8fd250b4017000800600980161f3802a1908795005c00a00180020d380164ae92a234a840a4a1401700987da00080061528076145886e005801e07e8032238836252394b254194fa5198e1e0b38dd228a882200e94f200fcb2224083e2381403b29c86462ff98f100cd3e24fe93d24fb8f0217381aa21f98cd007c33a001401753d95321028151002c496) (ReplayFast.packedGroup 2 0x280020098006418859a02c4003002846e0008006009800a1f390621528749002c0124ad80060028012005801a0078026046800e1a5851616495564fd94e65318ba2397894a0c7401b1e89451005c0120008016540864200d4017))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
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
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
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
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1855:=zu 35 0 [39,43,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  intro h14 h16 h78 h92 h94 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24392 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 24 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z985,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u14 14) u78 78),Z985,Z985⟩,⟨Z1581,(zp false [5,6,20] [] 0 0 (by decide)),Z1581,Z1581⟩,bk113.1.1.1.1.2.2⟩,⟨⟨Z186,(zb 48 0 (by decide)),Z186,Z186⟩,⟨Z1140,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1140,Z1140⟩,⟨bk43.1.1.2.1.2.2,(zp false [6,57,63] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(R u120 (zu 53 1 [52,55,61] (by decide)) 120)⟩,⟨⟨Z353,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),Z353,Z353⟩,⟨(R u120 Z1237 120),(zp true [21,22,38] [] 0 0 (by decide)),(R u120 Z1237 120),(R u120 Z1237 120)⟩,(zl 38 0 [36,34,46,54,6] (by decide)),(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨(R Z589 u28 28),(zp true [7,21,38] [] 0 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1390 92),(zp false [6,57] [40] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,bk107.1.2.1.2.2.2,(zu 63 0 [61,59,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 30 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u92 Z1020 92),(R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1601,(zp false [5,17,53] [] 0 0 (by decide)),Z1601,Z1601⟩,bk49.1.2.2.2.2.2⟩,⟨⟨bk65.2.2.2.1.1,(zb 54 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1164,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),Z1164,Z1164⟩,⟨Z1856,(zp false [17,20,39] [] 0 0 (by decide)),Z1856,Z1856⟩,(R u120 (zu 54 1 [55,38,22] (by decide)) 120)⟩,⟨⟨Z380,(zp true [21,37] [16] 1 0 (by decide)),Z380,Z380⟩,⟨Z1276,(zp true [21,38,62] [] 0 0 (by decide)),Z1276,Z1276⟩,(R (R (zl 39 0 [37,35,47,55,7] (by decide)) u48 48) u56 56),(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨Z750,(zp true [7,37,62] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u92 Z1456 92),(zp false [3,5,63] [] 0 0 (by decide)),(R u92 Z1456 92),(R u92 Z1456 92)⟩,bk107.2.1.1.2.2.1,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 35 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1089,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),Z1089,Z1089⟩,⟨Z1618,(zp false [5,39,54] [] 0 0 (by decide)),Z1618,Z1618⟩,bk49.2.1.1.2.2.2⟩,⟨⟨Z289,(zb 61 1 (by decide)),Z289,Z289⟩,⟨Z1185,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1185,Z1185⟩,⟨bk109.1.1.2.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R u120 (zu 55 1 [63,39,23] (by decide)) 120)⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,11,62] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1306,(zp true [22,31,61] [] 0 0 (by decide)),Z1306,Z1306⟩,(R u45 bk43.1.2.1.1.2.1 45),(m.sepC 61 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,14,21] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u94 Z1497 94),(zp false [3,17,51] [] 0 0 (by decide)),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R (R u109 (zl 44 1 [45,46,40,36,60,12] (by decide)) 109) u111 111),(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 41 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1116 u30 30),(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [6,20,53] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z331,(zp true [11,21] [16] 1 0 (by decide)),Z331,Z331⟩,⟨Z1204,(zp true [14,41,61] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z1986,(zp false [20,51,57] [] 0 0 (by decide)),Z1986,Z1986⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R Z511 u78 78),(zp true [7,14,21] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u94 (R u92 Z1346 92) 94),(zp true [31,35,62] [] 0 0 (by decide)),(R u94 (R u92 Z1346 92) 94),(R u94 (R u92 Z1346 92) 94)⟩,(zl 41 1 [40,43,45,57,9] (by decide)),(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z928,(zp true [11,37,62] [] 0 0 (by decide)),Z928,Z928⟩,⟨(R u94 Z1563 94),(zp false [3,23,63] [] 0 0 (by decide)),(R u94 Z1563 94),(R u94 Z1563 94)⟩,(R u112 (R (R (zl 47 1 [46,45,43,39,15] (by decide)) u80 80) u111 111) 112),(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 24 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z990,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78),Z990,Z990⟩,⟨Z1585,(zp false [5,6,53] [] 0 0 (by decide)),Z1585,Z1585⟩,bk113.1.2.1.1.1⟩,⟨⟨Z191,(zb 48 4 (by decide)),Z191,Z191⟩,⟨Z1149,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z1149,Z1149⟩,⟨bk107.1.1.2.1.2.2,(zp false [9,33,57] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(R u120 (zu 53 1 [55,61,37] (by decide)) 120)⟩,⟨⟨Z357,(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78) u124 124),Z357,Z357⟩,⟨(R u120 Z1245 120),(zp true [21,25,35] [] 0 0 (by decide)),(R u120 Z1245 120),(R u120 Z1245 120)⟩,(R (zl 38 1 [39,36,34,46,54] (by decide)) u111 111),(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z618,(zp true [7,22,25] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R u92 Z1395 92),(zp false [17,54] [40] 1 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,(m.sepC 43 (by decide)),(R u120 (R u112 (zu 63 1 [62,55,47] (by decide)) 112) 120)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u92 Z1030 92),(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1606,(zp false [5,20,30] [] 0 0 (by decide)),Z1606,Z1606⟩,bk113.1.2.2.1.2.1⟩,⟨⟨Z247,(zb 57 0 (by decide)),Z247,Z247⟩,⟨Z1168,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),Z1168,Z1168⟩,⟨Z1863,(zp false [17,23,51] [] 0 0 (by decide)),Z1863,Z1863⟩,(R u120 (zu 55 1 [54,53,39] (by decide)) 120)⟩,⟨⟨Z395,(zp true [31,41] [32] 0 1 (by decide)),Z395,Z395⟩,⟨Z1281,(R (zp true [21,59,61] [] 0 0 (by decide)) u124 124),Z1281,Z1281⟩,(R u120 (zu 39 1 [38,35,55] (by decide)) 120),(R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R u92 Z1464 92) u124 124),(zp false [3,6,30] [] 0 0 (by decide)),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,bk45.1.2.2.1.1,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 37 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1094,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),Z1094,Z1094⟩,⟨Z1623,(zp false [6,9,57] [] 0 0 (by decide)),Z1623,Z1623⟩,bk113.2.1.1.1.2.2⟩,⟨⟨(R Z297 u78 78),(zb 61 5 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1189,(zp true [14,22,31] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1949,(zp false [18,33,51] [] 0 0 (by decide)),Z1949,Z1949⟩,(R u120 (zl 55 1 [54,53,63,39,23] (by decide)) 120)⟩,⟨⟨Z475,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),Z475,Z475⟩,⟨Z1317,(zp true [25,31,41] [] 0 0 (by decide)),Z1317,Z1317⟩,(R u109 bk107.1.2.1.2.1.2 109),(R (zl 61 0 [60,63,57,45,29] (by decide)) u30 30)⟩,⟨⟨Z894,(zp true [11,19,31] [] 0 0 (by decide)),Z894,Z894⟩,⟨(R u94 Z1501 94),(zp false [3,18,30] [] 0 0 (by decide)),(R u94 Z1501 94),(R u94 Z1501 94)⟩,bk45.2.1.2.1.2.1,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 41 4 (by decide)),Z141,Z141⟩,⟨Z1125,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78),Z1125,Z1125⟩,⟨Z1731,(zp false [6,30,53] [] 0 0 (by decide)),Z1731,Z1731⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z335,(R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78),Z335,Z335⟩,⟨Z1212,(zp true [19,22,25] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z1990,(zp false [23,57,63] [] 0 0 (by decide)),Z1990,Z1990⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u94 Z1350 94),(zp true [31,38,61] [] 0 0 (by decide)),(R u94 Z1350 94),(R u94 Z1350 94)⟩,bk43.1.2.2.2.1.2,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z932,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),Z932,Z932⟩,⟨(R u94 (R Z1569 u78 78) 94),(zp false [3,33,39] [] 0 0 (by decide)),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,bk49.1.1.1.1.2.2,(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 26 0 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z996,(R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z996,Z996⟩,⟨Z1589,(zp false [5,9,33] [] 0 0 (by decide)),Z1589,Z1589⟩,(m.sepC 49 (by decide))⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 51 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1153,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),Z1153,Z1153⟩,⟨Z1840,(zp false [9,57,63] [] 0 0 (by decide)),Z1840,Z1840⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R u16 Z362 16),(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1254,(zp true [21,25,61] [] 0 0 (by decide)),Z1254,Z1254⟩,(m.sepC 39 (by decide)),bk43.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,31,35] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1441 92),(zp false [39,63] [40] 0 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,bk43.2.1.1.2.2.2,(R u112 (zu 63 1 [61,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨Z35,(m.conC 11 (by decide)),Z35,Z35⟩,⟨Z1042,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78),Z1042,Z1042⟩,⟨Z1610,(zp false [5,20,54] [] 0 0 (by decide)),Z1610,Z1610⟩,bk113.1.2.2.2.1⟩,⟨⟨Z270,(zb 59 1 (by decide)),Z270,Z270⟩,⟨Z1177,(zp true [14,19,25] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1884,(zp false [17,39,51] [] 0 0 (by decide)),Z1884,Z1884⟩,(R u120 (zu 55 1 [54,63,23] (by decide)) 120)⟩,⟨⟨(R Z403 u80 80),(zp true [35,61] [32] 0 1 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1287,(zp true [22,25,41] [] 0 0 (by decide)),Z1287,Z1287⟩,(R u112 (zu 39 1 [37,35,47] (by decide)) 112),bk45.2.2.2.2.2.1⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1487 u30 30),(zp false [3,9,17] [] 0 0 (by decide)),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u45 (zl 44 0 [45,46,40,36,60,12] (by decide)) 45),(zb 5 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 38 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1099,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1099,Z1099⟩,⟨(R u16 Z1635 16),(zp false [6,17,39] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,(zu 51 0 [59,35,19] (by decide))⟩,⟨⟨Z308,(zb 62 2 (by decide)),Z308,Z308⟩,⟨Z1193,(zp true [14,25,41] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1964,(zp false [20,23,30] [] 0 0 (by decide)),Z1964,Z1964⟩,bk49.2.2.2.1.1⟩,⟨⟨Z495,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),Z495,Z495⟩,⟨(R (R Z1333 u28 28) u30 30),(zp true [25,41,62] [] 0 0 (by decide)),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(zl 41 0 [40,43,45,33,9] (by decide)),(R u94 (zu 61 1 [60,53,29] (by decide)) 94)⟩,⟨⟨Z905,(zp true [11,21,38] [] 0 0 (by decide)),Z905,Z905⟩,⟨(R u94 Z1547 94),(zp false [3,20,23] [] 0 0 (by decide)),(R u94 Z1547 94),(R u94 Z1547 94)⟩,bk109.2.1.2.2.2.1,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 42 2 (by decide)),Z161,Z161⟩,⟨(R u94 Z1129 94),(R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1756,(zp false [6,33,51] [] 0 0 (by decide)),Z1756,Z1756⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z343,(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),Z343,Z343⟩,⟨Z1222,(zp true [19,31,37] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z1995,(zp false [33,57,63] [] 0 0 (by decide)),Z1995,Z1995⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,19,35] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1371,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,bk43.1.2.1.2.2.1,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩,⟨⟨Z957,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),Z957,Z957⟩,⟨Z1573,(zp false [3,39,57] [] 0 0 (by decide)),Z1573,Z1573⟩,bk49.1.1.2.1.2.1,(zb 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 28 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1005,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u78 78),Z1005,Z1005⟩,⟨Z1593,(zp false [5,17,23] [] 0 0 (by decide)),Z1593,Z1593⟩,bk49.1.2.1.2.1⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 53 4 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1160,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),Z1160,Z1160⟩,⟨Z1849,(zp false [17,18,51] [] 0 0 (by decide)),Z1849,Z1849⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120)⟩,⟨⟨(R u16 Z368 16),(zp true [19,31] [16] 0 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1261,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1261,Z1261⟩,(zu 39 0 [37,35,7] (by decide)),bk107.2.2.2.2.2.1⟩,⟨⟨(R Z665 u78 78),(zp true [7,31,61] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1447 92),(zp false [3,5,33] [] 0 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,bk107.2.1.2.1.2.1,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 33 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1065,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),Z1065,Z1065⟩,⟨Z1614,(zp false [5,33,39] [] 0 0 (by decide)),Z1614,Z1614⟩,bk113.1.2.1.2.1⟩,⟨⟨Z276,(zb 59 5 (by decide)),Z276,Z276⟩,⟨Z1181,(zp true [14,21,35] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1889,(zp false [17,51,54] [] 0 0 (by decide)),Z1889,Z1889⟩,(R u120 (zu 55 1 [53,63,39] (by decide)) 120)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1301,(zp true [22,31,35] [] 0 0 (by decide)),Z1301,Z1301⟩,(R u120 (R u112 (zu 39 1 [35,47,55] (by decide)) 112) 120),bk109.2.2.1.2.2.2⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u94 Z1493 94),(zp false [3,9,63] [] 0 0 (by decide)),(R u94 Z1493 94),(R u94 Z1493 94)⟩,bk109.1.2.2.1.2,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 39 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1107,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),Z1107,Z1107⟩,⟨(R u92 Z1656 92),(zp false [6,18,39] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u120 (zu 51 1 [55,35,19] (by decide)) 120)⟩,⟨⟨Z321,(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),Z321,Z321⟩,⟨Z1199,(zp true [14,31,38] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z1975,(zp false [20,39,51] [] 0 0 (by decide)),Z1975,Z1975⟩,bk113.2.2.2.2.2.1⟩,⟨⟨Z505,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z505,Z505⟩,⟨(R u92 Z1337 92),(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,(zu 41 1 [45,57,9] (by decide)),(R u94 (zu 61 1 [53,45,29] (by decide)) 94)⟩,⟨⟨Z920,(zp true [11,21,62] [] 0 0 (by decide)),Z920,Z920⟩,⟨(R u94 Z1554 94),(zp false [3,23,30] [] 0 0 (by decide)),(R u94 Z1554 94),(R u94 Z1554 94)⟩,(R u45 bk43.2.2.1.1.2.1 45),(zb 17 2 (by decide))⟩⟩,⟨⟨⟨Z178,(zb 44 0 (by decide)),Z178,Z178⟩,⟨(R u94 Z1135 94),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1780,(zp false [6,39,57] [] 0 0 (by decide)),Z1780,Z1780⟩,(R (zl 53 0 [52,55,49,61,37] (by decide)) u56 56)⟩,⟨⟨Z348,(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),Z348,Z348⟩,⟨Z1230,(zp true [19,31,61] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨Z2017,(zp false [51,53,54] [] 0 0 (by decide)),Z2017,Z2017⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨Z565,(zp true [7,21,25] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R Z1385 u28 28),(zp false [3,39] [46] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,bk107.2.1.1.1.1,(m.sepC 63 (by decide))⟩,⟨⟨Z962,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z962,Z962⟩,⟨Z1577,(zp false [3,53,54] [] 0 0 (by decide)),Z1577,Z1577⟩,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49),(zb 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 24 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z986,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78),Z986,Z986⟩,⟨Z1582,(zp false [5,6,23] [] 0 0 (by decide)),Z1582,Z1582⟩,bk113.1.1.2.1.2.2⟩,⟨⟨Z188,(zb 48 1 (by decide)),Z188,Z188⟩,⟨(R u94 Z1141 94),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨bk43.1.1.2.2.1.2,(zp false [9,23,57] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120)⟩,⟨⟨Z354,(R (R (R (zp true [13,59] [16] 0 0 (by decide)) u14 14) u78 78) u124 124),Z354,Z354⟩,⟨(R u120 Z1240 120),(zp true [21,22,62] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,(zu 38 1 [39,34,6] (by decide)),(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨(R u92 Z594 92),(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1391 92),(zp false [9,57] [46] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,bk107.1.2.1.2.2.1,(R u120 (zu 63 1 [62,61,55] (by decide)) 120)⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 30 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1022,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u78 78),Z1022,Z1022⟩,⟨Z1602,(zp false [5,17,54] [] 0 0 (by decide)),Z1602,Z1602⟩,bk49.1.2.2.2.2.1⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 3 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1165,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z1165,Z1165⟩,⟨Z1858,(zp false [17,20,53] [] 0 0 (by decide)),Z1858,Z1858⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z382,(zp true [22,41] [32] 0 1 (by decide)),Z382,Z382⟩,⟨Z1278,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1278,Z1278⟩,(R u112 (zu 39 1 [38,37,47] (by decide)) 112),(R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R u92 Z1461 92) u124 124),(zp false [3,6,17] [] 0 0 (by decide)),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,bk45.1.2.2.2.2.2,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 35 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1090,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),Z1090,Z1090⟩,⟨Z1619,(zp false [5,51,54] [] 0 0 (by decide)),Z1619,Z1619⟩,bk49.2.1.1.1.2.1⟩,⟨⟨(R Z294 u78 78),(m.conC 7 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1186,(zp true [14,21,61] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨bk109.1.1.2.2.2.1,(zp false [18,30,51] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u120 (zl 55 1 [54,53,51,63,39] (by decide)) 120)⟩,⟨⟨Z455,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),Z455,Z455⟩,⟨Z1307,(zp true [22,31,62] [] 0 0 (by decide)),Z1307,Z1307⟩,(R u109 bk107.1.2.1.1.2.1 109),(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,14,22] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u94 Z1498 94),(zp false [3,17,54] [] 0 0 (by decide)),(R u94 Z1498 94),(R u94 Z1498 94)⟩,(m.sepC 45 (by decide)),(zb 11 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 41 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1122,(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1122,Z1122⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [6,20,54] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk49.2.2.1.2.1⟩,⟨⟨Z332,(zp true [11,21] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1206,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Z1206,Z1206⟩,⟨Z1987,(zp false [20,53,54] [] 0 0 (by decide)),Z1987,Z1987⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,14,31] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1347 92),(zp true [31,37,38] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(zl 41 1 [40,43,33,57,9] (by decide)),(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨Z929,(zp true [11,41,62] [] 0 0 (by decide)),Z929,Z929⟩,⟨(R u94 (R Z1566 u78 78) 94),(zp false [3,24,39] [] 0 0 (by decide)),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,(R u112 (R (R (zl 47 1 [46,45,43,63,15] (by decide)) u80 80) u111 111) 112),(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 25 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z992,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78),Z992,Z992⟩,⟨Z1586,(zp false [5,6,54] [] 0 0 (by decide)),Z1586,Z1586⟩,bk113.1.1.2.2.2.1⟩,⟨⟨Z192,(zb 48 5 (by decide)),Z192,Z192⟩,⟨Z1150,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),Z1150,Z1150⟩,⟨bk107.1.1.2.2.1.1,(zp false [9,39,57] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(R u120 (zu 53 1 [55,37,21] (by decide)) 120)⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [13,61] [16] 0 0 (by decide)) u14 14) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u120 Z1246 120),(zp true [21,25,37] [] 0 0 (by decide)),(R u120 Z1246 120),(R u120 Z1246 120)⟩,(R (zl 38 1 [39,36,34,46,6] (by decide)) u111 111),(m.sepC 58 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,22,31] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1397,(zp false [23,57] [40] 0 0 (by decide)),Z1397,Z1397⟩,bk43.2.1.2.1.2.1,(R u120 (zu 63 1 [62,55,31] (by decide)) 120)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 31 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u92 Z1033 92),(R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1607,(zp false [5,20,39] [] 0 0 (by decide)),Z1607,Z1607⟩,bk113.1.2.1.2.2.2⟩,⟨⟨Z263,(zb 57 3 (by decide)),Z263,Z263⟩,⟨Z1170,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1170,Z1170⟩,⟨Z1866,(zp false [17,23,53] [] 0 0 (by decide)),Z1866,Z1866⟩,(R u120 (zu 55 1 [54,53,23] (by decide)) 120)⟩,⟨⟨(R Z400 u80 80),(zp true [31,61] [32] 0 1 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1283,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1283,Z1283⟩,(R u120 (R u112 (zu 39 1 [38,47,55] (by decide)) 112) 120),(R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R Z776 u111 111),(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R u92 Z1465 92) u124 124),(zp false [3,6,39] [] 0 0 (by decide)),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,bk45.1.2.2.1.2.1,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 37 4 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1095,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),Z1095,Z1095⟩,⟨Z1625,(zp false [6,17,18] [] 0 0 (by decide)),Z1625,Z1625⟩,bk113.2.1.1.2.2.2⟩,⟨⟨(R Z298 u78 78),(zb 62 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1190,(zp true [14,22,35] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1955,(zp false [18,39,51] [] 0 0 (by decide)),Z1955,Z1955⟩,(R u120 (zl 55 1 [54,51,63,39,23] (by decide)) 120)⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1327,(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),Z1327,Z1327⟩,(m.sepC 41 (by decide)),(R (zl 61 0 [60,63,53,45,29] (by decide)) u30 30)⟩,⟨⟨Z898,(zp true [11,21,25] [] 0 0 (by decide)),Z898,Z898⟩,⟨Z1503,(zp false [3,18,39] [] 0 0 (by decide)),Z1503,Z1503⟩,(R u112 bk109.2.2.1.1.1 112),(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 41 5 (by decide)),Z158,Z158⟩,⟨(R u94 Z1126 94),(R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1742,(zp false [6,30,57] [] 0 0 (by decide)),Z1742,Z1742⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z336,(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78),Z336,Z336⟩,⟨Z1213,(zp true [19,22,31] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z1991,(zp false [24,51,54] [] 0 0 (by decide)),Z1991,Z1991⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,19,21] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u94 Z1351 94),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u94 Z1351 94),(R u94 Z1351 94)⟩,bk43.2.1.1.1.1,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z933,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),Z933,Z933⟩,⟨(R u94 (R Z1570 u78 78) 94),(zp false [3,39,51] [] 0 0 (by decide)),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,bk49.1.1.1.2.1,(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 26 1 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z999,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78),Z999,Z999⟩,⟨Z1590,(zp false [5,9,53] [] 0 0 (by decide)),Z1590,Z1590⟩,bk49.1.2.1.2.2.2⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 53 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1154,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),Z1154,Z1154⟩,⟨Z1841,(zp false [17,18,20] [] 0 0 (by decide)),Z1841,Z1841⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1255,(zp true [21,25,62] [] 0 0 (by decide)),Z1255,Z1255⟩,(zu 39 0 [38,37,35] (by decide)),bk107.2.2.2.1.1⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,31,37] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1442 92),(zp false [3,5,6] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,bk43.2.1.1.2.2.1,(R u120 (R u112 (zu 63 1 [55,47,31] (by decide)) 112) 120)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1044,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),Z1044,Z1044⟩,⟨Z1611,(zp false [5,23,30] [] 0 0 (by decide)),Z1611,Z1611⟩,bk113.1.2.2.1.2.2⟩,⟨⟨(R Z271 u14 14),(zb 59 2 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1178,(zp true [14,19,31] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1885,(zp false [17,39,53] [] 0 0 (by decide)),Z1885,Z1885⟩,(R u120 (zu 55 1 [54,39,23] (by decide)) 120)⟩,⟨⟨(R Z404 u80 80),(zp true [41,61] [32] 0 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1292,(zp true [22,26,31] [] 0 0 (by decide)),Z1292,Z1292⟩,(R u120 (R u112 (zu 39 1 [37,47,55] (by decide)) 112) 120),bk45.2.2.2.2.1.2⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1488 u30 30),(zp false [3,9,23] [] 0 0 (by decide)),(R Z1488 u30 30),(R Z1488 u30 30)⟩,bk109.1.2.2.2.2.1,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1101,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),Z1101,Z1101⟩,⟨(R (R Z1647 u28 28) u30 30),(zp false [6,17,51] [] 0 0 (by decide)),(R (R Z1647 u28 28) u30 30),(R (R Z1647 u28 28) u30 30)⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56)⟩,⟨⟨Z309,(zb 62 3 (by decide)),Z309,Z309⟩,⟨Z1194,(zp true [14,25,61] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1965,(zp false [20,23,53] [] 0 0 (by decide)),Z1965,Z1965⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z499,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z499,Z499⟩,⟨(R u94 (R u92 Z1334 92) 94),(zp true [26,31,62] [] 0 0 (by decide)),(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,(zl 41 0 [40,43,45,57,9] (by decide)),(R u94 (zu 61 1 [63,57,29] (by decide)) 94)⟩,⟨⟨Z906,(zp true [11,21,41] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u94 Z1549 94),(zp false [3,20,30] [] 0 0 (by decide)),(R u94 Z1549 94),(R u94 Z1549 94)⟩,bk109.2.1.2.1.2,(zb 15 3 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 42 3 (by decide)),Z164,Z164⟩,⟨(R u94 Z1130 94),(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1768,(zp false [6,39,51] [] 0 0 (by decide)),Z1768,Z1768⟩,(zu 53 0 [52,61,37] (by decide))⟩,⟨⟨Z344,(R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78),Z344,Z344⟩,⟨(R Z1223 u56 56),(zp true [19,31,38] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1996,(zp false [39,51,53] [] 0 0 (by decide)),Z1996,Z1996⟩,(zl 57 0 [56,59,61,49,41] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,19,38] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1374,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1374,Z1374⟩,(R u43 (zl 42 0 [43,40,46,34,58,10] (by decide)) 43),(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩,⟨⟨Z958,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),Z958,Z958⟩,⟨Z1574,(zp false [3,39,63] [] 0 0 (by decide)),Z1574,Z1574⟩,bk49.1.1.2.1.2.2,(zb 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 28 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1008,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u78 78),Z1008,Z1008⟩,⟨Z1594,(zp false [5,17,30] [] 0 0 (by decide)),Z1594,Z1594⟩,bk49.1.2.2.2.1⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 53 5 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1161,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),Z1161,Z1161⟩,⟨Z1850,(zp false [17,18,54] [] 0 0 (by decide)),Z1850,Z1850⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120)⟩,⟨⟨(R u16 Z370 16),(zp true [19,31] [16] 1 0 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1266,(zp true [21,37,61] [] 0 0 (by decide)),Z1266,Z1266⟩,(R (zl 39 0 [38,37,35,55,7] (by decide)) u56 56),(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨Z724,(zp true [7,31,62] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u92 Z1450 92),(zp false [3,5,39] [] 0 0 (by decide)),(R u92 Z1450 92),(R u92 Z1450 92)⟩,bk107.2.1.2.1.1,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 33 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1067,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),Z1067,Z1067⟩,⟨Z1615,(zp false [5,33,63] [] 0 0 (by decide)),Z1615,Z1615⟩,(zl 49 1 [51,53,57,33,17] (by decide))⟩,⟨⟨Z277,(m.conC 0 (by decide)),Z277,Z277⟩,⟨Z1182,(zp true [14,21,37] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1890,(zp false [17,53,54] [] 0 0 (by decide)),Z1890,Z1890⟩,(R u120 (zu 55 1 [53,63,23] (by decide)) 120)⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,11,21] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1302,(zp true [22,31,38] [] 0 0 (by decide)),Z1302,Z1302⟩,(R u112 (zu 39 1 [35,47,7] (by decide)) 112),bk109.2.2.2.2.2.2⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u94 Z1494 94),(zp false [3,17,18] [] 0 0 (by decide)),(R u94 Z1494 94),(R u94 Z1494 94)⟩,bk109.1.2.1.2.2.1,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 39 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1108,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z1108,Z1108⟩,⟨(R u92 Z1658 92),(zp false [6,18,51] [] 0 0 (by decide)),(R u92 Z1658 92),(R u92 Z1658 92)⟩,(R (zl 51 1 [50,49,59,35,19] (by decide)) u124 124)⟩,⟨⟨Z323,(zp true [7,31] [16] 1 0 (by decide)),Z323,Z323⟩,⟨Z1200,(zp true [14,31,62] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z1976,(zp false [20,39,54] [] 0 0 (by decide)),Z1976,Z1976⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u94 Z1338 94),(zp true [31,35,41] [] 0 0 (by decide)),(R u94 Z1338 94),(R u94 Z1338 94)⟩,(zu 41 1 [33,57,9] (by decide)),(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨Z922,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z922,Z922⟩,⟨(R u94 Z1556 94),(zp false [3,23,39] [] 0 0 (by decide)),(R u94 Z1556 94),(R u94 Z1556 94)⟩,(R u112 (zu 47 1 [45,39,63] (by decide)) 112),(zb 17 3 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 44 1 (by decide)),Z182,Z182⟩,⟨(R u94 Z1136 94),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1781,(zp false [6,51,53] [] 0 0 (by decide)),Z1781,Z1781⟩,(R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56)⟩,⟨⟨Z349,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),Z349,Z349⟩,⟨(R u120 Z1231 120),(zp true [19,31,62] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2018,(zp false [51,54,57] [] 0 0 (by decide)),Z2018,Z2018⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨(R u16 Z566 16),(zp true [7,21,28] [] 0 0 (by decide)),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u92 Z1387 92),(zp false [3,57] [40] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,bk107.1.2.2.2.1.1,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨Z967,(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z967,Z967⟩,⟨Z1578,(zp false [3,57,63] [] 0 0 (by decide)),Z1578,Z1578⟩,bk113.1.1.1.2.1,(zb 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 24 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z988,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78),Z988,Z988⟩,⟨Z1583,(zp false [5,6,39] [] 0 0 (by decide)),Z1583,Z1583⟩,bk113.1.1.2.2.1⟩,⟨⟨Z189,(zb 48 2 (by decide)),Z189,Z189⟩,⟨Z1144,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),Z1144,Z1144⟩,⟨bk43.1.1.2.2.2.2,(zp false [9,30,57] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,(zu 53 1 [52,61,21] (by decide))⟩,⟨⟨(R u16 Z355 16),(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u14 14) u78 78) u124 124),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u120 Z1242 120),(zp true [21,25,28] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,(zu 38 1 [36,34,6] (by decide)),(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨(R u92 Z607 92),(zp true [7,21,61] [] 0 0 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1393 92),(zp false [17,30] [40] 1 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,bk107.2.1.1.2.1.2,(R u112 (zu 63 1 [62,61,47] (by decide)) 112)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u92 Z1024 92),(R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1604,(zp false [5,18,39] [] 0 0 (by decide)),Z1604,Z1604⟩,bk49.1.2.1.1.2.2⟩,⟨⟨bk65.2.2.1.1.1,(zb 54 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1166,(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1166,Z1166⟩,⟨Z1859,(zp false [17,20,54] [] 0 0 (by decide)),Z1859,Z1859⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨Z383,(zp true [22,61] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1279,(zp true [21,41,61] [] 0 0 (by decide)),Z1279,Z1279⟩,(R u120 (zu 39 1 [38,37,55] (by decide)) 120),(R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R u92 Z1462 92) u124 124),(zp false [3,6,18] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,bk45.1.2.2.2.1,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 37 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1091,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78),Z1091,Z1091⟩,⟨Z1620,(zp false [5,53,63] [] 0 0 (by decide)),Z1620,Z1620⟩,bk113.2.1.2.1.2.1⟩,⟨⟨(R Z295 u78 78),(zb 61 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1187,(zp true [14,21,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1939,(zp false [18,30,53] [] 0 0 (by decide)),Z1939,Z1939⟩,(R u120 (zl 55 1 [54,53,51,63,23] (by decide)) 120)⟩,⟨⟨Z459,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78),Z459,Z459⟩,⟨Z1315,(zp true [22,35,62] [] 0 0 (by decide)),Z1315,Z1315⟩,(R u109 bk107.1.2.1.1.2.2 109),(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,14,38] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u94 Z1499 94),(zp false [3,18,20] [] 0 0 (by decide)),(R u94 Z1499 94),(R u94 Z1499 94)⟩,bk45.2.1.2.2.1,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 41 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u94 Z1123 94),(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [6,23,30] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk113.2.2.1.1.1⟩,⟨⟨Z333,(zp true [11,61] [32] 0 1 (by decide)),Z333,Z333⟩,⟨Z1207,(zp true [19,21,37] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z1988,(zp false [23,30,33] [] 0 0 (by decide)),Z1988,Z1988⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,14,35] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1348 92),(zp true [31,38,41] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(zl 41 1 [40,45,33,57,9] (by decide)),(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z930,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78),Z930,Z930⟩,⟨(R u94 Z1567 94),(zp false [3,30,39] [] 0 0 (by decide)),(R u94 Z1567 94),(R u94 Z1567 94)⟩,(R u112 (R (R (zl 47 1 [46,45,39,63,15] (by decide)) u80 80) u111 111) 112),(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 25 2 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z993,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u14 14) u78 78),Z993,Z993⟩,⟨Z1587,(zp false [5,9,17] [] 0 0 (by decide)),Z1587,Z1587⟩,bk113.1.2.1.1.2.2⟩,⟨⟨Z193,(zb 51 0 (by decide)),Z193,Z193⟩,⟨Z1151,(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1151,Z1151⟩,⟨bk107.1.1.2.2.2.1,(zp false [9,51,54] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨Z360,(R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78),Z360,Z360⟩,⟨(R u120 Z1247 120),(zp true [21,25,38] [] 0 0 (by decide)),(R u120 Z1247 120),(R u120 Z1247 120)⟩,(R (zl 38 1 [39,36,46,54,6] (by decide)) u111 111),bk43.2.2.2.2.1.2⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [7,25,28] [] 0 0 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1412,(zp false [33,57] [46] 0 0 (by decide)),Z1412,Z1412⟩,bk43.2.1.2.2.1.1,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 31 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u92 Z1035 92),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1608,(zp false [5,20,51] [] 0 0 (by decide)),Z1608,Z1608⟩,bk113.1.2.1.2.2.1⟩,⟨⟨(R Z268 u14 14),(m.conC 2 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1175,(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1175,Z1175⟩,⟨Z1876,(zp false [17,30,39] [] 0 0 (by decide)),Z1876,Z1876⟩,(R u120 (zu 55 1 [54,51,39] (by decide)) 120)⟩,⟨⟨(R Z401 u80 80),(zp true [31,62] [32] 0 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1284,(zp true [21,61,62] [] 0 0 (by decide)),Z1284,Z1284⟩,(R u112 (zu 39 1 [38,47,7] (by decide)) 112),bk45.2.2.2.2.1.1⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1466,(zp false [3,6,51] [] 0 0 (by decide)),Z1466,Z1466⟩,bk45.1.2.1.2.2.2,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 38 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1096,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z1096,Z1096⟩,⟨(R u16 Z1633 16),(zp false [6,17,20] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,bk113.2.1.1.1.2.1⟩,⟨⟨(R Z299 u78 78),(m.conC 6 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1191,(zp true [14,22,62] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1959,(zp false [18,51,53] [] 0 0 (by decide)),Z1959,Z1959⟩,(R u120 (zl 55 1 [53,51,63,39,23] (by decide)) 120)⟩,⟨⟨Z488,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),Z488,Z488⟩,⟨(R (R Z1329 u28 28) u30 30),(zp true [25,31,61] [] 0 0 (by decide)),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,(zu 41 0 [33,57,9] (by decide)),(R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30)⟩,⟨⟨Z899,(zp true [11,21,35] [] 0 0 (by decide)),Z899,Z899⟩,⟨Z1518,(zp false [3,18,51] [] 0 0 (by decide)),Z1518,Z1518⟩,(R u112 bk109.2.1.2.2.2.2 112),(zb 14 3 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 42 0 (by decide)),Z159,Z159⟩,⟨Z1127,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78),Z1127,Z1127⟩,⟨Z1754,(zp false [6,30,63] [] 0 0 (by decide)),Z1754,Z1754⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z340,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),Z340,Z340⟩,⟨Z1215,(zp true [19,25,28] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z1992,(zp false [30,39,51] [] 0 0 (by decide)),Z1992,Z1992⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,19,22] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u94 Z1352 94),(zp true [31,41,61] [] 0 0 (by decide)),(R u94 Z1352 94),(R u94 Z1352 94)⟩,bk43.1.2.2.1.2.2,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩,⟨⟨Z934,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),Z934,Z934⟩,⟨(R u94 (R Z1571 u78 78) 94),(zp false [3,39,53] [] 0 0 (by decide)),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,bk49.1.1.1.2.2.1,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 26 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78),Z1001,Z1001⟩,⟨Z1591,(zp false [5,9,57] [] 0 0 (by decide)),Z1591,Z1591⟩,bk49.1.2.2.1.1⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 53 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1155,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),Z1155,Z1155⟩,⟨Z1843,(zp false [17,18,23] [] 0 0 (by decide)),Z1843,Z1843⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨Z366,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),Z366,Z366⟩,⟨Z1258,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1258,Z1258⟩,(zu 39 0 [38,37,7] (by decide)),bk107.2.2.1.2.2.2⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,31,38] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1444 92),(zp false [3,5,9] [] 0 0 (by decide)),(R u92 Z1444 92),(R u92 Z1444 92)⟩,bk43.2.2.1.1.1,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1063,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),Z1063,Z1063⟩,⟨Z1612,(zp false [5,23,53] [] 0 0 (by decide)),Z1612,Z1612⟩,bk113.2.1.1.1.1⟩,⟨⟨(R Z272 u14 14),(m.conC 8 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1179,(zp true [14,21,25] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1886,(zp false [17,39,54] [] 0 0 (by decide)),Z1886,Z1886⟩,(R u120 (zu 55 1 [53,51,63] (by decide)) 120)⟩,⟨⟨(R Z405 u80 80),(zp true [41,62] [32] 0 1 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1293,(zp true [22,26,41] [] 0 0 (by decide)),Z1293,Z1293⟩,(R u112 (zu 39 1 [37,47,7] (by decide)) 112),bk109.2.2.2.1.2.2⟩,⟨⟨(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R u16 (R Z801 u14 14) 16) u48 48)⟩,⟨(R Z1489 u30 30),(zp false [3,9,39] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,bk109.1.2.2.2.1,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 38 5 (by decide)),Z88,Z88⟩,⟨Z1102,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),Z1102,Z1102⟩,⟨(R u94 (R u92 Z1652 92) 94),(zp false [6,17,53] [] 0 0 (by decide)),(R u94 (R u92 Z1652 92) 94),(R u94 (R u92 Z1652 92) 94)⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u56 56)⟩,⟨⟨Z310,(zb 62 4 (by decide)),Z310,Z310⟩,⟨Z1196,(zp true [14,25,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z1967,(zp false [20,30,53] [] 0 0 (by decide)),Z1967,Z1967⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z500,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z500,Z500⟩,⟨(R u92 Z1335 92),(zp true [26,41,62] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(zl 41 0 [40,43,33,57,9] (by decide)),(R u94 (zu 61 1 [63,53,29] (by decide)) 94)⟩,⟨⟨Z907,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z907,Z907⟩,⟨(R u94 Z1550 94),(zp false [3,20,39] [] 0 0 (by decide)),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u45 bk43.2.2.1.1.2.2 45),(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 42 4 (by decide)),Z172,Z172⟩,⟨Z1131,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78),Z1131,Z1131⟩,⟨Z1778,(zp false [6,39,53] [] 0 0 (by decide)),Z1778,Z1778⟩,(zu 53 0 [52,37,21] (by decide))⟩,⟨⟨Z346,(R (R (zp true [13,31] [16] 1 0 (by decide)) u14 14) u78 78),Z346,Z346⟩,⟨(R Z1224 u56 56),(zp true [19,31,41] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2006,(zp false [39,51,54] [] 0 0 (by decide)),Z2006,Z2006⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,19,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1375,(zp false [3,39] [40] 0 0 (by decide)),Z1375,Z1375⟩,bk107.1.2.2.2.2.1,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨Z959,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),Z959,Z959⟩,⟨Z1575,(zp false [3,51,53] [] 0 0 (by decide)),Z1575,Z1575⟩,bk49.1.1.2.2.2.2,(zb 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 30 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1016,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u78 78),Z1016,Z1016⟩,⟨Z1596,(zp false [5,17,39] [] 0 0 (by decide)),Z1596,Z1596⟩,bk49.1.2.2.1.2.2⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 54 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1162,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),Z1162,Z1162⟩,⟨Z1853,(zp false [17,20,23] [] 0 0 (by decide)),Z1853,Z1853⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨(R u16 Z371 16),(zp true [19,31] [32] 0 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1267,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1267,Z1267⟩,(R (R (zl 39 0 [38,37,47,55,7] (by decide)) u48 48) u56 56),(zu 59 0 [58,63,51] (by decide))⟩,⟨⟨(R u16 Z727 16),(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u92 Z1451 92),(zp false [3,5,51] [] 0 0 (by decide)),(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u112 bk107.2.1.2.2.2.1 112),(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 35 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1068,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1068,Z1068⟩,⟨Z1616,(zp false [5,39,51] [] 0 0 (by decide)),Z1616,Z1616⟩,(m.sepC 50 (by decide))⟩,⟨⟨Z285,(m.conC 1 (by decide)),Z285,Z285⟩,⟨Z1183,(zp true [14,21,38] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨bk45.1.1.2.2.1,(zp false [18,20,51] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R u120 (zu 55 1 [51,63,39] (by decide)) 120)⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,11,31] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1304,(zp true [22,31,41] [] 0 0 (by decide)),Z1304,Z1304⟩,(R u120 (zu 39 1 [35,55,7] (by decide)) 120),bk109.2.2.2.2.2.1⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u94 Z1495 94),(zp false [3,17,23] [] 0 0 (by decide)),(R u94 Z1495 94),(R u94 Z1495 94)⟩,bk109.1.2.1.1.2,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 39 3 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1111,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),Z1111,Z1111⟩,⟨(R u94 (R u92 Z1662 92) 94),(zp false [6,20,39] [] 0 0 (by decide)),(R u94 (R u92 Z1662 92) 94),(R u94 (R u92 Z1662 92) 94)⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z328,(R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u78 78),Z328,Z328⟩,⟨Z1201,(zp true [14,35,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1979,(zp false [20,51,53] [] 0 0 (by decide)),Z1979,Z1979⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u94 (R u92 Z1344 92) 94),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,(zl 41 1 [40,43,45,33,57] (by decide)),(m.sepC 62 (by decide))⟩,⟨⟨Z925,(zp true [11,35,41] [] 0 0 (by decide)),Z925,Z925⟩,⟨(R u94 Z1558 94),(zp false [3,23,51] [] 0 0 (by decide)),(R u94 Z1558 94),(R u94 Z1558 94)⟩,(R u112 (zu 47 1 [43,39,63] (by decide)) 112),(zb 17 4 (by decide))⟩⟩,⟨⟨⟨Z184,(m.conC 4 (by decide)),Z184,Z184⟩,⟨(R u94 Z1138 94),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1782,(zp false [6,51,54] [] 0 0 (by decide)),Z1782,Z1782⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨Z350,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),Z350,Z350⟩,⟨(R u120 Z1234 120),(zp true [21,22,25] [] 0 0 (by decide)),(R u120 Z1234 120),(R u120 Z1234 120)⟩,(zl 38 0 [39,36,46,54,6] (by decide)),(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨(R u16 Z570 16),(zp true [7,21,35] [] 0 0 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u92 Z1388 92),(zp false [5,57] [40] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,bk107.1.2.2.1.2.1,(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨Z983,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),Z983,Z983⟩,⟨Z1579,(zp false [5,6,17] [] 0 0 (by decide)),Z1579,Z1579⟩,bk113.1.1.1.2.2.1,(zb 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 24 3 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z989,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78),Z989,Z989⟩,⟨Z1584,(zp false [5,6,51] [] 0 0 (by decide)),Z1584,Z1584⟩,bk113.1.1.2.1.2.1⟩,⟨⟨Z190,(zb 48 3 (by decide)),Z190,Z190⟩,⟨Z1148,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),Z1148,Z1148⟩,⟨bk43.1.1.2.2.2.1,(zp false [9,30,63] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,(R u120 (zu 53 1 [55,49,61] (by decide)) 120)⟩,⟨⟨Z356,(R (R (R (zp true [13,59] [32] 0 0 (by decide)) u14 14) u78 78) u124 124),Z356,Z356⟩,⟨(R u120 Z1243 120),(zp true [21,25,31] [] 0 0 (by decide)),(R u120 Z1243 120),(R u120 Z1243 120)⟩,(zu 38 1 [36,54,6] (by decide)),(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨(R Z613 u80 80),(zp true [7,21,62] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1394 92),(zp false [17,39] [40] 1 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R (R u107 (zl 42 1 [43,40,46,34,58,10] (by decide)) 107) u111 111),(zu 63 1 [62,61,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u92 Z1026 92),(R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1605,(zp false [5,20,23] [] 0 0 (by decide)),Z1605,Z1605⟩,bk113.1.2.2.1.1⟩,⟨⟨Z244,(m.conC 9 (by decide)),Z244,Z244⟩,⟨Z1167,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),Z1167,Z1167⟩,⟨Z1862,(zp false [17,23,30] [] 0 0 (by decide)),Z1862,Z1862⟩,(R u120 (zu 55 1 [54,53,63] (by decide)) 120)⟩,⟨⟨Z386,(zp true [26,61] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1280,(zp true [21,41,62] [] 0 0 (by decide)),Z1280,Z1280⟩,(R u112 (zu 39 1 [38,35,47] (by decide)) 112),(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R u92 Z1463 92) u124 124),(zp false [3,6,23] [] 0 0 (by decide)),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,bk45.2.1.1.1.1,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 37 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1093,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),Z1093,Z1093⟩,⟨Z1621,(zp false [5,57,63] [] 0 0 (by decide)),Z1621,Z1621⟩,bk113.2.1.2.1.1⟩,⟨⟨Z296,(zb 61 4 (by decide)),Z296,Z296⟩,⟨Z1188,(zp true [14,22,26] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1943,(zp false [18,33,39] [] 0 0 (by decide)),Z1943,Z1943⟩,(R u120 (zl 55 1 [54,53,51,39,23] (by decide)) 120)⟩,⟨⟨Z474,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u78 78),Z474,Z474⟩,⟨Z1316,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1316,Z1316⟩,(R u109 bk107.1.2.1.2.1.1 109),(R (zl 61 0 [60,63,57,53,29] (by decide)) u30 30)⟩,⟨⟨Z883,(zp true [11,14,61] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u94 Z1500 94),(zp false [3,18,23] [] 0 0 (by decide)),(R u94 Z1500 94),(R u94 Z1500 94)⟩,bk45.2.1.2.2.2.1,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 41 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1124,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1124,Z1124⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,23,63] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk113.2.2.2.1.1⟩,⟨⟨Z334,(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),Z334,Z334⟩,⟨Z1209,(zp true [19,21,62] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z1989,(zp false [23,33,63] [] 0 0 (by decide)),Z1989,Z1989⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,14,37] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1349 92),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,bk43.1.2.2.2.2.2,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨Z931,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u78 78),Z931,Z931⟩,⟨(R u94 (R Z1568 u78 78) 94),(zp false [3,30,51] [] 0 0 (by decide)),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,(R u112 (R (R (zl 47 1 [46,43,39,63,15] (by decide)) u80 80) u111 111) 112),(zb 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 25 5 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z995,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78),Z995,Z995⟩,⟨Z1588,(zp false [5,9,23] [] 0 0 (by decide)),Z1588,Z1588⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113)⟩,⟨⟨Z194,(zb 51 2 (by decide)),Z194,Z194⟩,⟨Z1152,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),Z1152,Z1152⟩,⟨Z1837,(zp false [9,51,57] [] 0 0 (by decide)),Z1837,Z1837⟩,(zl 53 1 [52,49,61,37,21] (by decide))⟩,⟨⟨(R u16 Z361 16),(R (R (zp true [13,61] [32] 0 0 (by decide)) u14 14) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1248,(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),Z1248,Z1248⟩,(R (zl 38 1 [39,34,46,54,6] (by decide)) u111 111),bk43.2.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,25,31] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1440 92),(zp false [39,57] [40] 0 0 (by decide)),(R u92 Z1440 92),(R u92 Z1440 92)⟩,bk43.2.1.2.1.1,(R u120 (R u112 (zu 63 1 [61,55,47] (by decide)) 112) 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 31 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),Z1038,Z1038⟩,⟨Z1609,(zp false [5,20,53] [] 0 0 (by decide)),Z1609,Z1609⟩,bk113.1.2.2.2.2.1⟩,⟨⟨(R Z269 u14 14),(zb 59 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1176,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),Z1176,Z1176⟩,⟨Z1877,(zp false [17,30,54] [] 0 0 (by decide)),Z1877,Z1877⟩,(R u120 (zu 55 1 [54,51,23] (by decide)) 120)⟩,⟨⟨Z402,(zp true [35,41] [32] 0 1 (by decide)),Z402,Z402⟩,⟨Z1286,(zp true [22,25,28] [] 0 0 (by decide)),Z1286,Z1286⟩,(R u120 (zu 39 1 [38,55,7] (by decide)) 120),bk45.2.2.2.1.1⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1477,(zp false [3,6,54] [] 0 0 (by decide)),Z1477,Z1477⟩,bk45.2.1.1.2.2.2,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 38 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1098,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),Z1098,Z1098⟩,⟨Z1634,(zp false [6,17,30] [] 0 0 (by decide)),Z1634,Z1634⟩,(m.sepC 51 (by decide))⟩,⟨⟨Z300,(zb 62 1 (by decide)),Z300,Z300⟩,⟨Z1192,(zp true [14,25,26] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1962,(zp false [18,51,54] [] 0 0 (by decide)),Z1962,Z1962⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z489,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78),Z489,Z489⟩,⟨(R (R Z1330 u28 28) u30 30),(zp true [25,31,62] [] 0 0 (by decide)),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(zl 41 0 [40,43,45,33,57] (by decide)),(R (zl 61 0 [63,57,53,45,29] (by decide)) u30 30)⟩,⟨⟨Z904,(zp true [11,21,37] [] 0 0 (by decide)),Z904,Z904⟩,⟨(R u94 Z1546 94),(zp false [3,18,54] [] 0 0 (by decide)),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u112 bk109.2.2.1.1.2 112),(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 42 1 (by decide)),Z160,Z160⟩,⟨Z1128,(R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78),Z1128,Z1128⟩,⟨Z1755,(zp false [6,33,39] [] 0 0 (by decide)),Z1755,Z1755⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z341,(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),Z341,Z341⟩,⟨Z1218,(zp true [19,31,35] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z1993,(zp false [33,39,57] [] 0 0 (by decide)),Z1993,Z1993⟩,(zu 57 0 [61,49,41] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,19,31] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1360,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),Z1360,Z1360⟩,bk43.1.2.1.2.2.2,(zl 62 1 [63,60,58,54,30] (by decide))⟩,⟨⟨Z941,(R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78),Z941,Z941⟩,⟨Z1572,(zp false [3,39,54] [] 0 0 (by decide)),Z1572,Z1572⟩,bk49.1.1.1.1.2.1,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 26 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1002,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u78 78),Z1002,Z1002⟩,⟨Z1592,(zp false [5,17,20] [] 0 0 (by decide)),Z1592,Z1592⟩,bk49.1.2.1.2.2.1⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 53 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1159,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1159,Z1159⟩,⟨Z1847,(zp false [17,18,39] [] 0 0 (by decide)),Z1847,Z1847⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨(R u16 Z367 16),(zp true [14,41] [32] 0 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1260,(zp true [21,35,61] [] 0 0 (by decide)),Z1260,Z1260⟩,(zu 39 0 [38,35,7] (by decide)),bk107.2.2.2.2.2.2⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 Z1445 92),(zp false [3,5,23] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u112 bk107.2.1.2.1.2.2 112),(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1064,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),Z1064,Z1064⟩,⟨Z1613,(zp false [5,23,63] [] 0 0 (by decide)),Z1613,Z1613⟩,bk113.1.2.2.2.2.2⟩,⟨⟨(R Z273 u14 14),(zb 59 4 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1180,(zp true [14,21,31] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1888,(zp false [17,51,53] [] 0 0 (by decide)),Z1888,Z1888⟩,(R u120 (zu 55 1 [53,51,23] (by decide)) 120)⟩,⟨⟨Z406,(zp true [61,62] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1299,(zp true [22,26,62] [] 0 0 (by decide)),Z1299,Z1299⟩,(R u120 (zu 39 1 [37,55,7] (by decide)) 120),bk109.2.2.2.1.2.1⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1490 u30 30),(zp false [3,9,57] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,bk109.2.1.1.1.1,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 39 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1105,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78),Z1105,Z1105⟩,⟨(R u94 Z1653 94),(zp false [6,17,54] [] 0 0 (by decide)),(R u94 Z1653 94),(R u94 Z1653 94)⟩,(R u120 (zu 51 1 [49,55,19] (by decide)) 120)⟩,⟨⟨Z320,(zb 62 5 (by decide)),Z320,Z320⟩,⟨Z1198,(zp true [14,26,62] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z1969,(zp false [20,33,51] [] 0 0 (by decide)),Z1969,Z1969⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z501,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z501,Z501⟩,⟨(R u92 Z1336 92),(zp true [26,61,62] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,(zu 41 1 [45,33,9] (by decide)),(R u94 (zu 61 1 [57,53,29] (by decide)) 94)⟩,⟨⟨Z908,(zp true [11,21,61] [] 0 0 (by decide)),Z908,Z908⟩,⟨(R u94 Z1552 94),(zp false [3,20,51] [] 0 0 (by decide)),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u45 bk43.2.2.1.2.1.1 45),(zb 17 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 42 5 (by decide)),Z176,Z176⟩,⟨(R u94 Z1132 94),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1779,(zp false [6,39,54] [] 0 0 (by decide)),Z1779,Z1779⟩,(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨Z347,(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),Z347,Z347⟩,⟨(R Z1225 u56 56),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2008,(zp false [39,57,63] [] 0 0 (by decide)),Z2008,Z2008⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,21,22] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1383 u28 28),(zp false [3,39] [40] 1 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,bk107.1.2.2.2.1.2,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨Z960,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),Z960,Z960⟩,⟨Z1576,(zp false [3,51,54] [] 0 0 (by decide)),Z1576,Z1576⟩,bk49.1.1.2.2.2.1,(zb 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 30 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u92 Z1017 92),(R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1599,(zp false [5,17,51] [] 0 0 (by decide)),Z1599,Z1599⟩,bk49.1.2.2.1.2.1⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 54 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1163,(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1163,Z1163⟩,⟨Z1855,(zp false [17,20,30] [] 0 0 (by decide)),Z1855,Z1855⟩,(R u120 (zu 54 1 [55,62,22] (by decide)) 120)⟩,⟨⟨Z376,(zp true [21,37] [16] 0 0 (by decide)),Z376,Z376⟩,⟨Z1275,(zp true [21,38,61] [] 0 0 (by decide)),Z1275,Z1275⟩,(R (R (zl 39 0 [38,35,47,55,7] (by decide)) u48 48) u56 56),(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨(R u16 Z732 16),(zp true [7,35,61] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1453 92),(zp false [3,5,53] [] 0 0 (by decide)),(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u112 bk107.2.1.2.2.1.2 112),(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 35 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1070,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),Z1070,Z1070⟩,⟨Z1617,(zp false [5,39,53] [] 0 0 (by decide)),Z1617,Z1617⟩,bk49.2.1.2.1.2.1⟩,⟨⟨Z286,(zb 61 0 (by decide)),Z286,Z286⟩,⟨Z1184,(zp true [14,21,41] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨bk109.1.1.2.1.1,(zp false [18,23,30] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R u120 (zu 55 1 [51,63,23] (by decide)) 120)⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,11,61] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1305,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1305,Z1305⟩,(R u120 (R u112 (zu 39 1 [47,55,7] (by decide)) 112) 120),bk109.2.2.2.2.1⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u94 Z1496 94),(zp false [3,17,39] [] 0 0 (by decide)),(R u94 Z1496 94),(R u94 Z1496 94)⟩,bk109.2.1.2.1.1,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 39 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1114,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1114,Z1114⟩,⟨(R u94 (R u92 Z1664 92) 94),(zp false [6,20,51] [] 0 0 (by decide)),(R u94 (R u92 Z1664 92) 94),(R u94 (R u92 Z1664 92) 94)⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z330,(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),Z330,Z330⟩,⟨Z1203,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1203,Z1203⟩,⟨Z1985,(zp false [20,51,54] [] 0 0 (by decide)),Z1985,Z1985⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u94 (R u92 Z1345 92) 94),(zp true [31,35,61] [] 0 0 (by decide)),(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,(zl 41 1 [40,43,45,33,9] (by decide)),(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨Z926,(zp true [11,35,62] [] 0 0 (by decide)),Z926,Z926⟩,⟨(R u94 Z1560 94),(zp false [3,23,57] [] 0 0 (by decide)),(R u94 Z1560 94),(R u94 Z1560 94)⟩,(R u112 (R (zl 47 1 [46,45,43,39,63] (by decide)) u111 111) 112),(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Z185,(m.conC 10 (by decide)),Z185,Z185⟩,⟨(R u94 Z1139 94),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1784,(zp false [6,51,57] [] 0 0 (by decide)),Z1784,Z1784⟩,(zl 53 0 [52,49,61,37,21] (by decide))⟩,⟨⟨Z351,(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78),Z351,Z351⟩,⟨(R u120 Z1236 120),(zp true [21,22,37] [] 0 0 (by decide)),(R u120 Z1236 120),(R u120 Z1236 120)⟩,(zl 38 0 [39,34,46,54,6] (by decide)),(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨(R u16 Z576 16),(zp true [7,21,37] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1389 92),(zp false [6,17] [40] 1 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,bk107.1.2.2.1.2.2,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨Z984,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),Z984,Z984⟩,⟨Z1580,(zp false [5,6,18] [] 0 0 (by decide)),Z1580,Z1580⟩,bk113.1.1.1.2.2.2,(zb 23 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
