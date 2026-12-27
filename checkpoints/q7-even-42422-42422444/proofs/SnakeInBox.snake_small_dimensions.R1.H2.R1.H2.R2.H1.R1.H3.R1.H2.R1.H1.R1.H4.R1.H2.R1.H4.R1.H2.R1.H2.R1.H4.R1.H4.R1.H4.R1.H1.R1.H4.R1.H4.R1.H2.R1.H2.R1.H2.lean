import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s39159 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 90117) (lf 90117)) (node (lf 15944730714125) (lf 837755296893321244) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524279119897) (lf 1103489670777962516) (lf 66524279119897) (lf 66524279119897)) (node (lf 1576329145188204574) (lf 7305793435686459179020) (lf 1576329145188204574) (lf 1576329145188204574))) (node (node (lf 9731907717) (lf 3506553) (lf 9731907717) (lf 9731907717)) (node (lf 55528894341157) (lf 819754095073476660) (lf 55528894341157) (lf 55528894341157)) (node (lf 6644342851) (lf 1103490773510832196) (lf 6644342851) (lf 6644342851)) (node (lf 61030076833871) (lf 6125039690877872898070) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715085) (lf 963869285364187188) (lf 10805715085) (lf 10805715085)) (node (lf 1351106279510409228) (lf 9371909859828724056118) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129206509478091) (lf 8191047997842755108872) (lf 129206509478091) (lf 129206509478091)) (node (lf 2089087) (lf 6272631663363885400096) (lf 2089087) (lf 2089087))) (node (node (lf 47830836387863) (lf 1144042957273284714) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170899) (lf 112158239719496) (lf 12148170899) (lf 12148170899)) (node (lf 14027432081) (lf 7674755336560062316552) (lf 14027432081) (lf 14027432081)) (node (lf 3211553) (lf 7231979454286396899370) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 720662262378037388) (lf 954848889621086236) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105016045559963) (lf 1103478676466827296) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913040483) (lf 7305604288900155785236) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000833945388945089052676) (lf 774702707851493400) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144912193109417990) (lf 954862082686779444) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 46734143692867) (lf 5534653800828964536328) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040960177) (lf 7231871356900223533078) (lf 16040960177) (lf 16040960177))) (node (node (lf 3422740499) (lf 112159514787904) (lf 3422740499) (lf 3422740499)) (node (lf 8707709976289488486564) (lf 102262635036730) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1495239061920055308) (lf 7231862342004387381256) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3227907) (lf 7231952427191074488352) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 7527082313574408159256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 99517816152213) (lf 9371999943915899535436) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 7674512144379207122956) (lf 1744981) (lf 1744981)) (node (lf 3309867) (lf 7305766438277950718008) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 2483134469) (lf 2483134469)) (node (lf 35736342749213) (lf 6863008545114027376684) (lf 35736342749213) (lf 35736342749213)) (node (lf 851282596235411612) (lf 1103503965503078436) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 61029808365607) (lf 7305658332095684329492) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 385041) (lf 83572212826136) (lf 385041) (lf 385041)) (node (lf 1450149) (lf 98962892423220) (lf 1450149) (lf 1450149)) (node (lf 47833655337027) (lf 6051198663690790535176) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007251) (lf 7305766419586253045782) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122323) (lf 139646432968711) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 6845694016) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 7231889363602151653384) (lf 5436465227) (lf 5436465227)) (node (lf 3244301) (lf 6789149506826970382372) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462613) (lf 954846689523925016) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638307581975) (lf 139646433427556) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672326) (lf 6789095450437302304780) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3408183) (lf 7674728344649111994430) (lf 3408183) (lf 3408183)))) (node (node (node (lf 73735) (lf 3260783) (lf 73735) (lf 73735)) (node (lf 2886000675) (lf 1144008871808335916) (lf 2886000675) (lf 2886000675)) (node (lf 139650796044462) (lf 1103489672657010736) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407411962059) (lf 7674701299961603538964) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 954857688062918700) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 100060390490166) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453701) (lf 6272568599774962565128) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800679) (lf 6789122479731647971354) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516071190661) (lf 1144026464867303500) (lf 99516071190661) (lf 99516071190661)) (node (lf 1369129474381414416) (lf 1144030862041055296) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16040714443) (lf 7674674271766769500168) (lf 16040714443) (lf 16040714443)) (node (lf 3277079) (lf 7674674288259443916838) (lf 3277079) (lf 3277079))) (node (node (lf 12416393353) (lf 1053925882802765848) (lf 12416393353) (lf 12416393353)) (node (lf 135801968320663) (lf 1103492968507588616) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430150809) (lf 7305658327697637818380) (lf 14430150809) (lf 14430150809)) (lf 3326271)))) (node (node (node (node (lf 155659) (lf 3391821) (lf 155659) (lf 155659)) (node (lf 1279038238836817932) (lf 918820090991345692) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11511308769138242387992) (lf 1103469879702585366) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1827023) (lf 6051207677487115059220) (lf 1827023) (lf 1827023))) (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 12148056227) (lf 7896044232040197341236) (lf 12148056227) (lf 12148056227)) (node (lf 97322144410151951708749891) (lf 1103512763743715396) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13503584176538449985582) (lf 7231844335302459260950) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 11879456905) (lf 98965375615028) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577771) (lf 100063612026934) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198019) (lf 6789122469836043321352) (lf 13893198019) (lf 13893198019)) (node (lf 140204310257855) (lf 7305649331493499338784) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84023517438318590189256710) (lf 6641530511643681980440) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 117655797940296) (lf 12550824099) (lf 12550824099)) (node (lf 5704933443) (lf 5534689831825006821388) (lf 5704933443) (lf 5704933443)) (node (lf 3326241) (lf 7231952435987167510576) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 846764701413179532) (lf 1053928081826021404) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105015911211163) (lf 1103490771094913056) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 6493974571253223391252) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479126669) (lf 83571943931928) (lf 112710479126669) (lf 112710479126669)) (node (lf 819750800901554310) (lf 98964100153396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 55531042054213) (lf 6124949611188743929864) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941681) (lf 6494019608349008805910) (lf 1941681) (lf 1941681))) (node (node (lf 10403094675) (lf 6711410695) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488437388) (lf 963872582892437562) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 8191093033839028895752) (lf 112713566560397) (lf 112713566560397)) (node (lf 3318163) (lf 8781478929385495396384) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301653) (lf 810731503863889944) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857885867424759972) (lf 116556286427220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 186922681532436) (lf 6051207673089068548108) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178801) (lf 7305793459875714990136) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 4630814725) (lf 4630814725)) (node (lf 10625612834976808796184) (lf 9371765739143089799212) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 69823350956087) (lf 1103486373450989606) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012121219142) (lf 6789194534027151147028) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647179) (lf 85770967187484) (lf 647179) (lf 647179)) (node (lf 1515697) (lf 1053941275965571124) (lf 1515697) (lf 1515697)) (node (lf 56630687899719) (lf 6789068426640514777096) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023603) (lf 7305793441184017317910) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 112159246352456) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 954875276826345536) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 8191120055436793167880) (lf 5302214727) (lf 5302214727)) (node (lf 3162383) (lf 7231979450987862016036) (lf 3162383) (lf 3162383))) (node (node (lf 10805780631) (lf 1053925882802470936) (lf 10805780631) (lf 10805780631)) (node (lf 101717107957927) (lf 1103458883646619656) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134471) (lf 6051252709085342334988) (lf 14430134471) (lf 14430134471)) (node (lf 3277113) (lf 8191246189211708604484) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 11476967587) (lf 954857687056285740) (lf 11476967587) (lf 11476967587)) (node (lf 35738356228129) (lf 1103503966308384816) (lf 35738356228129) (lf 35738356228129)) (node (lf 1071986469458690250) (lf 7674737328758622568468) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187857) (lf 94567060504620) (lf 1187857) (lf 1187857)) (node (lf 6862972516324592599178) (lf 100062269538358) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1477224663142154308) (lf 7231799291609604079624) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7986798647) (lf 7305649328194964455450) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136348821) (lf 1144030862913814612) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686289) (lf 117655797940288) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 7305766411889671651336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3490073) (lf 7305766428382346068006) (lf 3490073) (lf 3490073))) (node (node (lf 85231410240267290920763402) (lf 1053925883742339096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 1103463281961631756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967005387) (lf 7231916387398939181068) (lf 14967005387) (lf 14967005387)) (lf 3457347)))) (node (node (node (node (lf 548883) (lf 3539277) (lf 548883) (lf 548883)) (node (lf 103914654638235) (lf 85768752594972) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622745) (lf 1103483073842315286) (lf 12416622745) (lf 12416622745)) (node (lf 17114587351) (lf 6789077440436839301140) (lf 17114587351) (lf 17114587351))) (node (node (lf 1155211) (lf 100064618266635) (lf 1155211) (lf 1155211)) (node (lf 810742502000967812) (lf 954862082686713908) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15235326147) (lf 1103512763877933126) (lf 15235326147) (lf 15235326147)) (node (lf 16040943791) (lf 6272631657866327261206) (lf 16040943791) (lf 16040943791))) (node (node (lf 14027202705) (lf 100059853537291) (lf 14027202705) (lf 14027202705)) (node (lf 130303739125901) (lf 102259413745722) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 7453205256490795139080) (lf 1679437) (lf 1679437)) (node (lf 140204243140798) (lf 7231871362397781671968) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 100615582834835) (lf 702645112806801432) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638464533) (lf 8053899336) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745107) (lf 6124985642184786214924) (lf 1745107) (lf 1745107)) (node (lf 3211559) (lf 7231979457584931782704) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (node (lf 6375612447) (lf 85769960865820) (lf 6375612447) (lf 6375612447)) (node (lf 846779546229620890) (lf 1103512761327796256) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15772442787) (lf 7305631310497920057364) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552835717) (lf 954846692946640920) (lf 112711552835717) (lf 112711552835717)) (node (lf 1368229) (lf 7896161325630509187124) (lf 1368229) (lf 1368229)) (node (lf 117111747289221) (lf 7231754255613330292744) (lf 117111747289221) (lf 117111747289221)) (node (lf 974931) (lf 7674638250666331865110) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 9060532288) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 102262635282490) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323533) (lf 7010510420318724866056) (lf 130306155323533) (lf 130306155323533)) (node (lf 3178761) (lf 7305793446681575456800) (lf 3178761) (lf 3178761))) (node (node (lf 18143619751945) (lf 819738699897421848) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857885867424645268) (lf 1144030862041350228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295802005) (lf 6789077436038792790028) (lf 14295802005) (lf 14295802005)) (node (lf 3309873) (lf 8781532985775163473976) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3359083) (lf 13221568645) (lf 13221568645)) (node (lf 88521223381137) (lf 94562832351276) (lf 88521223381137) (lf 88521223381137)) (node (lf 96114251527134608588390430) (lf 1103503965637296166) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61030076604459) (lf 7453277320681902964756) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647215) (lf 954848892238331932) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 9371999930721760002100) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 7453151213295266594824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108019663920054450) (lf 8781532967083465801750) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 83418980840614172431630340) (lf 8053653515) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16040452263) (lf 1053954470104891456) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 7305703361494888349704) (lf 7449731143) (lf 7449731143)) (node (lf 3293455) (lf 8191246171619522560036) (lf 3293455) (lf 3293455))) (node (node (lf 88520954912905) (lf 954846689523990552) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107859607) (lf 1103472077786349576) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650887) (lf 6789122472035066576908) (lf 16577650887) (lf 16577650887)) (node (lf 3440955) (lf 7674755370644922777670) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3473779) (lf 1122313) (lf 1122313)) (node (lf 12013854883) (lf 1053936878858616876) (lf 12013854883) (lf 12013854883)) (node (lf 35737953509409) (lf 1103490772705525816) (lf 35737953509409) (lf 35737953509409)) (node (lf 1941739) (lf 8781587009179482718228) (lf 1941739) (lf 1941739))) (node (node (lf 5435957261) (lf 94567060668460) (lf 5435957261) (lf 5435957261)) (node (lf 8633913991695749628042) (lf 1144014369366474806) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 8191029983444245594120) (lf 1663051) (lf 1663051)) (node (lf 16577650871) (lf 7305703371390492999706) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957885309074) (lf 117657073287254) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466419) (lf 8053882944) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 7453367386077380771848) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3277083) (lf 7453376409769309945894) (lf 3277083) (lf 3277083))) (node (node (lf 102814874558611) (lf 774704905868115996) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953558581) (lf 1103496267310956556) (lf 35737953558581) (lf 35737953558581)) (node (lf 14899888330) (lf 7010591487311040937996) (lf 14899888330) (lf 14899888330)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 1138821) (lf 1138821)) (node (lf 88521223348365) (lf 85769960620060) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629418) (lf 1103496267982045206) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826977) (lf 7674521155976508391444) (lf 1826977) (lf 1826977))) (node (node (lf 1155085) (lf 116557292929035) (lf 1155085) (lf 1155085)) (node (lf 56628540203047) (lf 1053941275965259828) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161633475) (lf 1103503968455868496) (lf 14161633475) (lf 14161633475)) (node (lf 140203773485231) (lf 8191093041535610290198) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812111379) (lf 102263642062906) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577741) (lf 102261292793914) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 6272631650169745866760) (lf 44535388872717) (lf 44535388872717)) (node (lf 991297) (lf 7231916398394055458848) (lf 991297) (lf 991297))) (node (node (lf 819738705199775878) (lf 6715425574329711493144) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1387137825643986964) (lf 963882478497087564) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134467) (lf 7010429357724455305228) (lf 14430134467) (lf 14430134467)) (node (lf 3326247) (lf 8191237171017337569328) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 4228112407) (lf 810742495222071340) (lf 4228112407) (lf 4228112407)) (node (lf 12685107357) (lf 1103486373316771876) (lf 12685107357) (lf 12685107357)) (node (lf 1603336999258325028) (lf 7674584206371291693076) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046280383705464964) (lf 83571944243224) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416508041) (lf 9371900851529957670964) (lf 12416508041) (lf 12416508041)) (node (lf 116561454579844) (lf 8190984947447971807240) (lf 116561454579844) (lf 116561454579844)) (node (lf 679987) (lf 7674674279463350894614) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 128652189450304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 112155286896704) (lf 7449468971) (lf 7449468971)) (node (lf 1062963875027697804) (lf 7674593206973476683784) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3293449) (lf 7453376406470775062560) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345598996) (lf 837753101628162072) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 34638441930791) (lf 1144031961552978006) (lf 34638441930791) (lf 34638441930791)) (node (lf 47834326425623) (lf 7453160222693544607756) (lf 47834326425623) (lf 47834326425623)) (node (lf 3473717) (lf 7674755362948341383224) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3506539) (lf 11074183301) (lf 11074183301)) (node (lf 88521156264080) (lf 94564711399468) (lf 88521156264080) (lf 88521156264080)) (node (lf 140200551866543) (lf 1103490771766001706) (lf 140200551866543) (lf 140200551866543)) (node (lf 1630361895557480490) (lf 7305739396888977145876) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433745) (lf 85769960259595) (lf 1433745) (lf 1433745)) (node (lf 90068884478223274941366282) (lf 7896044233139708969014) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113263053914246) (lf 5682272789415183171592) (lf 113263053914246) (lf 113263053914246)) (node (lf 8523817079) (lf 7674755344256643710998) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136283283) (lf 112159246549068) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369129474381430828) (lf 116554944118848) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14966989007) (lf 7010591485112017682440) (lf 14966989007) (lf 14966989007)) (node (lf 3227925) (lf 7010591501604692099110) (lf 3227925) (lf 3227925))) (node (node (lf 12416393365) (lf 918817894920978456) (lf 12416393365) (lf 12416393365)) (node (lf 100617327796375) (lf 1103483072902791176) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 7453205258689818394636) (lf 135804653068487) (lf 135804653068487)) (lf 3211583))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8338730055520019054755) (lf 7527091336166825705524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11806208975238511067168) (lf 1103489673596534846) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1941677) (lf 7231817313704694988822) (lf 1941677) (lf 1941677))) (node (node (lf 3288604689) (lf 98965106786356) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 954863184614424630) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175328513094859710474) (lf 7231817306008113594376) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2007277) (lf 7674728324857902694426) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 9329115236) (lf 1237015) (lf 1237015)) (node (lf 3959840787) (lf 139646433280064) (lf 3959840787) (lf 3959840787)) (node (lf 14027448525) (lf 7453376393276635529224) (lf 14027448525) (lf 14027448525)) (node (lf 3473693) (lf 7231952432688632627242) (lf 3473693) (lf 3473693))) (node (node (lf 837755303000948874) (lf 810733702887145500) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 66524816023607) (lf 1103472078591655956) (lf 66524816023607) (lf 66524816023607)) (node (lf 122059885199514) (lf 7674674273965792755724) (lf 122059885199514) (lf 122059885199514)) (lf 3408201))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (node (lf 18143888187405) (lf 8633913981795782049820) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524816023577) (lf 1103490770289606676) (lf 66524816023577) (lf 66524816023577)) (node (lf 12913288357382309134366) (lf 8781532961585907662860) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 10268778629) (lf 3539321) (lf 10268778629) (lf 10268778629)) (node (lf 55528894275589) (lf 819754096281436212) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033746499) (lf 1103492972534120516) (lf 5033746499) (lf 5033746499)) (node (lf 61030076833839) (lf 6493974572352735019030) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456909) (lf 963869285632622644) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 1053942375477182518) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 6051252706886319079432) (lf 13758980291) (lf 13758980291)) (node (lf 69826438225983) (lf 6493992592248802672672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47832447000599) (lf 139646433427463) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550856883) (lf 1144026463994478664) (lf 12550856883) (lf 12550856883)) (node (lf 1712273) (lf 8781559980984648679432) (lf 1712273) (lf 1712273)) (node (lf 3244321) (lf 7305793452179133595690) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 846764701413228692) (lf 954848890963263516) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 103916399648939) (lf 1103483074513403936) (lf 103916399648939) (lf 103916399648939)) (node (lf 7181475939) (lf 6051252713483388846100) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000834017446539126980612) (lf 810731504870522904) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811120685952352403462) (lf 963869282075738164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530236715075) (lf 5682227753418909384712) (lf 55530236715075) (lf 55530236715075)) (node (lf 1958097) (lf 7305658333195195957270) (lf 1958097) (lf 1958097))) (node (node (lf 5570224147) (lf 116557292929088) (lf 5570224147) (lf 5570224147)) (node (lf 8707655931444491223180) (lf 918836586618650682) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 7305649318299359805448) (lf 114912724082885) (lf 114912724082885)) (node (lf 3252619) (lf 7305739403486046912544) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 7822230218754297856024) (lf 1253401) (lf 1253401)) (node (lf 103916265447573) (lf 1144026463994839116) (lf 103916265447573) (lf 103916265447573)) (node (lf 186922681647172) (lf 8191020978444014092300) (lf 186922681647172) (lf 186922681647172)) (node (lf 3440941) (lf 7674701319752812838968) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 4630618117) (lf 4630618117)) (node (lf 35736342732825) (lf 819749694476828716) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 1103512761596231716) (lf 1564735) (lf 1564735)) (node (lf 56631493189671) (lf 7674593213570546450452) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647185) (lf 1143997877296545816) (lf 647185) (lf 647185)) (node (lf 1515685) (lf 1053941275965554740) (lf 1515685) (lf 1515685)) (node (lf 56629748359235) (lf 6124985639985762959368) (lf 56629748359235) (lf 56629748359235)) (node (lf 2007219) (lf 7674701301061115166742) (lf 2007219) (lf 2007219))) (node (node (lf 29139004497941) (lf 139647037456448) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 128649974579264) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 7305676339897124077576) (lf 5436465223) (lf 5436465223)) (node (lf 3260685) (lf 7305658340891777351716) (lf 3260685) (lf 3260685))) (node (node (lf 10268893333) (lf 963853888912883736) (lf 10268893333) (lf 10268893333)) (node (lf 65424633159703) (lf 128650914381926) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672278) (lf 7010456379322219577356) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3424567) (lf 7674737351848366751806) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 3422871587) (lf 94566053642284) (lf 3422871587) (lf 3422871587)) (node (lf 139650796011694) (lf 1103490772168654896) (lf 139650796011694) (lf 139650796011694)) (node (lf 131407411962027) (lf 7305793440084505690132) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 954857688331354156) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 918834384642506806) (lf 129205167038635) (lf 129205167038635)) (node (lf 40136939708425) (lf 6493929528659879837704) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800663) (lf 7010483408616565243930) (lf 8523800663) (lf 8523800663))) (node (node (lf 117110136316053) (lf 116557293060180) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 117654455763008) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 8191183105831576469512) (lf 14966972615) (lf 14966972615)) (node (lf 3293463) (lf 8191183122324250886182) (lf 3293463) (lf 3293463))) (node (node (lf 6789122479188201341064) (lf 83570937593880) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7010591510958326464662) (lf 1103496267042521096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761433) (lf 7453232280287582666764) (lf 1761433) (lf 1761433)) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3440973) (lf 286731) (lf 286731)) (node (lf 1279039888305586188) (lf 954848888547180572) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12416639157) (lf 1103472078725873686) (lf 12416639157) (lf 12416639157)) (node (lf 2089183) (lf 6124994653782087483412) (lf 2089183) (lf 2089183))) (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (node (lf 12148121765) (lf 837768494790950964) (lf 12148121765) (lf 12148121765)) (node (lf 13356277955) (lf 1103492972668338246) (lf 13356277955) (lf 13356277955)) (node (lf 110621361574202983892762670) (lf 7305631311597431685142) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14026940553) (lf 1144013270459334708) (lf 14026940553) (lf 14026940553)) (node (lf 103915460059301) (lf 1144014369366786102) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772278987) (lf 7010483398720960593928) (lf 15772278987) (lf 15772278987)) (node (lf 140203773386943) (lf 7674584212968361459744) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517546404981246148614) (lf 6715317487938654404632) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 1144031961552699464) (lf 12550824083) (lf 12550824083)) (node (lf 5839151171) (lf 5682263784414951669772) (lf 5839151171) (lf 5839151171)) (node (lf 3195173) (lf 7305739412282139934768) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 2214846491) (lf 85769960849436) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221098) (lf 1103492970118201376) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6913024067) (lf 6789122476433113088020) (lf 6913024067) (lf 6913024067))) (node (node (lf 112711552868493) (lf 83572212367384) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637157) (lf 918833286741590068) (lf 11879637157) (lf 11879637157)) (node (lf 55531042086981) (lf 6272523563778688778248) (lf 55531042086981) (lf 55531042086981)) (node (lf 1712305) (lf 7305676347593705472022) (lf 1712305) (lf 1712305))) (node (node (lf 12013707411) (lf 9060515904) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 9371909862027747311674) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 6272640657369000624136) (lf 130305886871693) (lf 130305886871693)) (node (lf 3326211) (lf 7231979448788838760480) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768329) (lf 9371756720948718764056) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857885867424759956) (lf 1053958868151615572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916741) (lf 6124994649384040972300) (lf 14295916741) (lf 14295916741)) (node (lf 3211569) (lf 7453367412465659838520) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3424615) (lf 9463472261) (lf 9463472261)) (node (lf 10625612834976808796176) (lf 837764092986343468) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 34638576148527) (lf 1103489671985922086) (lf 34638576148527) (lf 34638576148527)) (node (lf 13208400242012121219110) (lf 7010555462912068419604) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385031) (lf 85771235622940) (lf 385031) (lf 385031)) (node (lf 1450121) (lf 98964100399156) (lf 1450121) (lf 1450121)) (node (lf 56630687883331) (lf 7010429355525432049672) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859795) (lf 7453367393773962166294) (lf 1859795) (lf 1859795))) (node (node (lf 46732801122309) (lf 9060515912) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819226795) (lf 963882476215304256) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 6789194527430081380360) (lf 6375989323) (lf 6375989323)) (node (lf 3211535) (lf 7305793448880598712356) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462601) (lf 83570937298968) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091751) (lf 1103463281693196296) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134423) (lf 6125039685380314759180) (lf 14430134423) (lf 14430134423)) (node (lf 3309881) (lf 8781541999571487998020) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 12013838499) (lf 963864886311043116) (lf 12013838499) (lf 12013838499)) (node (lf 4362592313) (lf 1103512762401538096) (lf 4362592313) (lf 4362592313)) (node (lf 1071986469458690218) (lf 8191246162823429537812) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1140957193) (lf 94567328940076) (lf 1140957193) (lf 1140957193)) (node (lf 8633859947400709554314) (lf 100062403756086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1477220814650114056) (lf 7305586267904576503816) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7986667575) (lf 6789149501329412243482) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283269) (lf 117656804704342) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450157) (lf 1144031961552699456) (lf 1450157) (lf 1450157)) (node (lf 1712209) (lf 7453340364479616499720) (lf 1712209) (lf 1712209)) (node (lf 3162395) (lf 7305793449980110340134) (lf 3162395) (lf 3162395))) (node (node (lf 10404098780955983101962) (lf 1143997876692516888) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651826838) (lf 1103483073171226636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967005339) (lf 7305703363693911605260) (lf 14967005339) (lf 14967005339)) (lf 3342661)))) (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (node (lf 86322065875085) (lf 1053928081825726492) (lf 86322065875085) (lf 86322065875085)) (node (lf 101717040857240) (lf 1103486372377247766) (lf 101717040857240) (lf 101717040857240)) (node (lf 17114587343) (lf 7010438369321756573716) (lf 17114587343) (lf 17114587343))) (node (node (lf 1269899) (lf 9060220939) (lf 1269899) (lf 1269899)) (node (lf 1368103) (lf 963869282075672628) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 1103496271471706186) (lf 13624729795) (lf 13624729795)) (node (lf 17114718415) (lf 6493992586751244533782) (lf 17114718415) (lf 17114718415))) (node (node (lf 7674638256168252833928) (lf 100064886784054) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915728511141) (lf 918836583665762362) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 7674566185375712411656) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203706269886) (lf 7305658338692754096160) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 118207768879251) (lf 774702703086764056) (lf 118207768879251) (lf 118207768879251)) (node (lf 1387139475112869924) (lf 128650914381896) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 6272559594774731063308) (lf 14295916739) (lf 14295916739)) (node (lf 3227943) (lf 7305766433879904206896) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2080595991) (lf 1053928082765594652) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 1103473179177041956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 128658095751330) (lf 7674566191972782178324) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 112711552966797) (lf 954846693215076376) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416589991) (lf 954862083760619572) (lf 12416589991) (lf 12416589991)) (node (lf 116561924366530) (lf 7305541231908302716936) (lf 116561924366530) (lf 116561924366530)) (node (lf 974899) (lf 7010591492808599076886) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 6845628427) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 1144016568390041658) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 7231871349203642138632) (lf 130305886822541) (lf 130305886822541)) (node (lf 3211529) (lf 7674728328156437577760) (lf 3211529) (lf 3211529))) (node (node (lf 31338296188949) (lf 819738703118647320) (lf 31338296188949) (lf 31338296188949)) (node (lf 1499191) (lf 117655798054998) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 7010438364923710062604) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3375413) (lf 7674737348549831868472) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 10000375941) (lf 10000375941)) (node (lf 10805813401) (lf 918828887084367916) (lf 10805813401) (lf 10805813401)) (node (lf 96114251522628260181950494) (lf 1103512761730449446) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1630363545429098570) (lf 7674638249566820237332) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81605370723245044590002182) (lf 963856091224653852) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58826892337187) (lf 1144013269855305780) (lf 58826892337187) (lf 58826892337187)) (node (lf 98531217821735768226848774) (lf 7674512142180183867400) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007253) (lf 7453376400973216923670) (lf 2007253) (lf 2007253))) (node (node (lf 86321931657363) (lf 9329115208) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 112158239719488) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 7453277314084833198088) (lf 7449862223) (lf 7449862223)) (node (lf 3326223) (lf 6789167522324991524902) (lf 3326223) (lf 3326223))) (node (node (lf 101715631349909) (lf 83569595187224) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802102669479) (lf 1103473177297993736) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430036119) (lf 7010483400919983849484) (lf 14430036119) (lf 14430036119)) (node (lf 3473723) (lf 8191291226307494019142) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133852209157) (lf 3506547) (lf 40133852209157) (lf 40133852209157)) (node (lf 15235080355) (lf 9371999926323713490988) (lf 15235080355) (lf 15235080355)) (node (lf 4362543153) (lf 1103496270263746616) (lf 4362543153) (lf 4362543153)) (node (lf 15906726093) (lf 5903651740395191353366) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731785) (lf 819754097288069172) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 100063611781174) (lf 1417261) (lf 1417261)) (node (lf 58829174300739) (lf 5903651732698609958920) (lf 58829174300739) (lf 58829174300739)) (node (lf 139654554370230) (lf 7305739400187512029210) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 7822230218758660702340) (lf 1144031962157006934) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 139646433263680) (lf 3691421747) (lf 3691421747)) (node (lf 1513254010252525584) (lf 7674728314962298044424) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3293467) (lf 7674737338654227218470) (lf 3293467) (lf 3293467))) (node (node (lf 10537361555) (lf 810733699129049116) (lf 10537361555) (lf 10537361555)) (node (lf 31339772813337) (lf 1103503963892465676) (lf 31339772813337) (lf 31339772813337)) (node (lf 14899888282) (lf 7231952416195958210572) (lf 14899888282) (lf 14899888282)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (node (lf 103914654638229) (lf 1144000075715379228) (lf 103914654638229) (lf 103914654638229)) (node (lf 1414164371814629402) (lf 1103503964563554326) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1712289) (lf 6272586620770541846548) (lf 1712289) (lf 1712289))) (node (node (lf 42334217674757) (lf 117656804573195) (lf 42334217674757) (lf 42334217674757)) (node (lf 10846928735012479320070) (lf 98964100087860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235375299) (lf 1103512764549021776) (lf 15235375299) (lf 15235375299)) (node (lf 1144045712696787118) (lf 6272640665065582018582) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 3422724115) (lf 9060286528) (lf 3422724115) (lf 3422724115)) (node (lf 103915460010125) (lf 102261427011642) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495239061920104516) (lf 6493992579054663139336) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3162371) (lf 7305703374689027883040) (lf 3162371) (lf 3162371))) (node (node (lf 963853893275631750) (lf 6862999526919656341528) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1387139475112755220) (lf 112158239916108) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134419) (lf 7231790286609372577804) (lf 14430134419) (lf 14430134419)) (node (lf 3162411) (lf 7674737344151785357360) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (node (lf 6375596055) (lf 7896017206044386557996) (lf 6375596055) (lf 6375596055)) (node (lf 12685058221) (lf 1103489671851704356) (lf 12685058221) (lf 12685058221)) (node (lf 1603336999258325028) (lf 6494001592850987663380) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046286980976582794) (lf 83570936971271) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515687) (lf 963869283015376948) (lf 1515687) (lf 1515687)) (node (lf 954875284410613892) (lf 5534689829625983565832) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1666396739890462770) (lf 8191183113528157863958) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220629) (lf 9060679744) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 116553870278720) (lf 4228243495) (lf 4228243495)) (node (lf 1062962225558880396) (lf 8191102041038283653128) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3326217) (lf 7674737335355692335136) (lf 3326217) (lf 3326217))) (node (node (lf 10330428900450345598984) (lf 9371783742546483036184) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 34638441930775) (lf 8053899364) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641372183) (lf 7674521151578461880332) (lf 52232641372183) (lf 52232641372183)) (node (lf 3506485) (lf 8191291218610912624696) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3539307) (lf 13221666949) (lf 13221666949)) (node (lf 1335331) (lf 94564845617196) (lf 1335331) (lf 1335331)) (node (lf 140200551833775) (lf 1103496269324222506) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407546245323) (lf 7674674278363839266836) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695889) (lf 85771236081692) (lf 1695889) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 837769592960401462) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117661100425350) (lf 5903633718300100444168) (lf 117661100425350) (lf 117661100425350)) (node (lf 8121147495) (lf 6051252716781923729434) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321931657349) (lf 112159246712908) (lf 86321931657349) (lf 86321931657349)) (node (lf 1369121227842879504) (lf 116555078336576) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040730831) (lf 7231952413996934955016) (lf 16040730831) (lf 16040730831)) (node (lf 3162391) (lf 7231952430489609371686) (lf 3162391) (lf 3162391))) (node (node (lf 101715631349897) (lf 954846690597830680) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015642742935) (lf 1103486371437723656) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 7674566187574735667212) (lf 122609976533143) (lf 122609976533143)) (lf 3244351))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351717) (lf 7822239241346715402292) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1103490773108179006) (lf 1597507) (lf 1597507)) (node (lf 15906480301) (lf 7305604289999667413014) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 918833289358835764) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 9371900852629469298742) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175328511995280900106) (lf 7305604282303086018568) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 2007229) (lf 7453376403172240179226) (lf 2007229) (lf 2007229))) (node (node (lf 30238247673875) (lf 9060679782) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282405043) (lf 128650914381888) (lf 12282405043) (lf 12282405043)) (node (lf 1712335) (lf 7674737322161552801800) (lf 1712335) (lf 1712335)) (node (lf 3490077) (lf 7305739408983605051434) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 819740898383806492) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 1103478675661520916) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 8781478918390379118604) (lf 1826911) (lf 1826911)) (lf 3457353))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 286725) (lf 286725)) (node (lf 1279039888305635348) (lf 837755300651417628) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11511056563710617616408) (lf 1103492969312894996) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12913288357382309134366) (lf 7674737324360576057356) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 10268844169) (lf 3187075) (lf 10268844169) (lf 10268844169)) (node (lf 10773132750418740527108) (lf 9371765743541136310324) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5570617411) (lf 1103496271069052996) (lf 5570617411) (lf 5570617411)) (node (lf 69826438291535) (lf 6789122477532624715798) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940557) (lf 98965375451188) (lf 14026940557) (lf 14026940557)) (node (lf 103915728511147) (lf 100063612010550) (lf 103915728511147) (lf 103915728511147)) (node (lf 129206375243971) (lf 6125039683181291503624) (lf 129206375243971) (lf 129206375243971)) (node (lf 140204310388959) (lf 7010501426313609642016) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47832446984211) (lf 139647037456504) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388643) (lf 116556286296136) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 8191291192222633558024) (lf 1728595) (lf 1728595)) (node (lf 3277089) (lf 7674737340853250474026) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 846764701413228684) (lf 9371900838335818137628) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 103916399583387) (lf 1103486373048336416) (lf 103916399583387) (lf 103916399583387)) (node (lf 6778806339) (lf 6125039689778361270292) (lf 6778806339) (lf 6778806339))) (node (node (lf 112709673787525) (lf 810731505138958360) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282290339) (lf 98962757976116) (lf 12282290339) (lf 12282290339)) (node (lf 46734412161093) (lf 5903588682303826657288) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958065) (lf 7674593214670058078230) (lf 1958065) (lf 1958065))) (node (node (lf 82814444134824463330082835) (lf 116557561364544) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486540) (lf 954865383637680186) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 7453223270889304653832) (lf 114912724082829) (lf 114912724082829)) (node (lf 3260675) (lf 7674674284960909033504) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 7896017195049270280216) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 963886876543598676) (lf 101716973625493) (lf 101716973625493)) (node (lf 186922681647124) (lf 8781316788803793485836) (lf 186922681647124) (lf 186922681647124)) (node (lf 3457325) (lf 8191210153817619808312) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 2483200005) (lf 2483200005)) (node (lf 87045020344130017658339344) (lf 8633895976193365557292) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356244535) (lf 1103478676869480486) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808136231) (lf 8781397857995132813332) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 810733703893778460) (lf 253963) (lf 253963)) (node (lf 1351817) (lf 98964100382772) (lf 1351817) (lf 1351817)) (node (lf 47834058006599) (lf 6272559592575707807752) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023651) (lf 8191210135125922136086) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 139646432968715) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 8053653568) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 7453250292487068925960) (lf 6376005711) (lf 6376005711)) (node (lf 3293453) (lf 7231889378995314442276) (lf 3293453) (lf 3293453))) (node (node (lf 88520954929289) (lf 83569595121688) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104730989123407855638) (lf 139646433427558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 7231817308207136849932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3522871) (lf 7453376426261984362564) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 6644097059) (lf 918828890037256236) (lf 6644097059) (lf 6644097059)) (node (lf 1144019321196298414) (lf 1103492971191943216) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 131407411765419) (lf 7674728321559367811092) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695919) (lf 963864887317676076) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 954863182198341686) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535120453641) (lf 6789077433839769534472) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523800631) (lf 7231844337501482516506) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516339626117) (lf 116557293224020) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702701) (lf 117654589980736) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 8781478916191355863048) (lf 16040714439) (lf 16040714439)) (node (lf 3326231) (lf 8781478932684030279718) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 1053925882802782232) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1103503963624030216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745049) (lf 7305676342096147333132) (lf 1745049) (lf 1745049)) (lf 3522881)))) (node (node (node (node (lf 548875) (lf 3457357) (lf 548875) (lf 548875)) (node (lf 88521223397525) (lf 963856087936139292) (lf 88521223397525) (lf 88521223397525)) (node (lf 101717107974297) (lf 1103473178237517846) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114587351) (lf 6272568606372032331796) (lf 17114587351) (lf 17114587351))) (node (node (lf 352267) (lf 83571943604235) (lf 352267) (lf 352267)) (node (lf 11611185285) (lf 98960878862388) (lf 11611185285) (lf 11611185285)) (node (lf 13624713411) (lf 1103496271203270726) (lf 13624713411) (lf 13624713411)) (node (lf 17114718443) (lf 7674566193072293806102) (lf 17114718443) (lf 17114718443))) (node (node (lf 11879587985) (lf 100059853537287) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 1053942376416755766) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246211) (lf 7231844327605877866504) (lf 15772246211) (lf 15772246211)) (node (lf 140204243271902) (lf 6494001599448057430048) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 84023517546408279848181766) (lf 702645109048705048) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 8053882952) (lf 1482805) (lf 1482805)) (node (lf 5839151123) (lf 5903624713299868942348) (lf 5839151123) (lf 5839151123)) (node (lf 3227941) (lf 7674674293757002055728) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 2214846487) (lf 1144000075715608604) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844221082) (lf 1103496268653133856) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181459523) (lf 7010483405318030360596) (lf 7181459523) (lf 7181459523))) (node (node (lf 95118293049477) (lf 83571943997464) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416508069) (lf 8633995059783214399540) (lf 12416508069) (lf 12416508069)) (node (lf 97926090784102505085681668) (lf 6493884492663606050824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130857723101360) (lf 7231916392896497319958) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14161191059) (lf 6711410699) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 102262635266106) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323589) (lf 6494001586253917896712) (lf 130306155323589) (lf 130306155323589)) (node (lf 3514795) (lf 7305766425083811184672) (lf 3514795) (lf 3514795))) (node (node (lf 31338296188951) (lf 6863008534118911098904) (lf 31338296188951) (lf 31338296188951)) (node (lf 9002839869819446395028) (lf 116556286443604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916693) (lf 6272568601973985820684) (lf 14295916693) (lf 14295916693)) (node (lf 3244337) (lf 7674728341350577111096) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 10000343173) (lf 10000343173)) (node (lf 10625612834976808763408) (lf 837764096744439852) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 69823216705591) (lf 1103490771497566246) (lf 69823216705591) (lf 69823216705591)) (node (lf 13208400238163494748198) (lf 7231916391796985692180) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385055) (lf 918820094950866972) (lf 385055) (lf 385055)) (node (lf 1515657) (lf 1144013269855158324) (lf 1515657) (lf 1515657)) (node (lf 56630687948871) (lf 7231790284410349322248) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859763) (lf 7674728322658879438870) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 8053653511) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 112156897542208) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 7010555456314998652936) (lf 7449731147) (lf 7449731147)) (node (lf 3244303) (lf 7674728330355460833316) (lf 3244303) (lf 3244303))) (node (node (lf 10268893321) (lf 1143997876692058136) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091735) (lf 1103464381204840456) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038151) (lf 6272613637970259607564) (lf 14967038151) (lf 14967038151)) (node (lf 3359035) (lf 8191291225207982391364) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 15235063971) (lf 94566053871660) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 1103486374658949176) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071986469458493610) (lf 7674755343157132083220) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2214731789) (lf 1053936880133685292) (lf 2214731789) (lf 2214731789)) (node (lf 8633913991695816810634) (lf 1053942375476887606) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1477224663142154248) (lf 7453160220494521352200) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 17114783959) (lf 7305658335394219212826) (lf 17114783959) (lf 17114783959))) (node (node (lf 6641530511650192507012) (lf 117656804851798) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686289) (lf 6845923392) (lf 11879686289) (lf 11879686289)) (node (lf 44535523156041) (lf 7674701293364533772296) (lf 44535523156041) (lf 44535523156041)) (node (lf 3195163) (lf 7674728331454972461094) (lf 3195163) (lf 3195163))) (node (node (lf 10404224882845128286218) (lf 774704902110019612) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 9076653868811560468630) (lf 1103489670241091596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14966939803) (lf 7674638245168773726220) (lf 14966939803) (lf 14966939803)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103914386186389) (lf 85769960554524) (lf 103914386186389) (lf 103914386186389)) (node (lf 1531963) (lf 1103489670912180246) (lf 1531963) (lf 1531963)) (node (lf 140202699579599) (lf 7231799298206673846292) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1400971) (lf 9060286475) (lf 1400971) (lf 1400971)) (node (lf 30239724199971) (lf 98962757910580) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161600707) (lf 1103503968053215306) (lf 14161600707) (lf 14161600707)) (node (lf 17114718383) (lf 7305649325995941199894) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 100064618807350) (lf 1204243) (lf 1204243)) (node (lf 97318390243469) (lf 954865381221597242) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 8191075019440519381000) (lf 44535388921869) (lf 44535388921869)) (node (lf 1040505) (lf 7674593220167616217120) (lf 1040505) (lf 1040505))) (node (node (lf 118209782161559) (lf 8633850929201975492632) (lf 118209782161559) (lf 118209782161559)) (node (lf 1387139475112869908) (lf 139646433427528) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 6493920523659648335884) (lf 14295916691) (lf 14295916691)) (node (lf 3260711) (lf 7305793455477668479024) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 4228112411) (lf 9371999917527620468764) (lf 4228112411) (lf 4228112411)) (node (lf 12685107381) (lf 1103478676735262756) (lf 12685107381) (lf 12685107381)) (node (lf 195719848542276) (lf 6125057704176870785044) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 6346382602072256233604) (lf 963853892201398296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879637129) (lf 954862083894837300) (lf 11879637129) (lf 11879637129)) (node (lf 954875284410613892) (lf 7453115184498247565320) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 811091) (lf 7231952421693516349462) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 9328967744) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 1053944575440011322) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027697860) (lf 7305658325498614562824) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3227913) (lf 8191237162221244547104) (lf 3227913) (lf 3227913))) (node (node (lf 31337759285257) (lf 9371765728147973521432) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772796967) (lf 117655798071382) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 7231799293808627335180) (lf 1761367) (lf 1761367)) (node (lf 3391797) (lf 8191246182614638837816) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 11074117765) (lf 11074117765)) (node (lf 10805813393) (lf 954857684640202796) (lf 10805813393) (lf 10805813393)) (node (lf 105015911309487) (lf 1103483075184492586) (lf 105015911309487) (lf 105015911309487)) (node (lf 1630363545429098538) (lf 7010591491709087449108) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187979) (lf 85769960259591) (lf 1187979) (lf 1187979)) (node (lf 58827831877675) (lf 837769590544482358) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217821735768159698950) (lf 8191020976244990836744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007221) (lf 7674737329858134196246) (lf 2007221) (lf 2007221))) (node (node (lf 99516071190675) (lf 954875280248963148) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 1144026463994478656) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 7674638242969750470664) (lf 14027448523) (lf 14027448523)) (node (lf 3391763) (lf 6789194543922755797030) (lf 3391763) (lf 3391763))) (node (node (lf 10805780629) (lf 83570937364504) (lf 10805780629) (lf 10805780629)) (node (lf 105015642841255) (lf 1103475376321282056) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577650839) (lf 7231844329804901122060) (lf 16577650839) (lf 16577650839)) (node (lf 3506491) (lf 8781587036667273412678) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 12013887651) (lf 1144008871808794668) (lf 12013887651) (lf 12013887651)) (node (lf 4362543137) (lf 1103503966845255736) (lf 4362543137) (lf 4362543137)) (node (lf 15906726061) (lf 6789095455934860443670) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 98965106720820) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 918834387595395126) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175202411205714526218) (lf 6125012661583527231496) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121147449) (lf 7231979445490303877146) (lf 8121147449) (lf 8121147449))) (node (node (lf 7822230220957683957892) (lf 1144031961552699403) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 128649974825024) (lf 3959857203) (lf 3959857203)) (node (lf 1513254010252492816) (lf 8191237149027105013768) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3326235) (lf 8191246172719034187814) (lf 3326235) (lf 3326235))) (node (node (lf 12550643867) (lf 810733701544968220) (lf 12550643867) (lf 12550643867)) (node (lf 66524279136309) (lf 1103464382010146836) (lf 66524279136309) (lf 66524279136309)) (node (lf 14899822746) (lf 7305739392490930634764) (lf 14899822746) (lf 14899822746)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 103914654638221) (lf 8633995046589074866204) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414162721943142426) (lf 1103490770692259866) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14899871904) (lf 7010456383720266088468) (lf 14899871904) (lf 14899871904))) (node (node (lf 42334217805837) (lf 702645113813434392) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144907794593103878) (lf 1144013269854847028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8338874188302428700867) (lf 1103512765488545886) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958125) (lf 6789149499130388987926) (lf 1958125) (lf 1958125))) (node (node (lf 5570207763) (lf 4832362507) (lf 5570207763) (lf 5570207763)) (node (lf 130303739076749) (lf 102262634971194) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061920104460) (lf 6789140484234552836104) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3187075) (lf 7674638256163890004000) (lf 3187075) (lf 3187075))) (node (node (lf 7896026202252887867526) (lf 810731500105793560) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996995749) (lf 112158239932492) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728707) (lf 7305577262904345001996) (lf 1728707) (lf 1728707)) (node (lf 3195179) (lf 8191246178216592326704) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 6375858207) (lf 8633886968994110799916) (lf 6375858207) (lf 6375858207)) (node (lf 12685058205) (lf 1103490771363348516) (lf 12685058205) (lf 12685058205)) (node (lf 195719848296484) (lf 6789149498030877360148) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7527046286980775231620) (lf 83571944390680) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1368201) (lf 963869284357554228) (lf 1368201) (lf 1368201)) (node (lf 116561924366468) (lf 5682263782215928414216) (lf 116561924366468) (lf 116561924366468)) (node (lf 2023669) (lf 8781478923887937257494) (lf 2023669) (lf 2023669))) (node (node (lf 15944596496403) (lf 8053587979) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449468967) (lf 117653516124224) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027648652) (lf 6494019600652427411464) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3178765) (lf 8191246169420499304480) (lf 3178765) (lf 3178765))) (node (node (lf 88520954929301) (lf 83567716073496) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772698647) (lf 128650914381924) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907479) (lf 8191029985643268849676) (lf 65427317907479) (lf 65427317907479)) (node (lf 3522869) (lf 8781650079365475319864) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 2617548835) (lf 1053936877918748716) (lf 2617548835) (lf 2617548835)) (node (lf 105015844192430) (lf 1103483075587145776) (lf 105015844192430) (lf 105015844192430)) (node (lf 131407546245291) (lf 7231979442191768993812) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1433739) (lf 1144000076319801372) (lf 1433739) (lf 1433739)) (node (lf 102816082665643) (lf 837769593094619190) (lf 102816082665643) (lf 102816082665643)) (node (lf 117661570228358) (lf 6051207670890045292552) (lf 117661570228358) (lf 117661570228358)) (node (lf 8121147479) (lf 6272613645666841002010) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339658901) (lf 112159515148364) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215908654132681342992) (lf 1053958868151468096) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 7305739390291907379208) (lf 13893198023) (lf 13893198023)) (node (lf 3211543) (lf 7305739406784581795878) (lf 3211543) (lf 3211543))) (node (node (lf 10805780617) (lf 954846691940007960) (lf 10805780617) (lf 10805780617)) (node (lf 135802505322663) (lf 1103489669972656136) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 6789149493632830849036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277119))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 55528357404707) (lf 7896026217641687826484) (lf 55528357404707) (lf 55528357404707)) (node (lf 4765294659) (lf 1103492972131467326) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 8191048005539336503318) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 954862086109429812) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510458404) (lf 963870382661222454) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12175328513094792527882) (lf 7453178234893030866952) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941693) (lf 7674737332057157451802) (lf 1941693) (lf 1941693))) (node (node (lf 47830433718291) (lf 8053899275) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550840499) (lf 1144042956669141056) (lf 12550840499) (lf 12550840499)) (node (lf 1712333) (lf 8191246156226359771144) (lf 1712333) (lf 1712333)) (node (lf 3522845) (lf 7674674290458467172394) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236565) (lf 8633895967397272535068) (lf 18143888236565) (lf 18143888236565)) (node (lf 35737953542169) (lf 1103483073708097556) (lf 35737953542169) (lf 35737953542169)) (node (lf 69825364418639) (lf 7231979437793722482700) (lf 69825364418639) (lf 69825364418639)) (lf 3490121))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 1279039888305635340) (lf 85766739329052) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11511308765289750364184) (lf 1103496267847827476) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1827031) (lf 5903633724897170210836) (lf 1827031) (lf 1827031))) (node (node (lf 684626317392527492) (lf 3219847) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611185315) (lf 837768491032854580) (lf 11611185315) (lf 11611185315)) (node (lf 6644359235) (lf 1103503967650562116) (lf 6644359235) (lf 6644359235)) (node (lf 13503516619794991923246) (lf 7010483406417541988374) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715081) (lf 98965107179572) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 1144014369366769718) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 6493974564656153624584) (lf 15772262603) (lf 15772262603)) (node (lf 140204310388927) (lf 7231862355198526914592) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84022336846697872777953286) (lf 139646433427467) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 1144030862041055304) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 8781587002582412951560) (lf 5839167571) (lf 5839167571)) (node (lf 3293473) (lf 7010591507102250238000) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 846763051944411276) (lf 963856090218020892) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015911276699) (lf 1103489671583268896) (lf 105015911276699) (lf 105015911276699)) (node (lf 6778806307) (lf 6272613642368306118676) (lf 6778806307) (lf 6778806307))) (node (node (lf 95118293082253) (lf 819738704125280280) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282355879) (lf 98962892193844) (lf 12282355879) (lf 12282355879)) (node (lf 55530505183301) (lf 6051162634893771505672) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941713) (lf 8191102048734865047574) (lf 1941713) (lf 1941713))) (node (node (lf 10134659219) (lf 117656804573248) (lf 10134659219) (lf 10134659219)) (node (lf 8707709974640019669132) (lf 9371900854828492554298) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 7674584199774221926408) (lf 130305886871749) (lf 130305886871749)) (node (lf 3293443) (lf 8191183119025716002848) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 810731502521712664) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996881045) (lf 1053958868151599188) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531270608053633044) (lf 5903633720499123699724) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3522861) (lf 8781505964177399201848) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 4630683653) (lf 4630683653)) (node (lf 10625473221738958618640) (lf 819749698234925100) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823350956091) (lf 1103483074916057126) (lf 69823350956091) (lf 69823350956091)) (node (lf 65427854647335) (lf 7305676346494193844244) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385035) (lf 810733704162213916) (lf 385035) (lf 385035)) (node (lf 12416589961) (lf 1144013269855141940) (lf 12416589961) (lf 12416589961)) (node (lf 56630151028807) (lf 6493920521460625080328) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023635) (lf 8781505945485701529622) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 139647305891904) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 139646433034304) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 7674611221371986198536) (lf 7449747535) (lf 7449747535)) (node (lf 3326221) (lf 7010591500505180471332) (lf 3326221) (lf 3326221))) (node (node (lf 101715631349911) (lf 83569729339416) (lf 101715631349911) (lf 101715631349911)) (node (lf 93696104703966975552176150) (lf 1144042956669255786) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248573974) (lf 7305604284502109274124) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227961) (lf 7674737355146901635140) (lf 3227961) (lf 3227961)))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (node (lf 11208532131) (lf 8634031084182186917932) (lf 11208532131) (lf 11208532131)) (node (lf 35738356228145) (lf 1103496269726875696) (lf 35738356228145) (lf 35738356228145)) (node (lf 129207851638955) (lf 8191237155624174780436) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 927837190414745734) (lf 963864887586111532) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 129205167022243) (lf 963870381587300406) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120437257) (lf 7010438362724686807048) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798679) (lf 7305631313796454940698) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670533) (lf 116557561659476) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450159) (lf 1053959967663112256) (lf 1450159) (lf 1450159)) (node (lf 16040845519) (lf 7231979435594699227144) (lf 16040845519) (lf 16040845519)) (node (lf 3424537) (lf 7231979452087373643814) (lf 3424537) (lf 3424537))) (node (node (lf 32437539397651) (lf 83570937610264) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076653869361651925142) (lf 1103512759717183496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14363033752) (lf 6789194529629104635916) (lf 14363033752) (lf 14363033752)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3490125) (lf 286739) (lf 286739)) (node (lf 88521223397517) (lf 85768618377244) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416639129) (lf 1103478675795738646) (lf 12416639129) (lf 12416639129)) (node (lf 17114587343) (lf 6493929535256949604372) (lf 17114587343) (lf 17114587343))) (node (node (lf 614411) (lf 94567060045835) (lf 614411) (lf 614411)) (node (lf 12148056197) (lf 918833285130879028) (lf 12148056197) (lf 12148056197)) (node (lf 14161584323) (lf 1103503967784779846) (lf 14161584323) (lf 14161584323)) (node (lf 16040943823) (lf 8191075027137100775446) (lf 16040943823) (lf 16040943823))) (node (node (lf 14027071633) (lf 100064618348598) (lf 14027071633) (lf 14027071633)) (node (lf 103915460059277) (lf 1144014369366933558) (lf 103915460059277) (lf 103915460059277)) (node (lf 8634004080183119200394) (lf 7305631303900850290696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140204243271870) (lf 6789149504627947126816) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 84023517546408279781031942) (lf 702645111464624152) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339638579237) (lf 139646433263688) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 6051198665889813790732) (lf 14430150867) (lf 14430150867)) (node (lf 3162407) (lf 8781478938181588418608) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 4228128799) (lf 1053928081826037788) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844155546) (lf 1103503965234642976) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15772442819) (lf 7231844334202947633172) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479093893) (lf 918817895927611416) (lf 112710479093893) (lf 112710479093893)) (node (lf 11208532105) (lf 918833288083767348) (lf 11208532105) (lf 11208532105)) (node (lf 117111747289283) (lf 6789032397843495747592) (lf 117111747289283) (lf 117111747289283)) (node (lf 974947) (lf 7305703369191469744150) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 9328951360) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 1144016568390025274) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 6789149491433807593480) (lf 114912724033677) (lf 114912724033677)) (node (lf 3547567) (lf 7674701306558673305632) (lf 3547567) (lf 3547567))) (node (node (lf 31337759301641) (lf 819738699360550936) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002857884217955877012) (lf 1053958869091172436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 6493929530858903093260) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260721) (lf 8191237175415384080440) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074084997) (lf 3506535) (lf 11074084997) (lf 11074084997)) (node (lf 10625612834976674545680) (lf 9371783753541599313964) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 96111964126363120197550110) (lf 1103496269055787046) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1925227) (lf 7305703368091958116372) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 954848891969896476) (lf 647199) (lf 647199)) (node (lf 828759099600830600) (lf 1053941276905127988) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98530627489893313900199942) (lf 7305577260705321746440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1728691) (lf 8191237156723686408214) (lf 1728691) (lf 1728691))) (node (node (lf 83418980732527781374738436) (lf 9060679752) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 112157031759936) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 7231916385199915925512) (lf 6375989319) (lf 6375989319)) (node (lf 3260687) (lf 7674737337554715590692) (lf 3260687) (lf 3260687))) (node (node (lf 12416393367) (lf 918817891968155672) (lf 12416393367) (lf 12416393367)) (node (lf 135802505339063) (lf 1103469878763061256) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967038103) (lf 6493974566855176880140) (lf 14967038103) (lf 14967038103)) (node (lf 3391803) (lf 8781650085962545086532) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 94566053888044) (lf 11476983971) (lf 11476983971)) (node (lf 4362592305) (lf 1103489673193881656) (lf 4362592305) (lf 4362592305)) (node (lf 1062978719843958954) (lf 8191291198819703324692) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288473613) (lf 94566053412871) (lf 3288473613) (lf 3288473613)) (node (lf 8633913990596238000266) (lf 100063611715638) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1477224663142137864) (lf 7674521149379438624776) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 17114783927) (lf 7305676349792728727578) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822122132367603810436) (lf 117655797940235) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450129) (lf 128649974808640) (lf 1450129) (lf 1450129)) (node (lf 12396576851988690042896) (lf 7305793433487435923464) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3244315) (lf 8191237165519779430438) (lf 3244315) (lf 3244315))) (node (node (lf 10404224882845061103626) (lf 8633850931400998748188) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1515577) (lf 1103490769752735756) (lf 1515577) (lf 1515577)) (node (lf 14161633435) (lf 8191147079233580695564) (lf 14161633435) (lf 14161633435)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 103914386186381) (lf 1144000075715313692) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576050203) (lf 1103490770423824406) (lf 34638576050203) (lf 34638576050203)) (node (lf 1827025) (lf 7305586274501646270484) (lf 1827025) (lf 1827025))) (node (node (lf 1663115) (lf 112159246352395) (lf 1663115) (lf 1663115)) (node (lf 56628540137507) (lf 98962892128308) (lf 56628540137507) (lf 56628540137507)) (node (lf 15235342531) (lf 1103512764146368586) (lf 15235342531) (lf 15235342531)) (node (lf 140203773485263) (lf 7674584207470803320854) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1543675923) (lf 102263641604154) (lf 1543675923) (lf 1543675923)) (node (lf 103915728511117) (lf 963872580610555962) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 6125057697579801018376) (lf 42336231399437) (lf 42336231399437)) (node (lf 1040449) (lf 7305676353091263610912) (lf 1040449) (lf 1040449))) (node (node (lf 118209782145171) (lf 774702706844860440) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363446580124630417428) (lf 954875279242330188) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1761491) (lf 6789068428839538032652) (lf 1761491) (lf 1761491)) (node (lf 3309863) (lf 7674728336952530599984) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3342687) (lf 872488965) (lf 872488965)) (node (lf 6375596059) (lf 1144000075715772444) (lf 6375596059) (lf 6375596059)) (node (lf 12685107373) (lf 1103483074781839396) (lf 12685107373) (lf 12685107373)) (node (lf 195719848542244) (lf 6493992585651732906004) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 7526974222789667537028) (lf 83571944226840) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450151) (lf 954862085102796852) (lf 1450151) (lf 1450151)) (node (lf 112163408068740) (lf 7674476113383164837896) (lf 112163408068740) (lf 112163408068740)) (node (lf 811059) (lf 7305739397988488773654) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 128651921014848) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 1144016568390189114) (lf 4228243499) (lf 4228243499)) (node (lf 936861435992506508) (lf 7453232278088559411208) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3260681) (lf 8781532972581023940640) (lf 3260681) (lf 3260681))) (node (node (lf 31338296188937) (lf 837753097870065688) (lf 31338296188937) (lf 31338296188937)) (node (lf 31339772796951) (lf 1053959968602800214) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232641470487) (lf 7305586270103599759372) (lf 52232641470487) (lf 52232641470487)) (node (lf 3424565) (lf 8781541992974418231352) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 13221601413) (lf 13221601413)) (node (lf 10805780625) (lf 963864884029161516) (lf 10805780625) (lf 10805780625)) (node (lf 140200551866551) (lf 1103489672254357546) (lf 140200551866551) (lf 140200551866551)) (node (lf 1630363545428901930) (lf 7231952420594004721684) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187975) (lf 85770967646236) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 7822257256844736544822) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 963883583311200390) (lf 8781316786604770230280) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2023543) (lf 8191246163922941165590) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 963882479503720524) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215908654132681342992) (lf 963886874261880896) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448519) (lf 8191147077034557440008) (lf 14027448519) (lf 14027448519)) (node (lf 3195157) (lf 7305703377987562766374) (lf 3195157) (lf 3195157))) (node (node (lf 10268876937) (lf 7822338305145354944536) (lf 10268876937) (lf 10268876937)) (node (lf 105015642841239) (lf 1103478674856214536) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 7305631306099873546252) (lf 122609976631495) (lf 122609976631495)) (lf 3162431))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235113123) (lf 819754092523339828) (lf 15235113123) (lf 15235113123)) (node (lf 4362477601) (lf 1103512762938409016) (lf 4362477601) (lf 4362477601)) (node (lf 1941709) (lf 7010456384819777716246) (lf 1941709) (lf 1941709))) (node (node (lf 5435957257) (lf 98965375156276) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131661) (lf 8634031089679745056822) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 6789095448238279049224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 206716307161144) (lf 7305793443383040573466) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 7822230220957885309060) (lf 9060679780) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959873587) (lf 8053899328) (lf 3959873587) (lf 3959873587)) (node (lf 14027448525) (lf 8781532959386884407304) (lf 14027448525) (lf 14027448525)) (node (lf 3440925) (lf 7305703380186586021930) (lf 3440925) (lf 3440925))) (node (node (lf 12550627475) (lf 8633886960198017777692) (lf 12550627475) (lf 12550627475)) (node (lf 35737953558553) (lf 1103469879568367636) (lf 35737953558553) (lf 35737953558553)) (node (lf 14094516378) (lf 7453313345080875483148) (lf 14094516378) (lf 14094516378)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 103914386137229) (lf 918820093944234012) (lf 103914386137229) (lf 103914386137229)) (node (lf 105016045559979) (lf 1103472079396962336) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859683) (lf 7231817312605183361044) (lf 1859683) (lf 1859683))) (node (node (lf 80999653353768227677749252) (lf 702645114081869848) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144912192639614982) (lf 918833285130944564) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 5460866824533992112136) (lf 1613893) (lf 1613893)) (node (lf 16040960209) (lf 7010510428015306260502) (lf 16040960209) (lf 16040960209))) (node (node (lf 1812127763) (lf 9328721984) (lf 1812127763) (lf 1812127763)) (node (lf 6936768500368374268044) (lf 1144016568389730362) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1495237412451287052) (lf 7010501413119470108680) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3195139) (lf 7010591498306157215776) (lf 3195139) (lf 3195139))) (node (node (lf 963870386017198214) (lf 810731500642664472) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103915996995733) (lf 1053954471044661324) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728659) (lf 7453151215494289850380) (lf 1728659) (lf 1728659)) (node (lf 3244331) (lf 7231979461982978293816) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 1409392645) (lf 1409392645)) (node (lf 1318945) (lf 810742498980167724) (lf 1318945) (lf 1318945)) (node (lf 12684992669) (lf 1103496268921569316) (lf 12684992669) (lf 12684992669)) (node (lf 61029808365639) (lf 7231871355800711905300) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 253969) (lf 83570936971275) (lf 253969) (lf 253969)) (node (lf 12416589989) (lf 9371909858729212428340) (lf 12416589989) (lf 12416589989)) (node (lf 1630279) (lf 5903624711100845686792) (lf 1630279) (lf 1630279)) (node (lf 2007267) (lf 7231979443291280621590) (lf 2007267) (lf 2007267))) (node (node (lf 29138736029715) (lf 9329115200) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 6711476288) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 6789167505832317108232) (lf 1695823) (lf 1695823)) (node (lf 3195149) (lf 7674755349754201849888) (lf 3195149) (lf 3195149))) (node (node (lf 84122774184073) (lf 918817891968090136) (lf 84122774184073) (lf 84122774184073)) (node (lf 30239992635415) (lf 1144042956669141092) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 6272586616372495335436) (lf 65426780905495) (lf 65426780905495)) (node (lf 3359031) (lf 7305793463174249873470) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (node (lf 2885984291) (lf 94566053576748) (lf 2885984291) (lf 2885984291)) (node (lf 139650796044470) (lf 1103486374122078256) (lf 139650796044470) (lf 139650796044470)) (node (lf 130307900137643) (lf 7305766418486741418004) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695883) (lf 94567060209708) (lf 1695883) (lf 1695883)) (node (lf 129204361732267) (lf 837769594302578742) (lf 129204361732267) (lf 129204361732267)) (node (lf 963883583311200390) (lf 6124994647185017716744) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121147447) (lf 6493974574551758274586) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525703317) (lf 1144026464598868044) (lf 117108525703317) (lf 117108525703317)) (node (lf 1369129474381430800) (lf 116556286296128) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14966972619) (lf 7453313342881852227592) (lf 14966972619) (lf 14966972619)) (node (lf 3227927) (lf 7453313359374526644262) (lf 3227927) (lf 3227927))) (node (node (lf 12416458905) (lf 963853891194765336) (lf 12416458905) (lf 12416458905)) (node (lf 135802505322647) (lf 1103490769484300296) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761493) (lf 7231871351402665394188) (lf 1761493) (lf 1761493)) (lf 3309887))) (node (node (node (lf 9740205143287027277830) (lf 3473785) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 55528894275619) (lf 819754094939258932) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 1103496270666399806) (lf 5033730115) (lf 5033730115)) (node (lf 69826438324327) (lf 6051252714582900473878) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9731940489) (lf 954862086377865268) (lf 9731940489) (lf 9731940489)) (node (lf 1351104630041640972) (lf 963870383869182006) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893214411) (lf 7674539163777948139528) (lf 13893214411) (lf 13893214411)) (node (lf 16376496316) (lf 6125057710773940551712) (lf 16376496316) (lf 16376496316))) (node (node (lf 30238650343447) (lf 9329115238) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170915) (lf 139646433427520) (lf 12148170915) (lf 12148170915)) (node (lf 14027432081) (lf 8781541966586139164680) (lf 14027432081) (lf 14027432081)) (node (lf 3178785) (lf 8781478934883053535274) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 819740902141902876) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524816023605) (lf 1103486372243030036) (lf 66524816023605) (lf 66524816023605)) (node (lf 1576312102153994270) (lf 7305766414088694906892) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p39159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8441a874520de027a3cec7ab0f391d2633d853481a7034c2a28749110a452e409857289bf01bc26f5149a1061f6a8a3c5970bed451634687128fbf20d43ef514381ea06bc82d5043877a416a403c7e3100d1dae442876a8f2f0cbc077904305ee1e5a8a0c08901de0bec020809ea27f045c0d28186a27b024c899513b80da0f440cc50c3a1860b6a7f2c0951fc944e60288feca26f0bd4847408780d2021a14ec065053944d62ac86ac81a703f42a280d28e9f1d3c0695133822244c62ac80e6a25f427c051512d80c241ca895c7ed0e6143fe06990ff0e9144a61b380e6a24f1db43f75125881e0f92891c86d109144861a9869aa1ab4354126511f890643d283fd07f01a5447619a9042a237044488951198fde20064438800a22702541a080e6a1030db407347f181a642040c4474d81a61d243a6888510ea1cc43f89113099d445e036834301cd4456273856ea21f08d4045910ea227001c03d51118782416a887c11f221b0f04859510b806e028a884c10d0d59441e15b86aca20b42dc3cf51018a8201842419100a2070184880c4e509a143fe44288130ae11ec684688350f620d7a85dc335217543f61a6869a8ea71d4c06950fb8e06114a87cc0d30e922214398807aa1ef01840d58188a1eb194427e50f3a16e205a86bc1ab21ad43c63a480d2a1a30bcc1ad5047a08e0a72436c88910da1aea3cbc09f21a21e5a877c32f06bd43a603090e8a1db42dc3d6407fa07e01fa875c06100fd43a601d8076a1cf06ac079832f20b54396236835ea0b7018484688350f2e0a6c007800520b5423603087390ec6423283fd07f05411f7643187dca0cb005406990650e3d438e41a87a0a1c301ac2e7819aa1bf049c86247f78fc61fda84fd09f01a51d2e3a580d2a0cf105c069906703d1437685c8244a1b742dc3a042d7811a0b5a86cc71715311f3e44487cea1af0184079822d048a061c86ad0830f05434e40e87e30e8d434641a8744a19f284c38c8a32a14f02440818315214d21ee43e887a8ea31d44069482191122082866c3750729402e1ba841a8f371e6c8058356a19715f4356478f86ea0e4a38ec71d0f1d4326025806901fe068c043503d820240f2863c55b01cd426e07f909aa18b01ac1e6819890bf0dd442f50c381a641943ce50c1910a1e6a85fc71914c142f61308645054542ee069907f20851e4e43a8792a1731e0c85bc8750e6942ae03290aaa16b06ac12250b380c6034c840818ea163034c3a4871d8e3a1ea41af503186660d7a42fc3932062106a3e6c88b0f991c8e3c9872310be1a1a857cb7b0e2a2df2856c2d90f3a1eac1ad41d1809a0742855c03900ed29ce539871714b91cfe443873ea1531c5c38c8bc6a09f1aec827883aa14f015405a50a58666423a851c8870f3941fe83f8792a127019484950a1845607fc06980a1213f1d24442873ca13b03bc17d835aa137024402580b4a0ef012c02682268e531e3c3cb871d0e521cc43fa9076a1331d340695077a0ee01ea84bc8750fe142563cb88350fe9424e130829ca123120c2dd84d4a11f034c3a4871d0f520d6a3afc06301ea06bc06987490e9a1c7439187310ebe423603b8003030d422e04f835721131cfc3d5c8870f55421e04b90858aaa039a83ed07d01a5420e43a875ea1031d7c83fc8750e9941f63a79005030d41ee1ae90798e521ec283bc00709a140f6048821920791d6e442875aa0eb018c01d80f3035641ce03b903f81a640fc398477190c61dc2838c34b08c1415e82b878ea0df07ec12c506d8466061a835c47106ad41a6442878e8edb221c3b647ed910a1fb2833c76d20cb221c3a55063868a1182830c77110c6201282fc77f048d412e069904b0ea1417609381988ec31d844318794a0b7061c03b90598eb6415e4428730a0ab1e043abc8870ead414e53090518e3229d2827c88b10d5411604a9044a09b0e440228284a0970a6c824c7290f2d214e4448852a08f1e5c06987290ea141161a582eca087098414d504186ae034c3d4903f910a1d2281ec05301691f1606c84608e5f1cbc3e25031a0621f3281dc19507d140e6054853ca06f0e5443c87b591121ed2819c6d5206540d637384c90b8140ce1bd83aa8f7f222c3df503191161eca437c6d306fa058c1d543c583060f12411c86f0d751da643e88228e5b1cb43b4502f8b82207c415c88b105540b6216842f07120baa815c3950f761cb441385a4a053408c36850278eee1ede43e87b6a04b1a7437f5023805a00bc319502181520954112501f84ee0d34175501d86960ba280dc34905d5406633985070a69405e2c385a2a02b006c01784b4a02710b4218809504d20d2c175501184d20c2c17445d78bb6175c09c500f837a049c0b6500d86b61e3c805c8850f51402621b84308faf22143eb44d980de13620e8c069020e074404350078fe640164318760a00710d41be83a8a003037c071803284d709ac13686d089af01bc2ae84d69fef01a40878ff69fff071412c4ffd8ace039a7fdc5410ae53fe608380691fef07740434831910a20c27fac12702dd3fce5308437163d3fc62ab8fef80de122c26c4fed80d2042c0434feb8aae135a7f4c67b0d823f9e21f86fe9fcb0d341764fe384de0ba27f0c879107b222441e4fdf8cf61bfa7eec5930b2a00ca7edc377088a10627ecc26f06920aa27ebc4c909d1) (ReplayFast.packedGroup 6 0x1eaa902c5970be1480e09781f8a40319ec29d51ff8776061a8d5c09f2356091a8aec13506fa07e2315c46d045e43722c4c2390782061a0a8d15d066a0984030808d007242ac08b87310e661c6c83490c10eae447484982db0dd20ef41df83c10c56217c20d81510fa2162441151fd8b2e181c2f851fb8b9e06828fcc129041a07e28fbc48b0bb646728fac0f10086146405151f383f204dc2f8504b8116019419d82352095453e318914ea3e3068c87051ef8dde1c328f6c10d04b147ae24b84950da147a63fb84cea0cf023419b9066a3cf10f41d450c3811a0cdc20b90c2a38b0f048e251e5843a1bfa8bcc55709b10c6618c9178a3c7183c8f0c6930e19477e12e90e923bb415c14d51db86f60ea28ecc5451071475e376860d0e21475601b84e70a3201e48e9d0db0141474639d881d0ae9473e0e38258a39b19cc33751cb8ce21bfa82fc75b20bd472633891c78d1a19b28ddc46108c610e48dd516b866a0984046806522d5471608b81870ec6412488e51af8f2646ba8e1c06b01cd4706075803700ed46fe19c9098a37b105c11a81e8a3770e0c21851b9868a44ca8dbc16f02ee04ac1d451b588fa133a347c68f01cd46ce33b86fe8e471c8c849515580d645528d8c5d3033600bc26f51af876644728d6c247014246ae39f8780a35344ec25c51a787be0f5c368448989121d527fec3531ff946962b185db09b9053604f814d23471d643a051a18ce219ba85cd0b9048d467e2e6919d8ac6137a8cdc3750831466628c80a0a32f161c8be51958d4e1bfa8c9c48b0969464601884b6a31f16ec0c7518d9072417a8c5c4a1029d45ae3a8904921c645aa8c4c3b308b945ee8bd845ca30f173c0cf51858916137a8c1c3b3216545ae14d916b05b51e8607a832d011a0bdc01b87a0a30342dc03d515d81ea0cb417a915ca2ff1b54209517d8e561eca8bdc3530e19452e41c914aa2f314c405c4323824e066218fc3230dfa0c7a8bbc05502020c6c8bac21d016945ce385835308c545c6016813107560a428b7d11d0ec241b28b6c82f0d7545ae1d99169882a11728b3d0b721d5459639a8076a2c742dc03b5161820a14bc05c515f891612e28aec25f00760b6488280768f37023417a825f0f35455e3858462a27f416403b431d863a1bfa89dc491091e1b4218ec055063a14cc05c512f863a455a88fc6770171445603b905920d9443e29986fea217117422f835322071bb487bc60d0e1942b619682f504be42b2845c0ef00820bec84550bda17a066a87ac5d309b943c60d5906ca1cf086483750bd8de20f921f5c79305350f8e1f186c907d5428684a84d081a703f4069479b865a1e6a845c08921151e5e0448796a1230224897504780ca411a83fc06520fd41d607690a08e53019c394488b845a41d2444c0f72229221e2a28574910b0cc4872487d811e43d243ac08f223d21ce19d910e90e3019c85e486b8a964242434c22d227d219e11690f690cb08b487348638a86440a42ec089221501ee030807a80ef018403b407d80c201f203cc06100f107a604581e88537019414d40a38112028a16cc08d05b107ae04581ea83df022c0f744d180ce134204fc089013d13de04784f6899f019c26744d580ce1352269c06709a507b604581ec853f019414f42a380ca0a8a150c0650541063e031818e8313018c0c4418b80c6062a0c6c0630319061e031818689eb023c27a44f9811e13e227dc08f09f5028604480a085b7023416d44fd811e13f242bc1c72275208e43e8822909721f442547c390fa1f0a3b3c87d0ecd20fe43e883e824b2224092480991122022390c8750e411f1e43a87c68f1b21d43c6475990ea1d6241cc88521e11c6e442871a8fff221442e47e7910a1ffa3f2c7e70fc91ef63f387bc8f4f1f9c3d3477d8fce1df2417c839105d209e41c8826901f20e440747fd90721ff23bdc8390ef51226434848890a321a442b484d90d22132406c86910191fee43487fa908321a4420472b91161caa423c88b10a120de44588468fc71f8c43348358fc620da40ec7e310391fae3f187ea906720d443247cb906a1f2a3f4c86310651f2643187c88f0b218c3c2471f910e1c7a3c5c8870f151aee43986ba8eab21c435d472b90d61aea244c7e9091104963aa8124802b1cac00a47278e4e0052392c72500291c8639080148e3f1c7c00a471b8e36005286ec0f300c243728adc417046a0cdc227511d80ca4472836c11f00c641b28a8c22b22a121be21a886ea03f025480f501b812a406a80ec0952039404604a90109fd701bc7f540bd812202f205cc09101710eb636a83ac875f1b541d7450f812e143a154c06d05510bc604a82f085d3025417442eb812a0baa176c09505d93f8e04a8fe285df0254177419980d606620cfc06b033d068603581a0816f024405b40b5812202d205dc09101750676035819c833701ac0cd45b38da616ca1d5c6d507550ec636a83b087531b541d441f9812607e226dc06f09b5137603784dca1bf070486f50038daa400a26bc49309ad45660288ff89fb301b47ec515786361bfa8aac353218d42b604690ac8f371e6c16c515380d6071c0cc50dda1ba01da82ec06b037a41728a8c08b023207f40f4514f8c5e00ca39ac73510ea1eb41af514d8ce61bfa3d2c8690f4942ae07a90aaa0df040412c47ab80d607140cc47a185b2)) (q (ReplayFast.packedGroup 6 0x22c646288b0a73b051c9ca939ba62243329ccc06d00d6115c1c183ec915b22e445684c911694e5e036806b06f60fa29cac147250d4e4e39b87f309ca133c0038078a41f08bc9075391a0b206329c7c32f24514e361979046a08706bc82147298e520a729c5c2f105d60e0c9c4c43708594e1e2e99385839a066a9c1c25d27030cf414e537f8ade46068c08816a6fb012c07f8086a6f7159426c4989932226341ff8988a6f3036c06c870b0d354dde377870ea6eb010419c825f05f21c843cf82d8a6e70ccc0779098a6e302d49b7c4390dfd4db6046808b1a8e10a467f50fb847a0cfc87d536b8466047c0c7536980c608ec3a853678b324d9624d86d0837b06f40cd5363866a0a8a9b0c239031d1c8e32286510e454d7e10a8176a6bb1584330849b0a1d4d6e922861ca6b321443294a21908e1eca4c7c1e50835220e3de88830ded23f647e9359131e051c5105359828605244ed48fd934e27d40a28ab29163227445881491145231647e88c5028e233a47ec145028623f29abc06b0336009c073458f8b1e4d5637886d0872f12a42d48825105221043de863b0d6e0e5a9a9c4a926a3188c31a534f8de24d2a815c6b10d6640aa9a6c40d25254d2e2cb85f124f617729a4c4a70c694d1e254926aa68b1bf4112822300a602e29a1c6210c6a146c9a0c80f10854cfe3119279a4f2194a99ec6231076211c329533b887e19ec0598324a673015c05e53379f6235942718fb6a66b34bc7ad84e31eb94cce7a98f5f0ca23d92998c6230c6e49c69388844a65f24240a488daa65b04ec2d2532ba65636ec2898db4a657145428b8ecca6530cd441c53278cfa1c4a8e3c671238d4c9635d85a3904e168a991c8270d754c86140878ea62f19dc98b531f8c6e4c7642087b8a6370dcc0a18394a6330dcc1ca5317812e024498ac57d0a71386e31186369b9b025c049860b0be9234604a8e1b11a207fc1008e2691a3386c04880951b2607f46e648c7812e024c98748b3918e23444528149116523460a2814311fd231e44f88c7028e23421e2c6eb07894c4e3dd8827250d4c463de8828a61f16442fb530d85aa107432a930190a21f4a76ec8410c69386e0488095012636fc76e82031c35471e04b8095238d374e01381a1012e024c2cb85cf0bf1370e6e193011c5a08046e9530b8f9e1f026e1cdc31dc51f2e3e587388e5f1cbc4415309a2c61e0a983c02700321b543698174a60b025c0499146a607024404982530449387634686ac9b8738741018dc2a60307f40ff8d98a5ff41640c352fd80ae02e297dc6af0d6a170297cc27504ee1b4297bc6d104ee10c297ac08d065a1d42979d277087e02da88cc5490906135488c84fca5e3019412e871aa5df1534241864509a94bb632284d2a5d7047c3f852e99e5607fc77a52e7811e152c41c52e5867608f484c52e381de03e465252e184ba0a1296fc16107614b76081830701714b6e21481f8a5b3193c17552d78a4e1bfa96ac10d01cd4b4e2b284dca5a309a417452cf9f164ad47d052cd823e08cc031874b213242cc38f879309960a8a965c04f010d4b2638c8b78892f16642ec84970da14b1e2cb925292b3188c31d494ba55a039c04984309293252c4a484a912b1252e25584a512954b1628a85131b3543de20990f704b210f436a910b05860ebc10684310696118c376860d204a1c3287bc6c906fa43da961c6210c522c0a905d20b099d4b064038014a57f043c0808da0a57b150c272921909a5391619783331c894aee24b84d8a57300dc28a80a0a56f08cc08f81e8a56b0d1422e52b3a1e615c2958d1630e814abe86d809ea55b02541a580e6a55719cc33552a98a624a9e33c80b8a54b1c7c39947f180c61fc2882d10505ad4a8e17b92a184c20b5a94fc05d006543de22e845f06a643da94ec0ab06491e7619683570f3a0b5a94dc32d04be0bd416c5299825e068294bc5cd252b158c26e527b8aba49ea949c37b087a0eaa948c42906961172947c42920394a362ef84b4a51702cc11452898c4218da943c5870b494a1641b883aa50705741d552818b2e17ca0bbc12903f105c60bb801b02e149fe1a58462a4fb1824287527b8926136293cc635097b20fc42a44b38966007c25e5277820a02e293ac05724e714a424684b4a4e31ef41c9526f8a0e47f2936c37d086149ae410883d0c6a49a635a85a2a4cf16442d9526586fa0eba931c1f5044d49860ca925f8de2177292ec6f107cd496e3b485a8a4b30dec1d652578de206541f3500985c6402292ac5070be1494e0fa85f2a4a316442f8524f8d8e17c2840c3652101493621b86fea4971a5434980e7248a49262c1861ca48f1a54073524584aa039a921c169075d4906911861ca47f0524104523d8f4e0bfa91dc4210dfd48e6171842aa46f0dd420e523584d20baa919c08f011a25f2918c87b10a948be384842ca45b15642c180e692fb188c32c493392661c644be522b869610a4232522980ca1fd484b9049244f4264005829ca44b023c2a68838a447024408080e6a4431bf429a5123a246192a90fc057016d114e20b8452a43b123429e47ef8e7e1fba6f6c0f701d603d46f6521b89a24866895807aa42f043c898521580c616ec4359007031d484e3ad873ca423080c04f520f866211b4227520d866211b43a887df089d482e8958078a413012c05b5207825e) (q (ReplayFast.packedGroup 6 0x19ec33982eb05920b0c6a38d551a4e023413082f501f20124a0384c511c9196e46188a300d209946b089550b6235cc23e85ad0bbe07640358cef00da34e430c80e301ae017c01280170c16256c0b483a5016e349c65b804904ba02244ab8d810bda143c67f864f0cb6197c08f8d8726ea351a4abc08908fa017c2a48517115e255c27a817d2581256e0348021002e05b44ad895f0bda084c6c08517196d257e07180d7004a17dc9a286750a1d256e4ad871512bd255603481d917c64eb437f93b91ae619dc4a4c94912aa129c4b149738dde4e62485d2fb0c91230e451806900de35f43058607118625b438a8972918701a4451806f00d633ac0368d3504ca35740ec8d7d0c32343c116860b27fe03840be8183118624ec12188d705920b0c6a88d23065e11b412e8d69053611843c8841503ea1db40f78cfa918701a4451806f04ca35740ec8d7d0c32343c305860727fe179c36e86f710f221dc3da882b0d661c541ca890b02d22374121894291470994037806b1cce139c2718e710da6177c2f288a31fa63b5430c8f3b035622f430588c2914701bc03586170c363ed476b8f3d035622f445a86dd0dee21e443b87b510561acc35386ff07460e544514e7189c6139c24f806f1ce2185c7da8c8f282d39c6037806b0042005c9fb8fd31daa076430c817302de3cec1d281fb01e606ac1168e711e9d399e132806f004a005c7a886171cce07642f284b927823eb2733c2651cce506645e871911514fae079806b1d9a3d341168e709f9b3c942728f229f5f3cc42728f329ea3009400b8f511f5e13947358fcd0c363cd27d7c06f004a005c7358fc89ea3399c037806b0042005c0798faf1f923ed476b85b103b208b40b9816f074a07ec7388f509f5f03cc733806d00d613949f594190bbe17942d888b5111a22f47678faf1ede132426286dd0b721bdc43b826319ae0cbc7ccc2c91f3150669dc8c871f5e505e0ec93fda75a46529f5ccd51f9939c685c90e89ccf009400b8e671cd716c425c4e6780de01ac73384e51f923b2430c93ea9ccf399c7e68ecd0c3206ac7994e678c2e186c76781ab1e6939861d186fe99ab16c49dc426584ca01bc0348ccf19aa39a427380f7277a009400b8e6f00d201bc667806b1c2e39ac30c8e31035601b472088bd1cc2179c30688c29cc3223402f85df116a22dc36e86f710f221dc41e882b25f6170431c858b0b1a00ec12e92a521d138ce77393bc99ab01bc13286171cd5121e0378e211c6208842438d9c84cb099427184e500d6009400b8cd51cce185c73286191c6603cc9d08e611cdf179425c4e6180da390c0358e19116a223445e84c90b7216fc26286f710ee098c66b833d067639c49fe8e609ccf39bc7338ee70a4616ae2f885ab277133562ef8cd52772399a66ac5df0c2e4ee4732448783fe2272132c06919aa121c13254138bc212e2243c0690bbe185c66993b9277909960348cd500d201b4661806b1976332430c8cbf045a185c669854309c203ec24384c90b7216fc132941119ae023c0458cd10bda32f2a08c06900da330c19782c9198d0996034806d198609741328263107621dc31c86f712ed335e116904684c70994131872a890f01a40368cc300d632ec02f889b12da5054243833b0782426485990970022048409184d50c8e190ca09448780d2504466b4485a132425c26a8011090e121485983c328255056322833d2132425c26a8011090e121485983c3077e504e37b872b10ed504666587150e1625caa07c2c31a4d5036010801702e605bca05c6d5118950263fe8880a80f0cbc02f874b0ea24e3438f90490c8e190c090812305361cac0bd88770dee22f283ac08b20e95016037806b00be50146db8eaf0f2e3aaaa02c0f30356219488a8ef0a80720043c85401867644429ffc8bd11871c5446153fd8e2a1c2c4614e39858638e29fdc025002e1b4c25c8c00a7f300dc83953f79f664fd62718faca71f4e3c00684d4a7e7087c05a53f18042005c10a935f086a05d29f7c037256202828d1c20323454fb68d98ee7804a005c25b4dc79b8e3b9c1008dd69b8f080c0fe8dc68d671ae435985c0a7d706ac79853e980de01ac74581a71c614f9e2838668a7cb19ec059853ca7c709749c653e1804a005c33b84b6a7bf038c01293cca7bb120c27a53db84664baa9ecc0e108c54f5e16486aca7ab0e8c0af8412a7a70f0483e53d199e632fc64f81ff197933ce9e88ca5040233ca9e8c20303fa328a9e7c2810c79468e05091a3029d4f3633b86710a1d357e0348089011e225c65785291abd4f2e19e832f1aca1a946a553c9a78235729e3c621206a18d441e882ca437004c002921aa74710e49d153c58c4218d29e1c4e71d914f0627284e71f514efe03580691ab606a467453bd80de4ef427284e71cc54ef60378069199e138466653af80d601a49d7417b82fe05ec83253bb8fde02829dcc025002e12e29dbd0e90e620a6441c53b3a4e24a229d7d3ab275e4ecc66493b5835a32ea9d9c06b00d206cc9d8c1a519c94ebe03593ab00d2336c65f81a91a114eb6010801702de10f40b953aba75606dc0d581b11c214eae9d58e2b035e381a9d5c1a7036a3a129d4c2a30ec2063a9d3c1b5034e3ae29d2c06b00d233c468a81a519a94a2e21f928aa74707d411153a1835606c470c539f886a1bfa462c43d0dfd) (ReplayFast.packedGroup 6 0x1e8632887a09bdb08fc66ac5fb0c39255606983a500de01ac764861b1e6206ac2b58fa91cc6076427487fb117a21fc37b87190dba33544e143a581a601bc03584e309ca37b41d293f71c223ad21d2cded00ea068c27284e304ca153c069806d00d625547668f6d1cca08ec2dd83a511360b0c1648e0692ab15f44aa4ded89ca138c132854f01a601bc036806900be37b411d85bb1c164fdc7ad86a30d564cdc7c4864501ea4e3ca0d4e0b84ca034c27184e51bda01b470581d91c7e178c164941d1c99382e13280d309c613944aa8ded0b7622d42be83a51cc938262ff88350ec937b60358eb51d9a38540ec806b00da3a843518ed10c8a22e24aacded1c1e22b413280d309c613947048e0f1c16255c2a7806d00d601d470c8ecd1d421a8c30d91951cce3b4474483a31b6a0cf4322823112aa104a711c3b320fd386603a8ded1c16139427182650a9e034c036823b0b7606ac44d896d05860b2470c8f6d1c0f3d347cb825d1c0d3866036805f0d46186c78894151e6d382e27284e301a601bc03593f71d6a382c708c1ab0c363c82707c26501a6138c2728e09034607647054e0980d638542dd8e089c1737b427284e301a60994037806d00d64fdc75a8f5b283a1aac7c44ded89ca138c06982650b6a38242f18dec9c13153c036806b00be4fec7328e151c7e08ec30d86ab1cce38bc7268d9b03560224a0d4ded99aa0e9627284e301a601ac766806d1eda3eb42da8021002e177c0b7817303f60e947a6825d1bda3ccc0d593ea9bdb099427284e301a601ac766823b1f5a01b47b6854f041a08641648ef91bda3e5c0458e079c66130c9c64cd592ae177c9fe40d3804a005c25b8025002e39ac069448780d601a4118823b19b5034e243806901a615f466940d39c22099406984871c0e16ec11d854f00da0b2466a8e090a5e14a47218e531cda023c2418e329c1301b402f8da11b223654291861b1b3e363404781ab283533562a785111c0e08ec16485bb00da017c04480eb19aa148c30d82c31c1638ec7148e371c1206ac87493b72721382e0758037011201b402f8e0b0356506c03b8e350e660bec39f80a29c1701b402f8e251a7a388a704c05f1c52394471b81ab10d644ac8744cd599aa394a703c51100d63864297861b1b12381c1188e090592383a704c06b00d232ec075803700da382c02f8d3d05863822719c32f01ea017ca0d9099034601cc84b940709aa003c14b90b299ab03ac01b806d1c86017c69e8e38890f034c272806904ca01ac65d85bb004a005c25c85df283d034e708826500de121c66a80d31cd116ae1c683b30825034e719806f0bf614440698d9d0a5216aa069c06f00d6385ca12823b00be022406991aea84f097414d542580da01bc720832f235f0b247274e4785aa3f6a243ce1104ca335403780690cb64f8437f861b01ae01ac0128021002e333c70b8e31047606ac2be92f3096a36742f28487115e391c44e81f9013a10dc4504e4780d201bc667806b1c2e06ac079806d1c82038401181fb087210fc21e824705d2104c3c191af1c8d384601280171c2212e29f8d3f10dfd508e41487bd0735508601280170afa12d2708d42104ca01bc03585b11cb238442a7823b0b76508c30d8e2aa84701b471e806b1c2201a4664805f047e06ac0f1888d28361aac724542180de01a49dc85b11cb7332472c84e51cb5507e493871912d950762a7805f047616ec44d941b81ea0cbc41c87f10e62000c03b5417991a139c640540d8042005c21d843f02d94fce1309046a7330a041cd9375a63a18f297dc33521254b0607a806f00da3d0c6f0803b25630bec958885ca123074c01080170746086c0b64fd399f63d4621b81f89e7b004426a4e718586348a733c0d7002e4bcc93b8e618cf21bfa69ec32f04ba0bec69e4d4981ae005c9f94d3da122028c26387410f260a724b1c06d00d20cbc1968d2a91870384034802305e60ba44618ca705ea32aa461c2f705f63462451c2f91a79196e01280170da612e2132c26500d2228c32d86171ac601a446182c91aad25561d9808920fd230e0ec806900da34ec5f280e100be008400b802319aa35d435386ff074605b420981fb087e087c21c83b319720ba402187971a91196e451826500d2009400b88c30cb636142708e6b1ae9196e13288a31186186432d84e112aa07642f284e100d24ee46ad495580d2009400b896312aa39ac6ad496380da01a401280171cd634ca4aac54312aa000400289631cc216c4a064e6192ae01ac034805f0042005c6748d0d0dfe08b407d83a3275a257c0b6833527aa42641d983ea92ab25544b1ccd50e47150c03489631a820cd434e93df1aee1c8c6b8496381c2008c33c867105d525564ab86ff12aa257a4abc021002e1b544ab495f81c201a4010801700460e8c9d6816d0b6210fc21c82e91a8125564af82c912a9257e2a180fd12b7256c36a8e6092b7098419a808d00d601a4010801702e605b436985b10dfe33a410a93d519f20ecc96649578da605ca4aac0691a9e2f5c2d893ad0dfd196e13288a301c201b4034805f0042005c0118be31a7235840ec89550b6235cc32d86ff074605b40fd843f08724f5410f82e9076632dc6a3804305921e5c6aa465b9186228c03482651ac225542d88d7308fa177c0358cef0c32344c11681d900da34e407080230cb6)))) (q (q (ReplayFast.packedGroup 6 0x32ca2dbc06d00de01a469a80e101ae017c0118259043a10e421f8cb305d2022407890bb1a851206994873c819301a403786411af601ac67580c912b618646be823b0b7a16dc2a2806d00de01a469a806b19d635745ef80e101ae008c45e84810dfe096421e8439087e084420982e919f60ecc8b78d4289032234037806909024f846b7448180d201bc6bd80d300d633ac08b806d1a6a357402f80470dee0b2443b8d5104c60cbc07e909920fa1c841df84810e55256e06480d300d201bc68786411af603ec4aa8bdf0dfe19dc45793e127be35bc2898d78819301a40378d5d0bca077c069806900de357432080c892ab01a4037806b19d608b408b806d1a6a038402f8955048e1e0c3c090830eda21a42c483b31ad2117420a842122a233ea4aac06f00d22552064c06900de032468749558406256c65940c980d201bc5ef89550cee1bfc288806b19d608b46bd811700da34d402f93b91ade14f44ad80c904ba39c24adc0d700de01a4010801703f607f47e980b48193011c07d82470f061e243ac881d029e15cc25080c90e41255e10191ac92ab01a40378025002e12d44a48d6e8f4300fc07691a28c83034c034806f00d633ac30d8d0f0ad601b469a857d0d561a8c6a88d7f0f420efc1e1861709da35f43fc87fb0b6e21b443f86410dee25ea3d0c06900de01ac67580d700be005c0d2822d01f221a48418783048e07ec10180b719651e5e03780690e47343468984e11a1d0e962708d3884cb32dc2708cb082f7353c2708d5481a70e94069826500de01ac034805f0f421e5c661817b1ade343c6758ccf03be186c11d8d7b21ce1514659808901e214641648d51065e452a0bdc95700d205ec6668d0d0c3638443918d7282f701a44ad861b02f60b24683417b80d201ac4ad861b19b616ec65f81d9090e153c4ab832f19aa1bfc1618cc112aa4b8c0bd495b88fa13842a7895700d2017c4ad8cbb1a26076411d85bb1c22439c65b82c91aaa331c3fb84d50c8a1a746c34cc781120cbc077875299871e5c1d280d300de01a46ae8d5b1a12228e270861b1ac11e5e3d083a501a60994037806904621e5c5ec8cc91aba356c2a784e108fa35844518cc3195e32f46a4821f087638d2661c06900be022407693cb0ea523a696d8cf6914701a40378d5d00d633942dd854f0fee135432286a31ac91e5e3d083a501a60994070806f00d2017c0118957114635bc66781d9198632cc02188e907464eb4a068e35059207ec21c93d51aa20ba41d987971a8523a611f85fb11d1330e0ec823f0bf6330430e8cbd997a1bfa660d40d1a9132f62988e66914709942fd823f01a60e9430e87a11146255c8ca4cbb80d601a4674895f89c233ba4adc069277a334a4abc0690042005c36a86d3179607640b948e9a32a1872470c06b00d22f3467484e1232a33ba451c0e100d601a402f8023114633a465d81d9074638d49d682c3281a07ec21c821f27aa337416482e919420ecc0248ce30f2e3382451c2c30b7617ec11f861d0a9e08c406b801711460b24979852511c223a41d1821f1c6923a6118806900be50446638cd101f2023c84748e18df61bf407080d700d2005c01182f31a924dc46608cc705d20bd466248a391d20b2407080690046331c6a78d1b195a07641d18e35281a10e447082e9114523a637e806901f20cbc4aa817b199a32c469081d912be01044ad417b80d2017c010847d11c210fc21b843b1c6a07e46608c9f197a09740248089259a05ec97548e191ca177c47084a911d1255603488c3086a10e471a8cc105f6327a3d0c3a501a60994037806d00d601a401080171a6a34bc66f8cc31a6616ec0ec84e11a721e841d193ad281a0b0c0b685df1a920b2421c88e5118634b23d0c06900da2f4c8ca43a580de01b403583a512aa139c3d08f5d1c823a8c7b98c4d0c363c4c0d5919503b201b4037940d0586352416488a11e86378417d8f568f43255401e83a504ca01bc03587a11c2a186c71280f30462255c72c8eb718e21bfc7198e35074e400c21d935f1a92383c77981ff1be938d6010801702ea17940b64e3380d601bc75b80f303f6383a4abc0f301c201bc03589571806385ca1286ff035638cc1648e4f10ca383c8888e5f076607ec22e843500de035c00b80b51b3a01ac70b81ab284a03cc2208e0f222207fc72f84211c4138ce037806b1c2e06aca1280f301c210dc1648e4f10ca44441d9845d1cbd255e0708021002e008c0ec89570dfe0e8c9d6940d02da352416481fb087208549ea82e907665012712c0e100de017c0108017004638c47918c2903b21bfc1d193ad281a05b46a482c903f610e49ea8dd71e360ba41d987971e2d38563d0895509ce0e9406982650bf601bc7d98e69282e385270cc3c110c9385630e8e11a1221bfa707c1ab1c1742e403b47a192aa139c1d2806f1c16383c3d0825d0d4e0b0c7a74e0f80de1a9c7344e0b92aa139c069806f0d4e4fda703c73100ed1e860ec826505921e8466ac6a719a91e864aa84e7074a01bc30d8f9b12aa139c1d287a09bdb0bec05147a181c2035c037801700461a9c33886770cf21a749ef82eb01723f447ea8f850f4238124aac3a501a609940378fa91cc632040ec89551bda3cc484886ff00de01b47b580e101ae005c01186a90ce219dc33c869d27be3e5417580b91f963f147c18e0104c2) (ReplayFast.packedGroup 6 0x1cfc2798db7063614cc25b44f385f6027a244c0c901a60544164806f07860b0c0ef8039027601ac24480f700ee1cc43ad856d09e63abc08b85891f26128430c83b31f3a08ec0c3456d80de0b0c1648039027601b40358ea31eae045c035806f00da3a8c07b81df111a017c03b87310eb618b47b48331047220e42b68541115e4b042948f708c5b01ac037806d1d46077c25083b30c32061c11d8f7489e703dc45e832f21561ce483c871906bd128607080d708ba0964209843924c91226064815100de0f0c30d81df117a127c164806d1ee63e6c274832f01ea1fec43f82c30dee3d3c36f91de8787054406480d30c36077c1e181a728310f0e037806b27863b5218dc0d703be479412c415180de0544791831b05923c6a18dc0d300de01ac0a88e8b022e01b47898f23027603249f4802121560cbc39890c10eb61624796831b03f60f0c6eb8dc725b607e478b841525450f0e06980c902a201bc791831b03f604ec9f4806d1e2642ac39c9079065e03d406b801721a202d218dc06f00d63a2c08b813b27d201b478990ab0e621ccc3ab873f01ea00e40a785a106363cec1e18f31094a12840508dd705863c24978808f112e149479c43c380de009400b84b50a2214bc0508dd6863701bc01280170ad6139c25c8fae82a3034c064806f00da01ac07981b102a20c6c1e1822d1d463abc85587370f0a11dc12743c38192034c0d880f30072382a18dc151019203cc069803900de01ac1648cc31d6d0906079807682a3197406480d3036203cc06b806f00da01ac010801703f6080c0fe81511ee63b547028efd045a02d40fc82f3082a090485383071e9e3e14874825d066a4412120c02103f21054035806f1daa01b47b98f9b196642ac88887311f86430496d92a11f090546069820303f603240d880f300de035c036806b00be005c273889d02a23adc7518db71d9202dc05a852905e60b247698eaf1966023c2a090ab0e621ce441c907904820d5a0a8c1fb01a603242738203063601bc06b806d002e05446f08f6b016e14cc037806d189a1bfa0a8c22d01a6045c0fd80210192139c44e81fd040606c4079803900de017c6668df5059237ac65990ab10ca4444398873307860efc6ff875b25b6219c6f2808d02a2226c41c858b09e618b42444ccd863619740648ccd01ae005c05b80b50cf601bc29494170dfd333606b8017016e02d433d85350cb61bfa659c06f00420cbc19d83351f264b6c7bb489d83fa07ec0d880f300de035c036806b00be005c6e38eed1de639ec77b80b7045a14a477d82c9011e150477885c1a1560cbc81f431b8cba032406981b100de035c036806b002e18742e08cb303f607f466684e7113a371c7768ef7016e02d4294830f06363bec7778ee9011e150473d8335111533360378e0512aa3bf2659c65d0192034c079803900de01ac6598ed5198708b47074cb38192034c0d8865d0c3a1704079803900de01ac273889d00ee1cdc3c28247045a08ac73d489d8dfa01bc012801712aa182c2f68e010a72330a2e0c65d0c3a17ec37e80c901a606c409d8025002e026410185c10442182c2f68539113a139c6598cc3896a17949ff4cb3840606c4079806f1f8a14549f7489d80de01ac6598ed48b8322742f285e3119e234c46b85870dba170441788810ded3306070842108b932ce036806f1ee608b40d880f301c2008c21c843f05d23e1419a911120b646247e14cb1845a03cc707495581ae008400b82171ea202d232ec65d045a01ac03782310c2e3b5a32ec0c901a606c407980392612032406981b101e601bc036806b0042091c0fd82030cba37846e38db703f2255421084251bfe47146f2495581a6032432e82030d4e01bc5f786fe8cbb07ec06b8017016e14bc292865d01ae005c05b8525197a1b0430b85f08cbb035c0fd8017016a07f40d880f3007201bc036806b00be0084187831b086e07e477d8ee91dde3bdc7768e7b08fe43a408b889b0e650326037806901a6035c035801717be357467581170192197468781a5045a06248418783196235ec4aa80ed196632f465bc57d25e52556034806f00d633ac11681a517be091c4aa8203197a32ca658c06900de01ac675822d022e06940c490830f062f7c06b801701f6091c4aa81fb040632cc05b8fdf01691a8610186a092b7035c00b830d0169226e04682610e3d1a8607680a08cbb01a4037806b19d6045c30d86191af635f432e889b12b601a4037806b19d608ec2a2806d1a6a038402f832f01fa42cc3a983b3078220d46b486030e02118a32ec06f00d2077c30d806b19d618646be823b1af6151408b865d00da34d406b85df0d4233ec0458cb10592354407e8873216635a41d990f6996301a4037806d1a6a0cbc4adc2c91aa11a86034806f1af607ec0368d3500be083c6598089007e03c49dc8d6f23320b2439e8d51065e20e232ec1df0c83035c12c45bd8eb21dba2dbc021042210840fc40c980d201bc3208d7b01a601ac675811717be03240d18183034a060468786191afa15142db86ff0cf21514036806f00d234d42de865d065e0cf46a886a11afd19764ad806d00de01a469a80e100be008c3a790990ee21f743c9911d1a860ba417584150cba35fc0f790fb19f610a46b4495b81c201bc0348023011a023c6a18d790cbe0baa2dec0d700de01a400b80f1223e)) (q (ReplayFast.packedGroup 6 0x22c4348d4119f21dce1d992908d53103c22e462d8f061dfc8418839098b13140c44481859203221d2cd8709c235da0f4c06d00d20e9469941518192077c0d1807501a6138c0a881e909020f0c31682c91e3118b603683c31e22045c85587310eb6128430b8f34890307a403a84e301a600e406481df034601b42408f111b960b0c3b980eb1dfe144416492b11e19120606482c903d2054406481df00ea034c316848101d603d46e744818ee6148c28881df03461aa42404773804a005c2f284b4890300e408b805f1b9e12041618f028d5300e408b90ab065e1cc439c907906b61aa46ec82c3011e120c9788dc88d53045c85587310eb61624399873f0072017c010848101420bdc0fd820105863c1478092db1db518b60f4807509c6034c01c80c903be068c08b805f1baa03ac24082c31e0d07a60a8807509c6034c0d180c900be07a4316822d01e600e40d18117004a005c30b85e50f1a1aa425a851112ae1dcc25082c91bdd1aa611681170d52420c3c1824704060b246f4478d81e60f0c89f86a989423e620f4c0f302a201d427180d30072068c08b806d0c2e17943548773094231440f48f6e8ee703cc89f46a98c2e08b4069811700ea01b4a108ddf1ede080c82f84a08cbb02240478de28c830ccc41c415180ea034c0a880c88c5b08b4079811721560cbc39890b70eb641a443384c9098a489a240c0890901122627184e50072045c037806d00be3ebc78a84891bb6022407582c31e16120612e848121d21304952448989120b0c785448980da3c5401c805f04ba3b9c29482c91e7e3c740478483254a42aa240c25d011203ac87487310eb641a497881890986033414e41518bca138c27281510592009400b84b91f2d05460d185e503be0b0c07a803900ee1cc4834875b022e01b49dc84e509c63db47998f4d065e219c12e84c905390326069813b01924ebc034807500d6054467284e50c364e9a0a8c0d30192069c0a8806901a604ec06493af00ea228c9df415182a201a406480d3034e2f6409d93af034601d406b861b1ac2150c12c86191ac608ec77385111abe4fb40fd806d00d234bc070805f0046087421f8439195e0ba407880a1090234fa0a8c0690192034c0d38bd902764ebc06b803f008e01146578d5b1a3a45dc18e40c980d203240358ce502a2358403a84e11ab612242dd93b90b57177c2f288b48adb179412c448989120324034856c8913032403481511ac201d42a180d300d6339408b806d1a5e04ec070805f03c63424446822d01f61224841858910d206246ac83b30b76358c3058462891301a40358ce5045a01b4697805f00421e0c84c824706760cd40fd81fd1ab223a469f415180d201ac06480d3027612240a88765200a1fdc2d581e31a122234034806b19ca08b403a806d1a5e01bc02f86a327961aac99b8d4b0aa203e43a745ab80ea01a46ad847d00d633940368d2f00de1a8c99b85510c8a13542dd856d8c32358a0a8c61b00d20324069806b19ca045c684822d031216d40a84295807e022408b822d0d4203b43a0873d21061c8441c8295030d1226244851101a601a40648bd903d232bc01f806b19ca045c30d8d0902a208b435085b50e82420c0c44489804a005c25a85df0c360546034806b0192339403a80d30276078c45a85bb0c2e358a064c0c901ea03ac03a84e509c605447c68f890786379a0a8c6ab019203cc075807509ca035c037801718e637e47e686a90dfe0c5c8ba40c981a600e403b87310eb601d427280d300d603240a884891d72045c30c84a11f751226064861b02a3122403480d3027601ac0f1888d0e621d6c399807509ca00e4036805f1e4a3ae47b08869045a045c0c484c1098a054438f44898cb64f8439b878501a601ac30b86ff09123a1475d8231048e080c0fe8db112aa39d2244c06901a604ec03581e3111a1cc43ad8075022e122479384a1847616ec0c4448981a6045c398875b0e6600e403a806d00be219c434822d098216ec262871f1ec6054614a8838819301d4271806d1eb613947d6873920f21cc43ff906901c201bc03480230d461aac99b8f890aa21914199835b21261a1c17992d91ef101d603780c902a201d424493c10c363eca244c0d300d601bc03a8eb70192069c0a880390c363ecc07b8e0700ea0324069806b00de3adc0d3811702a2186c7d980f70c323ed411d85450912110c63880d7002e1d6c3b5818707661284967841527c21bfc2db8439086e3bcc05a92b7040237d2250c06f00da3d74034805f00460d541978839011a02240458f7b1bea3bcc167830d251d1226035806f1d6e01b47ae805f07c63e8419d83c1112241f21e1c65b03d3035c00b91950a5e4bca03ac3c301a603240a882c9007201bc09d806b03be186c1618489034e01d476a8eaf1d2a1284760856d1b6e19040f4820f023239ea2b6c06b00de01b40d38ea303be00e402f808905f60c440a1861925c23b5c3c6854525c90c4617d825d065e13cc3a0878d0f264b842d5829a83d301ac037806d1d460cbc32d861b1daa077c06b805f002e190410781e91cf61dcc3b8808b046a41e43a7854106b63b4c1798529017107a6035806f01c2008c0fd820f1cf608d48de81e91d561054174831106351286035806f00da3a8c1618e9504ba0cbc0ef865b01ae009400b84a104b20ecc0fd829b0f22) (q (ReplayFast.packedGroup 6 0x3240a8826307d613bc0d287970276045c2dc85b5074a153c11d81e901ae01a437f82c902f6096418d832f087a0994209808901de460a1d2c07504c607a40648069059205ec19785bf04ca0224077869d00ea098c0f4823b01a6045c2a7813b02a216e42da90b3077e01a402f83a50c8a12144bd45bf81ae005c95344ef834a13bc3cb45b9a4ce179a2d5c20f016d13be33b831b0a7912262d58ca484c70544069849f04c612240d288bd0b7213bc3fd887f0dee1b6c45c45b98912034c0a881a500ea16e42ef88ac8b73122407980d302a2069445e822d022e179c2da818921061e0c3c6448989120fac131849f01a6069c27787fb10fe01b430d80691a7201d430c8d850b764ee42ef896b12da191c37b44898192098c24f815100ea034c01280170b7222f445688b90db61bdc43f87fb09de4a34244852323f916e608b813b00d2069c68983c30592329468385aba5c601a40368d05065e022402f8617274a08ec2a785bb198e42cc41a83b30782180c685870127b10fae0a8941884c7009400b84b701a60fac0d280fb045a14441318589807e255a131c0d307d606940a880c9117a223407d822d00ea150c272849f022e009400b84b9116e16ac26484c10b7e16e437b887910ee20f43548263008a162431692f10efe1e3638c824c8c5b01b4034862c8b1308b40d2865b01c201b4034802327c632a429985890dfe258c449830f05d1098e03680691a2e0b241318d1b065e335a354c27b0c790fae1f5807509ca054406480d30d52196c16193e10a86035c03680690dfe0b2412c831b087e10f421c82111952329c65684131186328c022825d01fa0cbc1d9888f25991aa60128017096e139403486a9008a2262354c06909ca32942948d11090614cc288865b0a86045c04780690592341c07e85730dfe2054161889687d70fac0128017096e02642b593e10a71149e01280170a4e12da1f5c0d300ea03240a880f1007e139432d811701ae01b4034805f0f1a0b0c30c8ee70a22149c96b86a9059216ec12c8d571a7634a421f82fb07d622823c6c07509ca01a406980990ad604ec30e85ed0c1633cc110878991ae1c5446e43eb84ba0cbc6f68d3d0e8205fc1f546a98a22035c034861925ae09640fd8211118a028420987410766420c9b5818f04763402316c2c91a591626116865b022e035c036806900be005c316907d049a091c1d9846d03f607f469880b719ea3304887415182a213162f293b88903091c1e7c789103a15ca14ad049053909160fd92da82a3054406480d300ea120412284c50346077c1e78589022e185c2f286a908fa011c4a4822d00d2144429282950186153c4ab8cb8852b01b4034805f0f1a34b414a8cac8f1b08b408b806d00d203e44ab8ca90f1a32e2354c22d00da01a46998d4f1aea0cbc07c85bb0a9e1fc22c4c11701ae01b40348017179e3414683832f232a185c68a823b0a9e16ec3f892e30a4a4bca262c07502a209141e784810192077c0d180d3022e01b4034805f098a1aa42a484830b1234cc6868d4f1ace0cbc11680f927a5162608b806d00d2017c02388691a0a342c2c4875d0e3e097444cc2c31a0521a6023811700da01a402f88691a9a34b42c4875d0e3e09741618d1a90d308b4023811700da01a402f80f910d234c423683310c5a0932434c0f9045a045c034805f065e426483e8721078209741618d1e8d5301b4034805f1a2234dc6a98d6b045a03e419783c120fa15443518d82898b01d40a88245079e120406481df0346034c08b80e100da01a402f80230d52344469b8d711aa608b423e804701f20cbc262876d0e7e1c7c44d825d1a8a3494434928f05d233f420a81fd256d21a6179830d242232d23ffc41f20211aa6064807502a2091424080d301c215243ff886911261aa244bc06d00d2017c400871f09ee193c44b889904c2097c68b489980da01a4695825d1a31225e0708023061e0baa449c6fb0dfa035c00b843726e121a61e781df0346045c03680690c2e17944348d331a9e35d419785bb1a1a224611680f90fe121a637e853b10d2103c6604869827601a46798221119e129446647ff80ea03240a88245079e12040ef81a301a61ffc2f2919500d21be45ee853b12911ffe2a4811700da01a430b8cbd17ca2f3c5e98bd70f1b08ec2dd80f9065e1fc21e7c3cf06ba023c034878d0a4a14c45f086fe8f1b0d7403488970bca32f444c84a517b90f3e1ae808900d22f248ca435d8116022404680e100d20084011835d194632ac21282e9087e07e21aec08b011e035c034801712aa4bcc2928cfc848b01d40a881e900d212040bd832f0192077c3cb80f9045a068c069811700be0d746b9847d008e0f3c449862d098a091444d871f03f6080c6a3825d04ca256c69343cf83d20cbc07c80e100d2008c2368d6d0f1a0234047808b26da351c6c08cff05e2117423085ed0d1a0f3c386478d80d235cc023847d045a07a408b805f098a1c7c12e940e898b1d74262874a86bb01d40a881e900d212040bd832f0192077c3cb80f9045a068c069811701ae017c010801709c2150c1ae846d1ace1e3412381fb03fa33e496d8d41011a080c8a582650a2202da1aec32f01f208b4034805f004609343c187870c5a420c83c808d011616241ae8d4119f2359c179928e8f1b08b408b806900be1e0c3169083011a) (ReplayFast.packedGroup 6 0xbc266ac5f30d8249324c0c3f126311e2602e853c8cb70fd498c46578d6e0e52183c4ff19aa10a421b86ff0d7a1c4417081f703ca13fc28182d1012e13c42be861d047e337466b865b0a7a026418386ad0cfa260432b885b0efa081c3c44981a15e1c5c4c04cdd81ae02ac66e4cd599c215f40fc802d00420bc48898cd499e70fd45764cf1a84616a2677c71516bd33b638a8b7299cb09bc1a482f099c738a42338e2c99c30364178802d03f133760198cdd0222337e146832899bb14f402e836986d20ca266cc3f500bd335e16e80e699ab0d343564cd38e2a2a72668c0f726fd333e02e84b6999b03b48d54cc7846a419a661c2352185330609391708b1303b42c44cbd81ee4e4a65dc08926e532e62539342996f03f41af4cb580ca4b92659c0f7257932ae07c906a995308ec90a4453866e114a653c2392389329619791428b7f1b742df44ef812213ba1d2c0390749098e33a8262808301046f64ca3846e07ba2c7c6d30b1d328608292a898a300ec970499f8aa24bb24cdc0f1233125ae1a292d492c708e48ff495b81e24752443c0fb110d221607c888490fb153443e48758a9221d2438c33910e121ae033886a890b15042424957887a4a0a0bdc10302f51a8601f86a092ab04bc9c3494986a20aa2478c10525e50c66082831890bb03ac42e47ff86961ffa474c15d26992396331901e91c30d247f148a39146233405c48dd80aa0a4246bc50f0b22234e24685b2919f143c018849924a60bba466c01d003e231617580e50a1d230e38687130d8e22e621485f2916f191439448b583ea17d2458c6fd115f07d4456c5f30d9e10c2451c0d901b60bac018850e9143159c1a680e6913b1914499489b8ac617348c2489983ea122244bd23d10b5224e1c183e4911f110c9bb488d820245d2434d21b053d1e5e36783e88f1b041405d4729a4361ca2323c26126c5190e30892808c5b100c1ff899a8b8312ac4ac45bf8b0e17122dcc90912f2236c4ae814909563002299c6e70dba1b8c5e2430388620c0c80945278a4e2a3420089bc8a4f0ffc201899e89e72eb42558b9c877f00dc1df44ef80d203fc7fe44c5839a4df2261c25d06760a6a260c0ff241106fe0268127037e05ba244c5910be5121e2458fea890b11fc28984f487d709bc80d43c386760ee483f43bf81d64abc03b43a5836a01da120c1b704810d7623091ef08b90c6e09790c4862319cc31785050cd10a1621f8e6084cb099c154426385c60c820bdc30702a3015c05a40d380a2021a064c645270101d639e87e709e9017e0a880c900ea034c0bd826309c6017c8ca806b0cb6305202fc4e30072185c30d80e100da01ac02f80cd017e09940d8822b045e08c473e8ec51d4e0b0c210845d1d320ecc8ef4265817e033403580e100da00847448e811d1e0f0c16482c3046e08f46d38e831cfe39cc743842108ba07e41d981fb23be068c188405f89c600e430b861b00d601b402f82651d123a0474783c30592153c6d38e83011203ac197874b10721cfc3c5873100ee0b0c73f825d05f613cc0a1828484cb138c30b806d00d6017c07981b104ca0c6c1ae8ecf1d4236d42a782c912aa3ab473c832f2156022c81f435d80d601b402f83c30a4636ac6de8db90592153c04785c11b5d0c6e06b806b002e4bcc7738db484cb06c407980390406382a131c17b0c2e186c035806902a201d40698bcd19b633c424382630dfe0c6c1ae826519410c6e2a7806b00d2035c00b83c325e6255467485110a4a336423e8ced023207f427a906103d50996035806902a205ec03a80c90c36185c67884870a9e336c069803f01da080c034806b00da337c02f82c919c60cbc3a5873f09e60b0c66e42638dfa4f84470417b80d601a40a880c900ea034c036805f004a005c0bd826319de337c2a184c50592338c07e831b2772149c2ef8ced096e023c299867b0586328466e803f05f6097447888a104ca239218dc06b02a201a41318cef019201d40bd865b01a613141648ce301fa01b466f832f0a86035c01086ff06360e9421f8437087609640fc88b10826336c66c85df076607f4115907f0992234a1d2c15104c601d40bd865b00d601a467780c901a613141648ce300da337c1618cdd04ba1bfc18d804501fa0cbc2a1805f004a005c1d28ca105f623c4450826511ca177c25c43a58636035c035806900be005c4aa80b9016a3364294821d023233b466d84830456419218dc0e100d601a4011808d0112022c6708ca119b20c3c21282e884cb0cbc26484c10dba4e3414e86f70f2221dc440871f10561cb408e81bb0462170a131c07502a205ec03580c901a604ec0128017007213941318e8d274203cc737815100ea01ac27280c9117a09941648eb084cb22340a8806b00ea13940368ea501a600e4064805f065e42ac39882c320d23a5c12e91df053a1b7c26186430dee1c6c43c811d023621b2131c06b0cb60b0c74b82c91d624f8407a806b00da3a940ef80d704b20c6c0fd83111b7505ee0358cbb09c61394766415181a605440d383ea82a3034c08b80c900ea04ec06b8069002e0fac0d281510c36185c68a8bcf0592341c66a86ff196e01a430d848882a3034c09d815104c60fac0d285b900de01ac3cb861902f607a636086bd0bb905ee034807504c6034c1f581a50f2e18640bd8d7509c236120bdc0d300ea))))) (q (q (q (ReplayFast.packedGroup 6 0x196c5784dc98c461c5438c84ff14c20a046e48ddb907e18da6e4c3830c46025c278877710aa25f432982d10cfa250c2be861d0d5a08fc4b5820503ca10ca6b8c57d0c3928f6105849f013214f250ec36f22511d566b88a9c897b0c1c25e87551a76287451e8a6717562bdc5d38b5d1b7b0a04310931f1b0928f669d8dbd16b22954572828106e628f43dc839307ea2d7a6decd3b0e322ea45348281147a1ee457c8d8586e60fc41c94a3d8c46210431b4a1d8eaa22be5488719156d1d5618384bd115e34ec51e8d850eaa28744f78a2f13fa28a450984ab050218841b983f124e218ea3aac4f11a7622bc6de8ddb0c46287c2558dc913e20a042e0883b108e194c33e870d0dae1bb44ff8a2706e6161c3aa4ddb915e28aa6dec719141e27b4466ca09119a27ea6c2c8af1a0727cc38c89f8915f10e44578d03119d28f61838a3d1b0a36f26ecc51f268218ea6dec4f11b4f369c5de8b9f095636f45384da79b4e1c645a88a5d1b9712ac6dec09d0ed1369e38c8b6e9b0b0c1c25e8a3d029234ec2788d851b4e36f46e58b529baf4d643dc4dbd9b7a372e2558dc9104a16a26e4c84126a136f63118d3b09e229941408dbb95ea2e741b983f10dd20e4c3dc87b310a21cac32985870cfa440c5cc4da789e212f469d8307147a36145cd8a6d155b02745564d8786de3652556c1490bde2eec58286290dd20dcc55693189b0b052438c8ac30c462b242558769013a290c32d8d75a63a4d42564cae314a6196c140931e958705245748a59169a2db41b986df0cb602743148aad8f661eec395877b1ae928f62788d8510172ab451e8ac3159212ac04e86210a3e202c41f86349b0b13c46c1cd83158a2abc2558a3f013a36026c1c719151e2a5451c809d0956360628f934126a1355e2b5867d0d5928d602a80bc897b12f46774811946a1c5c50944bd897a22bc4088d57115e33f2466c28106e60fd493885c0915f10e445748119022349245cc50f093312649b24811860e34746c08717102213c44668d5f013a22e45b84d81902213c41838d1d119a2e8c04e88b9178120461838d1d09e223344088717060e297a408c30714e91da60a4851f101620443b4877d0b4e35d691f858503ca17ca466c7190e2a228c5aa809d16e622e614084ab1171228e38a90be8bdf2c141f88b7084eb18a433f865283a717bc46688a307d6025c467843903ea4b1c11280e50a1240042f98227205a09d43638173037a074c6ba4d7f8be635ee36086fe9aeb0fa423144bd897a33ba6b9c7bd0731354e1408373073123162b080e6897b0c1c2f788cd114612f46a98d73118a28526b9c717118a28da6a9c3070bde233445182d109e234946a988c5887207d41138225112f094c0b944bd860e0b4427888c5112e2d4c5bd8a9b16e2297c31184ab12fa0a0425e863a912f0c1c46282d109e2357c6928d1d0e2e29d45e08281013a225c4be48c583f60b442788d531a4917be016802f118911d602a80b6860f10dc18385ef08ea35cc6bd8d7519dd35ee21b83070bde11d46b98d7b1aea34926bdc4370bde35cc6ba84371a3a35ec0a48d7d9aae33f638c8cfc9af735f46af8d7f0e2e35ec5b84d7f9af62f026bec7190e2a2d545b98d7b895635ec2e08d6f908621143de88271ade0e626bdc27b1af30dac1904cf387fe33ca6bac0971a06143c01280e72102160c92083249ae7036407283650a1e0c9400f80b69ae319fc54b4d6f8d72169a6b5c8270b5122e62e093410a3d11d623a88b919dd359624d863288eb11d445cc437249a33e436088b888eb349416883070bde13c492686c10be6079468e8d531abe11d46abca370e2e285223ac14908ea355c5b8447582921c5c5e0897d0956215442d87b70ed21df42d382050d7211d41ca4d5f96a61c5c5d14d538e2a1c6468e8b55142e2dcc25581491aa625f26abc97d0956354e92d88549a9b19f4221871299bb155466e4d458b3e07dc2f94d418aaa143a69dc45719ab1bbc38848c98956405a456c4930aba143a2f7c1f519a90c1e21b8307115e17ba35dc7170e3228da2f7c307012e13fc6a08307249a10dc361842b0d7a22b42f781e509fe025c22c84571a7601ac0378d450bba02646a486bb0e3234a235dc92b1276232449b890f1246249c311923f06e61b7c2c3877b0d75352647a8d478e32241a6a2c36b0649350621b857d0c3a493436186bd08563504035806d01ae038412c846303be0fa26a0d0811a7634f61a986ac9a77420494e80e69a6f1bb43684d2d86d61ab2469c097006605b44694d2b825205b2694c94f122a0fc402f4cd99276243c66c891a99df34a438b8cee9a532d8438c8bb09a4b42a48574d1d9a3a347e38c8cd29a3b2b4c38b8a9a959f2b3c38c8a989a370ffc5ad4d19805e007c0b94d1787fe0fd45744d1582760e52689d0810d59344641388429a0f21e43da8821072a1ae42d24d058b361b4267fc62319fe4d4a681ccdf23c133f638a8a1699f705240a3898c99f31c4466fc6bd0dfd33762b086ac860f0c1c67c80970a0613fc67d80b3087e07cc67e82f119ba0d0466f4d018e2e1c6459b4cff897a196267ec02304d242041944cfb83ea33e67f485f299ef13243244cf582924a1a66bc4a9202d0c1e1838cd50be6140c36086ff061e0c1466b4cdd85e203840194ad1a1b22b4266bc57d0a7a1ab41a684b9003a) (ReplayFast.packedGroup 6 0x24c014885899e733cc6a48d149b0b1b6436f86db161510be216842f012a0e226c1c093012a10ba1c4c389071600ca6bac0930122089a6a4c3ff07e20ff44d94d1595de0fcc4e54cf387ea10041ff89ae97430d041754b03829e41541234af7891a143a522c5850d7234542d94a298aca137a4f7c38308ae10b24f0c38308ae10aa4cac0530169234e0cc85dc8caf0c1c3698d530b2217cc6a288990cae2bdc46986770afa18742f2825901b20404086853d0d5a127c34d8d3b17421b5c5678d4919e61bdc43c883d0f6a265451493cf13dd26564f093cf148a35d44ca49e1960627846bac1430cb5354e33c924c9a932ef45bd8a71178636f45864d0386ce0b3a67bc62917751df6140877c9593014c08180b490b70fac2154859886210b41a582ea8f6f1b34215477d8f6e20fc1cc8ac90c75147e42d88590efa203c28f4bbf9fc21bda5d0d23b0e212ab65aa809d14c1195e1838657177e13c444c8aac93fb0fc45234657860e22642c88d450be627f45d081e509e228ac5b888d30cee15f430e823f0bca278c12c814307fa043410286ad0eee1de433e87b710a2195c3294ba189e22b144698aad8cee188c2be861d0bca096408681010d5a14f433e849f24f127f655683070b2217cc44c86d317422efc33b8cf70e32283c67e86ff084227f267bc591113217cc33b86d309e21c6468187150dfe10846a489fd8c4619dc2788de913fa1c4433e86d70ca621544258d5314b6294467b8a569a9319dc530857d0bca18746a982590cfa4422681c6770e2a2dcc69d8de90cfa17946eb814313892efe1838591113235144694ba1860e351438c8a8d0bca177c38a899d03362a4c26b8a9d1a762a5c53b841309920fec0c18eb691a72bdc2878031004a007c2f288d295ef036c2aa8ad18ada187228fc09d0a3e0824564c49f027616ca561c38308aa10aa556c679060e1b4c9264a7390aa212c3254a2f8b22017402c85b2919b233470d49f788c610aa4c0c36b0651233e5498a8d1187161c2d1c4a926a6168c42148af87fa265a408c2a9059d202e02e84b88b8312ac93544bd85d610aa183c3070cf212f42e08d3b115e1da45d68af914d22ea46de8b5e8ed31c6452a8b5916b62b94140837307ea4eca2e0ccef097b0c1c33b867909e212f445885c10ed2369c8674769901627da2e0c3070cf219dc25e88b11a761da44c08811118628ac50f89ff142a0a042e088cda63a3612461c719119a283a458c8b1119e15844614811a7be19e404b8a2f102227c2517c6790e3220444f64981a7be025c68188119162492c4614769897a0c1c33b8d3b115a351433c84f10ed220444c08a2f0c460a046e58dbb16a528be5568b9a9303052438c8ac30c46372c5644811829220445368a65148e297c2558d751301204638c8a2f0b2e1bb42ee85e303311da633b86791b0512f618386770cf213c425e8769102219dc5688a7315ee372c5d0871716a12bde5df8715177929ce33c8a728ed30c1c33c8677097a347457b8ddb0ed20a042558d491af928b667e8a368ed30c1c33c8677097a1da45168717141d1da63b487170e2a2dc23b4cd1d15ee376c278809d0ed212945c74dff8e322dca6edc3070cee376c38a8d5e9bb719dc6b5cbab174535260a48d6f12b12eae38c8b54974f051c52e4af7860e2bdc38b87150cf2297a57bc67914c219e48284a678c6a29766b58842897b074c458446b895618d2183c46b14ba12f46f4867d060e13c45338b5916ba354c52a4a6788d6297425e8d3b060e35245338ba7175636f457b4d499bd219f42788ddb1a9137b636387109bb7354c38c8ba89aa7188c1408dda9a931c645344a5d897a22ba517c14914be296c5218a570cb61b7c3148373232d27f6376864308421c4225ec46b147a34ec18384bd14ba27dc4f78a29142628bc6de89fc94bb37a433e8a3d09e2340c52e86230ca6215441f8d491bda27b26a4c7191bda27c252eca3d141e1c6451544bd88d612f469d830709e235240a48d531bfe382c52e8b7515da0a041b983990f7221049444e0b9a761c645868a710afa18741f88281047e33c26ffcb6f0e322ef26f7c6210dd20dcc8be89809aa737a433e8d3b1aa537ae1b986e90e55354e0a48deb1bae188c32988550f6e20fc6f78a5f1aa62bba6f7c1490cb637b45214dd796e22db457486291bae196a6f5c1490e3237ac311865310aa1edc41f8981148e37b61408e1a9bd72eec2f78b050c52375c98c4de98e261c3436386bd247617ca6a4cacf09fe025c278857d0c3a352454a88f50c4637a433e865310aa20fc6e4d3531519352604b84f10e32352456286231bd219f43298855107e37226f4c71312d61ab26e4d353155135fe314867f19ed11ae2358cee8d770dcc1c9446b88d628f435d8cfd14291aee23586bb147b10e40fa8d7e88d7349418384bd1a3a13fc6e48de108d637a452f8281029228f26f4c71714ea0a042be861d047e33c41f88b0e88d705242358a5f050228f62be861d047e28f42d484a9168928f6412882910821df451e895899e305241cd8cf10f76127c3bd853d0132082a6f1c77b10b111ae04b871714ea0a0438b89850afa18746f1846b08e60ff44f581d504ae039c22a83671c95378e1cb8b949bc32dc438b8bc09b93052438c871516e6372453082811bc1376e3298ddb10a937863118149263e)) (q (ReplayFast.packedGroup 6 0x10e491745c3822e16342e142998532192a8a1c401080623d2850c55104ba4282763c4f10cd13a7e037806d00d63b1c74f86451d8144a6366911f8d8a0fa2889c3750e55444607b80fb0375443e952807aa21316ec65e51059c9e09ec1688320a1cf10dc91c50d9869a4be49c54cb7866632da229c23508a532961de8ca4a17f069485f50d381664802778c43d1de1098e21b8262808303bc0204f71886a3dc20dec1270379434603293b6a0fb018c83e50cf845e4832863c3b90985430e32292ef212a0a82850c6452142032285fc22d1e8542f6273803d00f132f60d58cbd09ca401443380110006482a85dc143219942e60268086a15f10ec14583a8a157052486650a988761bfa853c05b0969429604280e6a127043c86350918d26491a835c34725a9419e305861ca0c31c6457650558122025c29d50518126025c2fb4385870a3412542ca8515e20fd454e503f83220fa2816c2a708c1408615783e892131b1c36481389183230449f83fd1211407e5878b7f07e22b4a80dc0ff01713a9e38a89aa99e71c5438c83f515e1266675388f399e62662216c42d11e60ffc66c4a8587f20ffc5424dbd9b7a29ea752c7191d4940461109001a532078a4a3c715128d3fa65bc862916f93f8e36686c507cd251e38c89469fc31db43994fdf84a608840f185e325313f560e683e2935b111c4d64fd380b605ca799cf3316fd3f3601981f1085d3f2e1c18ef68b331bc42cc4f938d223e4c3564fbb8d2219aa17ec2d505f93e7630392809f371c5438c89cc9ea34eac68493b119913b3604b8f50948311242238a4083e707cc7664f9986820bb27cbc59726a93e4e1a083470cd53de61a082e89eef18a433f930c9e8f3e1c6f882fb1e8d266e021899a9eeb09a41774f7186fa0eaa7abc12f03313d4624680328fc31a243f187e09e87045c0c44f3f8aca177279cc1031e0d3cde0cd83e89e1b3c3453a4f358b764f6a799cb37088a2c3a798c37b26a93bee85e83e29aab35547cb84e31f353ba67748efa9e4b00e403c4f1d963e0b545be4f17a3f6078a78ac3e91e2304cc3684f0d978e0b5459b4d058de23412785c66f0d220ba20abc15700653bfe1bf838100650e161c28efe9da701b40708ed29e0f3c043564f0580ae4582781c5d50b961b42780c0d901b61a6a77fc38700653bf6032941a9df72c742268aee953341c41f247558eaa2a6277cc1690761166e378859b070e1b4277bc6f120753bce05985389de305741d84e798d9e0f924d5cef1135639e45694ef1939a2dfc2008a9c93570ffc4d54ad9888e112456c49bb888a26ea777c6f30da13bb658a844d15c93ba6224844715bd3b9e095812d0da13b6e1c383e49daf09440734cc384c2330a769c06b08c20f8a766c59f0be53b1633a8fe69d2f16742874dbd9b7a0fd453d4e8f8e322cf2732c0271d2d37a69ba839299d33b3467484e51d91074e76283830d9e074c36984391cca37a437f4e0f967a2b840c189bc9bd310e40fa88c711323a3c30c8de91c1d3b4657689c903062d9a762c1d30da639947624eb98c464d224d5ca9d080626aa4ccc99908060fec53b4da785a23ae2479c8f31b4e0fe447a4ecf83ea17da762c4390b2207d442c803111323aee93e85f69d7313c432c4eb781b2118a75aca6f05022b2a758c48b09b5252e2bd858312953abe01884da9d4f33cc7534ead8c46194a753c99915360fdc5414e8383a610e41be81691d053a9602f894e9d431da45484e9986e638fa44bce750751074e44b81d29d0312ac74048978d8610e437f8e650d9e3a3c1c1837d07161b3c21c81f524a617dc30480971c1e143c06c801f268a225c6eb4e97803205cc6ba4e8f8c16494a0e9ce8f03a53a56306924b22053a3e30392c69d1b434c2b94e2594be1c5c53a48b5972a184e38b8b44885b22d448341d38c2610b421c81f51c223a3421c81f510b200746eb843107d600c471281d30c12143c0e181d90bee1b1c1f44e8d887207d442c801d087207d46eb815d0bcd3a2e410932c947b3904180442d8cee10e40fa842d00462162216c43903ea28f42168431204218249564e8990022052742cedd10493a0e1d582c3075d3a062548b809a53116434a870e9a2b492c38648b59a5224ea458c05f123515fe2bf857701cd184e21c8d1503ea182c2168859116a28f422c80231162408430980e69cc339841c94e7f8bf61c4a73ec4af0b6539ee20089c89cf32dfc1fe89ea9ceb0a2414780329ce319dc29e4e6fa1a615ba736c7e70e7939a635786369ccf03f485249578822255a732c67726dd398e278897c9cc34c744ac4e5fa646169a2ffc74f0fd217fa1cbc147072d216e1c1885b1125394e05782289ca3051c1ca4e4f8c461952726c28105fe390470d4e4ba5ee21620e9c1f503a617d2721c281279e0bfc720c7a7108938fe14093308c27184c27f85f49a23169c68893509c7707d498746bb85021aea00ac835002938e68f584de9c6f344431e4e25803a00b47124e358dce38ce2c393248b3316643684e2989e2127c29a4e2582e6375a70acdd700ae089a708c43124fe10b2707c4632059382e25290169bd303649a24ddb90f21bda6ebc223044e040405c4dcb8c224b1a6dec3ff15c936ee2938aa913aa0ff45a2499999e626644ce83f9135129ee55b8a9107f229ea6d3c05f11f135261c4842a9a2b) (q (ReplayFast.packedGroup 6 0x12a448381c920b1241e183825111960e9467986d5120e1be4356932306a63cfa82cc6d5158a2b2c31086d3156e19f41f786c324ae2a0c3749058a2e3095c6795059981a0a4c325926b109133ce36986d5156e1be43569323135205144fc82550daa241c8488d1c874b09443698cf3074a41644ee43a599e6068c1c888cb04a20c1c1f786bd0d861b4c36a8b5f14f60fc41d24cf384a24c8c46581470292178c4c888bd04aa272c9ac8c138e2e27aa4d2c4f11d590e9681d819505620af41d248cb84a21b4c36a8ba527262af2459c1072595094612886d50e322a4c2f188b2874b2f449c78bd1074a302a128c3ff07ea0e4445981a307de1af436186d304a22d5c57289252076065492b834f05620af49d28bd1181603a41d2425187fe22cc183813b0df205244658cf3134a45c497d82510d5a42446094cf387fe0fd437c86d5085a27ec12886ad212233ca4d2c13b07fe052446589a5072222cc1f786bd0d8640ec92b834f275a4e92465c6fb1aea232a9d6c0db04a2041c50384a9056230ec5e88c3f1fde450e2728c3c934b0ffc1fa88b307de1af436186d316c62ba44978b592076495c0a4834f274a094450748b3860e22cc2b4c6d50ad210044d248b38daa22cc35e86d30df24eb4200840322862a440a289f30d5a1c544d5934d0d2a49129d6c6d5275a4ebe38c899ca75b1b5445986bd0da60ffc45489c10292262438a89ab0c2234529d3c40315294e9635e86c307de40ec0368f3f81ce0c1c37c81c90d5a038c35e86c11ffa3cfa82cc3fd16bd0e961d2811720b2062a9d0c117047606229c9cdbd028e094c4ef4c138e2a2daa183c30718264e4c1c883ef0d7a1b0c16082b718160fa46198c49077a2bfa9c9c3ef0d7a1b0c36a8abd15260fe415b83e914f9304e18381c9182531261fa83ff15cd304e36a82c10ad206d49c88391157a26962018a928ad31b544d289df07fe270a183c5e30daa0adc35e86c307de0b2c160830707ca2662183c8b3021a0fbc35e86c30da61b541a2899907d218642e991c31b76304c0da8be317be13845ee84b30ad21584280830706b915a63528568982722cc1a286bd0d860fbc36a899907d2470c36a8dbb068a1af436986a5269a0d742b489ab060e14042598c1307224e4461f84e71875304e36a8715135130366068c49077a304a9b6c1fb26d94e461658bd0981b0eec1dc8c0ca71f03dc07a8c66a717045c0c5429f84ba0a7a9c3c6b7072544ae895918ea09f413c31a5381867a0cbc635537f865e0a729bac52f09654d9602b86d318522f3c01c807d0e621fb48c79365185614a425d53738a5e487a9b6c0f1231e14549dd5365a31e11ec24684cf0a86324a9b1c2391e854d5607b90bc9b7b1b549aa4a7b9b7a29ec57c83f116bd4d7e0a48a18a6ab4d5455e5359a122440a9aac6d3174a0524513534d8c2a47829a0c6d322bd4cc62c084b2a65f1b4c36a8ab713ba050c511532d9446051c4fc48b382761bec36986d51aea22ca994c199264b00b4154532382761bec36986d51aea4cbc4b3530f8e2e2ee2984c6d513ce051c5654ed78df63b5c073810304514bee36986d516ae4bde5498149141942c607e90b0a5e71b4c7f352f18b9a135a976c6d307d23c542c7819aa5d74be41755191803a4642972c05301790e161c28032a0d7159c8354b1b94b62dd416a8b1aa11711b4198908aa1db43b487452e38da61bfa581c117045a2c0a80dc04b203540be02a92769dc3405c2c3902e9b8311341bb8418931b26346e082011dc14b8617d80ef201904b6094812d0be5476e20591daa5b315f429a52d5812a0d34849498d840637024c5c98d13220fe44c552cf8e2a273273cc6c71cf14b3684a92faa58f2de458d844d15d54b0633282ea916f154445b52bd81d601ea958c34d05e13b962ab84dc9c431ae42e24dc59b8a08040fe8dd49b8b37141018ee49ba3367471881ff1c4137066e881fd1b814abe01d8078a553092c3c287ae898f019c2638838a54f00ac25b52a5823e0622951d2f905d14a8621491f2a53b4c241275283806e32c2876d0ed06ad39de1178e76a4ff0cec41c527d806e01e293cc55515ed49c633c867714c602745c0526583f2494e00d925288370ddc20d525b836608fc9d593b51ea136fe046808b1b7d42c619990b08f3b097c17a879c8f3736546c7879b1b252e665cc818315e9494e01784b6a1ab08b486a8186a48f06940d68d96a083023419682f520814906196835e9ed33da47ae83c11f413da61de83bb1ed148fe097819aa47b006c043523ba452134491cc00d245f004c8235227891a49f2345c5530d15486e9be82cea42b141c2fb52118c1617ca906c127033929e69068ae307fe29e2906c3f907ea2a3a905c149263147968f28a64a41315042b8520180ba0a428ffc435075d47be0b49292a3cb1c64529449b8d9617cc2fb849b24f917f62fe874ea3ab14342f851058c46210442891050c6d471602e8ecca37b2c245bb83f115954216049810f210946be10781f90042488a8d6c0fd0ae143e603090f8a35700e408c81fd01e6468e0f58fe100f146661de911ca263042c0349130a32f02541a480e6a31f152424184cea307046411581ea84ef0bb417482770cd145f611d918ea2eb1a34335517192da0ffc493516f90421fe28b0c0f500f5409e8138204a2a31b2436381f524a6) (ReplayFast.packedGroup 6 0x41c0e2819b247e067c9ab801b1b160ecc1a38353069a0d447f68d951b32364c6c88da101fa098482553ad8b6a159c6d185bb1b1207740cd93ab80363fe29d2c0f700f54e4e1988d98a6cb03f42ba53599b3611f41af50d589ca138464f91591b350d7e1af90d4a6830bd41ad532f839a44e2991c4d71b394bee04693f2a58f364c9488d8aa55308c493cc6171b4549ce046808f1b26367c2aa92aca4db0a8483f90690002381a935c0130191496e8f09209858a327a8f0c0fd067a460627288b6a2e3148c93c51318a92150c6cf8da1012e44c2343c64f0d0d44d611e82351b4617b46c550d5a1aa327a893cd9521ab0ccc07e84e5116e36442a182b11b1e00ec850d1d100f50d7e19980fd059a0af41628d971b22363c32290a1270613843c98d9b0f5a45641af84711b1942968c381e5214a073464f50a589c613946cd8da123f6006c0178133096e148c2fb41c7a14a36348a981c7025e067c6c58237216b173c6d150a58456362c0e78f56a0b303246ce503b8c8a11f42a884d4a04311b411792a89fcf107c21f901c9ea318642ee4edf887e029c1144b3381ce424489a91e0965f1bbc22b84350e1e1a3442d4b0b875240cc02c816e960f3b7c583840107fa2d4a583ca8f08062aba0a5c67906d6052a56ed2c7166611145854adb960e2dcc2228b2e949f293c574844d1631293e224844715b529269638449088e2b72520c5d10b921b424ddca411492111452749b5935a26ec4e649ad935a26d2799cee91e653a4e310864c9b5f03cc85a4da99b520be417a8dae9b5336a417b8e929c572d7c50a8149153526364c68e2a9c9311a4236898d1c913b7e4ec89a107fe26fa76bc33121f1371e07b91811b8d390608b907c9c4f0864706c05302e9374602b86d324e5373e02d81749b8f144c9044ab195620c9a6decb3f1aeb1c645c64cf380ae4d0266dc48d0971334e00884ce935b26b44d74cc5826a07e2595c10b21712c9e1408a6095f72bec593844516c12c065958b01088a2daa65fc4210f89317e9d58f5124b632fc0d48cda987300c425c4c2582d210f46ba4abf813a05241054939812e025404984330d9e17da47bc719128e471c49c48a5957e229455f840311ed2afe1ff840111552ac600c802906d60a42468c0910126088404a88d11989241e33d8fe692073c7c0d58eb291a302544688e271c1a06ac44f49019b9e080476f48dd9b8e3742465c0dd08b922fe04b8095234122ee0ff82468f470254049843524d9189e43591271945185693d91790a7112ee017859d074b07e42fb4391806607dc217431589fe18242f8425185c610dc1318327020602da0a5c43b05160c820a0c13b0da61b541f78251062a0e9430a83ff0282052c1c884bb14f50e463698b56829705041aa83a50c2a0ffc1c8831504a204ec37d85e325f608a404c836b14ae0c043d1883f16c62cf425493ce82831bec128813b074a18541ff831507220fd42f192fb04521b4c5ab81490282052c5b181a3167a12a431388bb184e318407c82c5253a2f7245dc6fb0452015436986d5096612e4945803111b9189e0d18c35183e30fc61d80fd00ae4d0461e90d509ca302c0e68bd08c2b0c5430a85e316d11856128813b07de0c541d286270c2a22fc45d88cb0722307c2348c39068a1bec1148103264612ec4b68ed712da2ecc35f86d30df22e24254861d0c1e30ec7fe855f08c212cc3348ef303a5232e1608614917f0fbc36984bb174922ee09d84bb1b79185631383a507220c54128861511760fbc09d86fb0da622fc5d28bb31b7a2e2411484a900aa232c86d84e5120211c4613915f185124063698c6122be318a465c6bd0d86073481048bf8d7a1b0c81d8195055e078a45dcc3508e2307a313c3a507e20c542f18afe874b0c5436a83a50bc62af225dc6bd0d8640ec0ca82b503c50e9618a82510976189c36a8a9307f229f430a83a512022aec3698ab112062a8c25488bf08e2309c612861d11361c5445d8c28917f1b4c36a8ab115762a8c2548a9307f229f430a83a51202240c62f8c610c3a226c38a8c6311772afc272860f08b6429486d46278bc60c5230acc2d08e2319a25dc719097515a625593508977094430e831504a20fbc09d84bb0ad2173c0f1456987de1b0c36a856924ae29dc15a81cd181915a608480690daa0d1447b80e70c2a334a25dc6d515250c5618a82510ad2187436a87150c2226aa1d2c46908ce308218ac25102761bec36a8cf313520e444658229074a4df425d8315058230fa25dc2c117a10c561288cf30daa26a41c883a5120e03ec18a84e713a90c5636a89a90da627740a580770e620d5437d813b119608a404c8141117622fc4f184bb0e36189c720899725160c542598c3a89770d5437d82290132278c369847b0c4a39044cb928b062a02b425d8c3a9c830c04720863a920f0b0460f43a58df6094409d86d519e626a446582290da627740a589df13320e941d9905921b64e3c03b87310fda1d6c9c58907185a30242e98c290a861394267936508fa309a483c471120e303a86dcbcf08e22f5a82cc6fb0276232c79fd37d045133ce12881a90366302467983fd074933ce36a8abd120f173c30e48cba65e051c0a48990874b1b4c4e5814716bd0c1e86d885c84a309441d286d515520c1c12888cb074a45c436a8cf30da62adc56286f90d5a)))) (q (q (ReplayFast.packedGroup 6 0x1c160c58d8d258a44c484a83550316363479e8d9f0a86508c033806917d209eca2091371b264ed406c869d0cca3c042f4870525f20bac1788437065151062af80970a86508c03380e7288236443228da51ffa0d346cc8d9308da4102a20d19706a2364c6d2808d05ea399aa1fd2971b3a019c0c58d8d00d2156408592c5058a1a8c3558d8f1b4a36542a8833301f250fc3229440a87f062c6c686ab1b2a03e43518da5066615441628d8f0216019c034943f288336448cb8d93226f023489b543f831636343558d9501f21a8c6d28551058a363c49993e2a87b007c043543b903a15baa11c0f701f6508aa1cc4e1236950de1669246a86b0b346cb54318aa6152c6d294311b3d50ce3558d94a863124c9bd542f8d463692a16c2c11b1d50ae97c82f0a8530af464f542581f203d4a11cd8d0316327aa10c03109b1507e7ec8d92a83703d487454198562363a9d6c2bb1b214dae26e8d9ca6d315442a9854d1b3a368c9788d9ea5ab0aec6cb50e58666412a159c2b31b2d428e8728d948f6346146cd43598a8211fc27b42d78776097419d829b0f2a1e4c80290990012061a0c5c3591b3a062c16b8d9886b34eb41ac8da526f6007c7fc4359a14636641668d97059636541dc83590f6236221acc107058a363c8518d99059a365c86387930f5a0b2c6ca8467196e36842ab81c5010e007c26c42d7857a0d646c8418b8316369415e8d91058a0b2c6c78d9505ae156c0f08da0a1474da416b504b856e36523d8c2390662119c8258c9f01ea06bc3d8504b8472041c0ee86192596021c6d18d8f003e428c3ed904aa1471e4c26193aca0970cc423384510e064dec6d24359858a363c1668d97218e1e4c3d682cb1b2a119c19d818b1b4a0d646c9834d012a041c03492d51b4207840734359858a363c17a835885af041c1628d8f04ba0a4c03492ad1b260cd416582cd1b2a0c7ca0c82f505361e443ca90a3200a0b5c20a941b1b3a062c6d2835303b6039c82580930032232c4738d8b010e06549b5541b80d2041c9568d93058a363c1658d95066a0974166829328320a6c3c890a32536506c6d28651283b49ec6cf5369a75a15742ab85630a7e01a4083941b1b4a4ee419e82c51b1e09741498d9f011e368c6d080fd26d2366c166941905361e444008484a6d3363c12e8293020e034c16681c52832362414d904926d1506e1a9937b0aca00ac07354198766041c6c88d97077a36243d581c52479505620b81ee854708e403183c1275242648598793001e0a8a9d4c00900164ea2a08c5cd1b45503e9fe824ca81b08b411794079b120f6c6cc5405865a4d02788c1311e21415e82b807aa7ff45cc6d253fd834606ac9fdc1991b114fde19682f522d20b5a1afc5b50b760d7a9f9c75b1fb20ecc1ed83cb1b12365c0d7818ca6d74dac6c453ef8cca17da9f6cd97055a363a9f5c64f05e14fa63f987f5200a41240c4800f05394f86034810901cd4f7e27286171b414f6e20a81fb03f14f660888da101d2366c85e87310fce12129eac22f066220e29c6cd95047e01c408981a301d2090487480051b1e4aa49c682b11b214f4e6c5841503f14f2e1a8826f0cca0bac6a992b0a787023419b9098a77f44746c953bb832a4eec6d085430a8236749dec4d71b3d4eee0ca8ee51b3a153c93c511b865e0cd46ca911b1b254ede2498feaa6b30724870529fa2764a7a01ac06d17d243a403b8d8f006a099c01e80332276366a877cd9707a2362279ec0670a82023c07d8f3d1fda368c1658d95212a4b1484c8839212e43ba962c22d04564b12994c5cf247d3cf607d80670a82023c1658d95212a3cf484c8231045a08ac6d192c59b12362c903c12f039a438279ed095212e463c2da87931e7a08bc116822b1b3236246c5929907660f6c6c8942722630b146c74f3da12a019c047854101f620e479e50efa52e36748778f3d1b1943be86a93b69fdb023c1658d95212a43546c680fb0a86019c11888391fd9425619793ac9fdb43546c682cb1b2a03ec79ec7a9059a0af46cb8d9108e243ba0f0c25d065e150c03380fd01b6159c2b08da31b3e023c79e8d8d046220e484c877f1026425c7f684e11b36034c0f081a31b2e11c41264fed8a8615bc8c792c50b76034c0e68d889e7b023c2a1806721aa4edc3fa90972092426414d823b046e0ecc6c492071b153b5e86a80671b2a03f401d807b0e621fb48348ed71b220cbc12e91e1053636941d985670ac2368c6cf92e7231e08ec11b85b51b124a646c54ed7a1aa365407e803b00f61cc43f6853f224e36942b385611b46367c047918f0b6a16ec6c481c9265248fc1ed8d8b1b3208d476b4e45820e4afc64f90d500764e921afc1a11b11076e2a791311b45062e33e93bb1c8a36241658d9506be068c0ed8d97275a0ccc2a88645077a0a843ca8799200a1fdc79e818a86bf041c0698d9b08fa42547f6835f1b41425608380d31b364eec0278d8f275a40ee81d86450fea41249c14e459b4a4eec08381c501a6366c9ac8da1058a3fb46c7801b05960af43d58d951b2239141d9903b212a509a9acd3b91b4a041c0e280d326b14eee08385b5276236240e293bb01a611f46cd53bb838a066c00d8fed1b420d7c9dcc2cb1b294ede2418549231e134482593b59b4a19149d6c2bd1b21412e2da93ad2762412c6c453b18b764d5e30c8da2a097) (q (ReplayFast.packedGroup 6 0x107c6c9853f018636640978d8b08ca36742b1855d0aca368c6cf8da5046e19448b5446589f2368403f8d91056a107c6c9853f01863664032812f1b16022c06381150bf236942b38da3046e1d3c3a887710fd24124651911d082a0ecc23287010c0117e6130853f025e362c063801b019219143cc92fb0fee08dc2fc8da30906157c6cf44f9856a107c6c9853f01b6030c6cc807f1b2204bc6c580c7004e155c8aa85591b3a36946d18645046e4bea15ac12f0266508c15a441f8a7e01fc6c8812f1b16031c20f82370456368c6c685670ac615640c58da51b3a368464f864521aa1ca220fc53f00fe3644032812f1b16022c063801b0e9e1d4484c87530ee2412484b8807083e369427c855d0aaa36746d0864524d617e606d8863193e073404344f9825e362c04580c70a7e01fc6c880650e9e1dc43a98807083e369484c909701b6045400d802d1b3e13e417884151946368c2b185591b3a368432284832202134464f90a50322021a27ccd9f0a7e022c06380650ea6201c327853f005e006c27e84f908fe144425b8d9a883f14fc08a802d0aca159c2b08d9d1b46367c6518483083d030e03f8d9100ca04bc6c5808b0262031c08a802d088608d406185d70d161dc43d7853f0aca159c2b087531b3a368c6cf88071946120c20b85f909f91ebe013802101ce1a2c3b880c30bae04bc6c58235088601fc6c88131022a00bc01688050f5e367c4308d868f5f00bc0618cab0f5e36742eb812f1b16022c063823500fe36440328131004e008407388050ea6201c34587710886045401684831986361e22794151b25330e32784fc995704bc09985f290c3019432786651986364a402c8051b46153c6ce9281145120163d78d9d0a86160c6d047af8bb628a2345c0c30bae04bc6c5823500fe3644032808b018e00bc3a7868b1b461ebc2a185411b3a367c2ed84d68f5f00bc061812f1b1608d404580c700fe364403285d70e9e009c010853f01ce1a2c6d187af1b424afc89990a31b191a2e2a7937b1b39175e010802701d2508c073855b1b41030e0978d8b046a110c03f8d910262031c0108027005a36942eb80e92846039c6d085570ab215546ce8da31b3e191438180c310c2201434588750bf3193c2278d928187508c6d085591b46030c3f486008baf36940978d8b046a01fc6c880650116031c2eb9099212e17e42da85d31b3a191491784d48bf304bc6c5808b018e08d403f8d9100ca175c3a88833005e32ac6d185f90c8a136c6ce45f98e06031c345864f0bf132ae03f8d91025e362c04582350bae00bc8ce8d9d0c8a32ac1e18d96995732ac0e7819e995701fc6c88645025e362c04580c7046a388a2fcc12f1b1608d4221807f1b2204c4063802d089e364c97d85d7826204bc01785530a8e15446d18da11b3a175c7f5444f85e24e24175407f825e04cc010802700fe03a4a1180e7056b36842aa85590bf101fe6c38d9d00ce04bc6c5932507b6366411a83d11b2e04c40998be907c21b441d9808b018e32ac6d2807f1b42150c3a887df089e119c2348d951b1a0aac15a90d51b1e327c01d90f8889f08d4063802d22b6113c6c984150cc64ac203fc12f1b164c941d983db1b320f446cb8d871b3a32ac6d28067046a06440cb808b018e008401390930ab6363407384690216327c0db89c713861334264807e9957019c11a808b018e0084013802d0aa21d443a787df20f21fa48848da12236039c95f81111b1a36546558469241e0bcc8ad841505d2364a88dcda10aa208d42ac8da30e061802884c2bd193e439615b91269b0f04bc9928133032e00bc26b84df0ac617e220fc4fd082a4faa063c32b005a031c20f82a8857345f40c38da30c3236340d592470572327a20fc3870766361c6d2841f018e03045f482b71b2a0cb41988d931b32198c1ed83dd07961b446c48d97026e362ca1481af222a00eca0c50d9807644fc0c34fed805e13626c3d0e5018d107e063841f21ca369220fc0c706560454016841f0ab615942b385611b4236746d18d9f05520ecc6828d871b1216ec8be9007231d361e01680c706560aa45f4812f02660f841ed8d9921b24b12682c4e51fda327a20fc32b0042009c01680e7083e0bc46c9832d1b0d107e013832b0042039c063802d05521a6c1b7845727263652065d38907d610ca063c32b0042009c0168d91065e0cd46ca8d93018e032c84082ea8197364419a8d93067636640658429067a3694181c59f27dd03462da91851b39032e6c8832f1b2a009c19580c727c2327c19d8d99004225ac6c6911b1b420cd46c9833d1b4a0344060802f005a2fa4178866308ba41c41c38d050e16510c6d18133145236248848d9c818f364419d8d9906565114230833d1b4a15846cf85651b3a120c2b38da300420cd46c9832f1b2a0cec6cc80d10196031c08a802f0036009c20a83890852107c6c58ca30ede1dd440384fd0c9e0c0c6c7825d0e4200ec1658c9ea88b0cf46d285671b460cd46c9833b1b320344066832b022a00b4380869705e210542148d8b19461dd441a8600a2370cf46d2855b2235510e38386630da151062fd94408c0b328c30284150e021192a20c3cd033e0c6c94042719d5e2fa4138827314814ed68749418a58b0cdc6c95137856e3642382c18b1b1a3cf46cf855f012e1c146ca8109222e1a946c886451b49) (ReplayFast.packedGroup 6 0x1fc6c4823b0cc636742dd80c708cb19140ed43038326362c3318d9d00fe362408a8415085236641e0917d2292483a157d42500fe362411d86631b3a16ec0c98d8b018e00b40ed86451b4a0abc046808f1b26367c1a682bf8cca07dc17842af80fe3624063823b2086365c3318d9d0b76064c6c58135022a1fc485981a307660f046cc841306a6117416191fe83b748a491c84d48327076c0c98da51376364403f8d890466022c3318d9d018e04540108027068e175c15780e727c204340888c9f1b1a36840d585431e6a41f46d183b30f5d0abe0c98da500fe3624119808b0cc6367403180c70a7e15842b3855b0ea6367c6d18da10fee120c2dd8d05099d076e3318d9d00fe36240c98da51b2a0abc0ed83b3137636441e08d9922e6368c2dd94250466031c0458063057e1d4c41a874b0eda045430242bf80fe36244dd8d9103b60f046cc83b3055e064c6d286631b3a153c8ab8da283b7365415789bb1b22198c6ce807f1b12008401382bf0a7e150c0ed80e7257e327c4328d8c857f365415f8d99284a064c6d289bb1b2201fc6c48233011607943318d9d00c6031c08a8021004e1d4485990490b76368c7fe93790c2e18641818da10226364c3828646857f0abca1281931b4a26ec6c8807f1b1208cc04586631b3a018c063802d057e1d2c43188611002364c20a82f10c9e19946cf848309f90afe3318d9d00fe362401080270a7e150c0738da102164afc64f8e191b190abe0c98da51376364403f8d890466031c08a8353069a36646c98417055e07ba0c9c9bb1b2201fc6c482330cc6367406386450aa20afc0c98d95284a361c1e087e91b31064e15f86631b3a26ec6c8807f1b1208cc08a8341068a364c6cc84170782064c43842bf8cc636744dd8d910c8a01fc6c481150042009c66182bf01d2508c65480e71b420f042ac85551b32368c6cf91690c4d0afe3318d9d0aa226ec6c8864500fe3624119808b00c6031c3a8875320921fdc6c382bf1b2a11940648c9f0026001426a818320e50afe03f8d89137636446c383bd1b2e198c6ce85510466031c04580630ea2412432282bf2706363a6c3c6631b3a154403f8d890466031c04589bb1b22191483f4cc38cc636742a889bb1b22191403f8d890466022c06383b320fe32a63318d9d00fe362408a8021004e03a4a1180e71b4215642aa8da31952367a4ddc9bb1947509482549bb83ca328c03f8d8913760d241a783431b2636646ca886319570eec96a49bb80fe079401689ba9947198c6ce807f005a15446d2835113770aa41c3859f027121863318d9d00fe36240458233022a031c85985bb1b46018c43048638cc6367403f8d89011608cc08a80c7216616ec6d18063082e218686788058c3236323f4c345069636546c9942525f51ebe1e091731b311e7603f8d890042009c3ce4663805e198c26c479da37204446cc9117078236423b0c03d1b8e1c1e2f68d9e8d1710a46c946638d160ecc03f8d89018e0454017801b005a039406d853f0ac615742ab82a91b46367c6d08d910476023ca1183c1077a36646cb86630fe2068c26d808721ee327c0d58d8c8cc700bc331468b80fe36240638115005e3fb429f85630aba155c6d18d9f1b4208ec04794232166198e2da84da8bf306ac30d8d8c87870f0c03d44f9a2c20f0e002829a856b1d8432342af8ede1e4c13080c387820a6a03fc07f018636941a88d9106a636641a68d93055e44741dc8d97039e01fc0618da506a23644157834d1b260d1c6ca83531b3244741dc8d97076604bc6c58417284a04c4219819f0586363c18f82f50f3a475c4dd42af80fe030c6d2812f1b160d4c6cc834d1b26105c15a811503270abc3c840c387861e4403f80c31b2a0d0c6c883411b2609840c99058878704bc6c5807f018636541a28d990682364c20b82b5022a0abe3b681ee8187030c0c98d9c8187030c6c882af193e01840978d8b00fe0d3c6cc83491b26509415a80d90116031c08a85510ea2331c83c81fb078611b42338d8d239e365a1e1d42520610abe0978d8b00fe030c6c8834f1b320d246c984171b32062c6c6846d284a1e741578d8e8187509415a807f01ca04bc6c5808b005e030c6d185530786327c23284d91b391196a12864527c644c21e1c2b500ca04bc6c5808b018e426484b87512092064c6ce8645019241fc00980050766135483985b50346067a0c9c07f01ca46c4017819309bd030e9b48065284a0ad403f812f1b16022c063802f0ea241242328d99056a04bc6c5808b018e01fc072802f01863674322907f07860ecc6cb81cf230d1196072834b1b26098406480c31b390ad603f80e501b204bc6c5802f0042009c11b822b046a368c6c68d991ffa062c4b5834f1b4a327c6ca8d91018636748f0861b1b41030e2ed84de80ff0ad403f8fed1b3901fe0618da5004e008415a80e701d201fc6c8812f1b1604cc06386450aa211946c6822b0bf217ca232c0e903164afc20fd0d5116e327a061c02700420ad407380c31b3201fc6c8812f026604c40178be909f21a2c3838d9f083e2014368866308c6364c1d98197223a1e444008464883f030c20f8d988e0f198420f86d08d1713e415a80c3224236622fcc08b20fe48ec1d990a489f3030c6cc812f02661c2c2f944658c9e13f451484831b39107e38383df08c50ad603f8d91056a))) (q (ReplayFast.packedGroup 6 0x92c907808b03f64f4a064cd9d1b220d0c6c7825d03c236948f080c9193e1e4c0c587ad1b1a32dc238943486870cbc03394230a7e01fc92d8da50ac2159c6cf8da3011e120c68283430ea220e484c90490e62425c267835f07660f0c904434380fe08c411d8d8d1b12062c0c78c9f231e1fd43fb90490e7643ac1e181a30545078619783550ac2367c2b38da31a0a023ca11853f01ca078464f803b1dae43e4181c2311b190b1e11d823d280d0afe20a920e848b365404a82a5054e365c23882b9284a09146cc8331057e0ba417990ed28310afe15c940d0766509403f84150706483c3ed87df216e423401a83e11b1109166cb84710572503411f83b3284a01c403f83db07ba0f546c481e3211a41e415f8d9311a200d439887370eb61e148368daf048a362a15fc471284a490215cc1ab036e43ba157c25b27ee364a151c3b30331064e245937a831f01fc2da81378392066a09ac0611fb209946c98d8f011a0cdc01d9072818f50046c8407f8cc636740c98d8b00fe153c2a487071b4501fe0c98d8b00fe362406381150042009c09a8da3058e063c1518da5057e159c07381371b424afc89e810b1b1a365464f81ab112104de0c781351b460a8c6d282bf055e0b1c3318d9d00fe36240638115026e36341168cbd0fe250dc64f4137831e0a8c6d282bf026a368c15782c7026e36443318d9d00fe362403180c70042009c0c5906b21aa327c6ca874d05721fd43fb90490e7613e40bf90ea8573198c6ce90d5026a368c16381931b16463c38342a3831e04d46d180210326362c1518d95227a36843318d9d026e364432282af058e01fc6c480c703b608b46c6818b083d0a8e3318d9d026e364432281351b46063c15782c700fe36240638021004e076c1168d8d0316485c64f91e11b41063e16381371b2204d46d181931b1601fc6c480c7022a17b46cf808f031e0a8c6d283531b3208e488642a3831e064c6c581351b4617b46cf82c7026e36443318d9d00fe36240638645054644646cc86510696364a0c7c0e5058e04d46d1807f1b12045405f9423284a36846ca879d068e0d040c78da51b261d7440082b8858f04dc6c881351b46198c6ce82c7284650941578da11b2a03943ce8347068236946c986450c8e500c15c42c780fe362409a8da30bae04dc6c882c707660d0c6cc86631b3a04d46d18303026e36440c98d8b018e4bec9488d9286070ecc32293fe858f0d0c6cc807f1b1204d46d180c7022a008401382c70606369415f86170c323ff483e8d8d0d4a491c16681128687198c6ce807f1b1204dc6c88063018e0f0416383031b4a0afc84c90b70f260d0c26484c3078648246c74343818e04dc83f8d90860704dc6c886631b3a031c322907f0cc6367409b889d1b210b1e09b8d910cc63674163808d1b260d3444e8da4858f04dc6c8807f1b12018c06390990f260b1c6d2834d277d0b1e3318d9d018e19141504137826a368c09b83491b260d446d2808d018e0d0c6ca942500fe3624031834f1b3208e43a988070573064c6c586631b3a17b443a8d9e826f04d46d181931b1601fc6c480c7022a00b415781370572369415f82a9076642cc11c8d990e1607dc23042b9858e0af427e8c9e826f0b1c3318d9d026e44246d2413780fe362409b8181030604d46d182af0cc6367403180c7022a0afc3a79005057104de03f8d89026a368c15780c7022a00b418181370baf08b440244fd8cc643946ce4303826a368c0c982b51b1504de09b907c858f04d46d182af0326362c3318d9d00fe362403180c7005e00840138da1242e15646c680e7045a042c64f81ab0bda367c04784830e9644b4400803d007613d46cd8d8f0a22333a15ac08f0e0d0abe010802701d2508c07385591b4104d601682af1b220ad41a78135026f0ecc1544135855e364415a834f00fe362411d86631b3a16ec0c98d8b026e04d40638115005a2fa465190b3011a023c6c98d9f08523394154866707ba1b4215ac2af1b22328c6cc82c70cc6367408a807f1b120ad48be9083055e364411d85bb0326362c09a8063018e00b485993c31b260d2415f82a91b4a0f9c92e86ef0e0625d2163c2af27590ad61578d9100fe32ac6c442af858e0abc6ca86631b3a0c0c6d28645056a01fc6c4823b0b76031c08a8ca9275242ca163c4fd1b1a0abc6ca86631b3a0c0c6d2864500fe362406383bd1b2e175c07982c68baf08ec2dd81da89fb0abc6ca86631b3a0c0c6d28645056a01fc6c485d709fa32a41d983c108ba366215ac6631b3a01fc6c4811506820d146c98d9907820ad48be45d7860636941578d950326362c3318d9d00fe362408a841503e2175c1a28d99078243ec8a4917c8baf0abc6ca810d0cc636741818da50c8a01fc6c4823b0b76064c6c580c7004213f4a118da1210a367c435825903464fa227ec6631b3a0c0c6d2864500fe362411d85bb018e076a181c2af1b2a01fc6c4823b0cc636742dd81931b16031c08a83470bae0afc3f890b30606068c1d983c11b1a3664086845d03e2096215fc1931b1600b4046808f1b260afc6cf4303855e36541a385d700fe362411d86631b3a16ec06381150fe206ac92382c7858e327a157c07f1b1208ec3318d9d0b76031c08a9425055e327c0c58d8d09fa369418194370fe10c0e016808d011e364c6cf83030c0b199495844fda84a) (q (ReplayFast.packedGroup 6 0x91601e84e72749090635180c91b3a155c037818b193e038c03d8d91284a0bd412292ad1b263fc46cd803d0482200c85b879300ee05fc88e4241819236742ab84d908f609046cf8da500de0bd412292ad10fa364a1a4c22d1b190bd6071807b1b220cbca1282411b3e023c0c58c9f00c206040648d9d1fe23b946cd803d0ba641cc2fc8d88848b366411c823d1b1246946d142418192071e93d8d9c830303246ce81812862368a0c0d3691b4a03246ce80cf8b9a4b4a064c07f0192033c0e382450b6a066c9dd81a0819301fc17a8181076603246c481a10332173c0e483031b45032617a818b193e038c03d8d91065e03246d082bf284a1ca411d93df1b4505fe1d9807f034605fc9fd418185ea03246d0818b193e038ca12807b1b220cbc15f86a31b4a1ca42718d9b05421e643f183490302430c6cf868722e106060d1807f0b6a0604120434980f636440648da1057e062c64f80e3065e0a8483487310f321fdc17a942500fe01dc00392a909aa36342da81370687362411d935685eb01ec6c880c91b420afc071832f0316327ca12807f038e09142da81a103360ecc0d1926c857f1914a174245857e153c1228da2857f03246d080e300f63644197942508ca50ba122c18b193e4f7c0648da101c601ec6c8832f0316327ca1288b7285d071e6c480e300f63644197818b193e509403081c71b4a19142a884651266411c83f8839000a060c70341c781921a8c6d040c9897e038c03d8d91065e062c64f942523c2032427285431b4a071c6c98095069a039c0358d89048a225414fc0611072426487c874d0e621e4c00290eb03060a6a122c239053e36620e3c07b1b22062c64f80e323c2369425f80c900fe071c6cc8353048a0a7c6c491c30126362c11b822b1b464d646c6429f86a62fa4119822d1b16363404980e70d3a16dc37f424580f63644130808d0a86062c64f84e501c60cbca12806100fe20e484c874d0e621e4c2da90eb0536068c0c18240838f01ec6c88261011a150c0c58c9f09ca038c197942500c201fc0e3883921321d3439887930b6a43ac14d81a3078209060cd8d88838f150c0c58c9f09ca038c03d8d91065e509403f82391b12071c14d879920d21cc48b090eb000e068c0cd85b523d1071e11c8d8900f636441d983b9038d01ee07183550316327c12083511b4a09146d0807b224e367203dc2451b4209041a78d990692364c19580e501c6062c64f8fef1b3600f4273807a84e34a5c6d1424584820d246c9834f1b320d446d280e3048a367493d82711b3d091612083491b2602341a78d9906a2369419580e3284a062c64f80610aa2091414f8d9f22e21234291864f096e44d402e87511b1e438c94d429f84820d3c6cc83491b260d446d280e304e350941aa865105760ac46cb84670f350916120834f1b320d246c9832b01c6062c64f8d9b007a138c03dd4250316327c15d82b100f6365c6c7873908ce0bd483d424180da09046d090871b3e09046d0806d01c609146d18559232e364c3518da50ca2364ca1290ad283109161208da101c601fc3518da5048a0b1c118823b1b1a36240e48198848b0ccca12818b193e0184912873100fe0ac46c790e90c36363415c93fc848309046ce80e30562363c0c58c9f00760d7c39c9079284a0aeca028d931fb201b407183550316327c8cb82451dae3632120c0e3284a062c64f806100fe0ac494b8d8f1b4600ec2a282411b4a09c419982a905760ecc1638d9724f6367c047875f068641ca120c565057d063e01e841e81c750cc6d08d9507861aac0718d9d1b4209046c98095222e063c6c841c7838e365a120c2411b3e36746d0913709fa062c64f92cd220109060718097222e36446d08d9d031f1a946d2833d031d038e6ce84fd01c5063e0c58c9f28464602071c0e501c6037c0c58c9f05920b0415b8d971b1e364401d829f1b4a4e0c3cc90690fee1cc41208d8d06be368489985551b46367c43592ef031e36221afc4e527490a7e0c58c9f007601fc35185671b42368ca118cb309ca0d7c1d9829e89fb0adc6c884fd1b3a175e322853f8d4a369227ec3c30d5636821e1c18b193e0b046c7803b0592365c15b8d9128460f0c2b1855d0aca368c6cf8da5067a107c6cd848b09b6174c6c4823b2085107e2738dc68787062c64f82c11b1e00ec15b8d910592365c7f78d9b09ce4e943989069218e36641a282be8687068c0f08d8885af4ff46c642bf80de039c01584d8853f0a7c01d905684970ccc84c41cb857e07e20c5c18b1b1a072c6c4824b1b42508c16582bd058a0b346ca8d911b1e365c84a8471077a1c74a13424ba7721a8c6d281cb1b12062c6c6810b286e50fc6d18553058a363c116806300d2509484a82bd059a36446cb83bd284e0b5c3c98d9924e642620e5c24b0b6a072c6d082c50d46363c6d281cd0ba644e46ce82bd1b3640ec6c841cb8496062c6c681cb046208ac6d18d8b0bb6367479e8706849701fc9c241cba772072c6ce81cd00fe07862e9819a839750d40c58d8d1e7a367c03f81cb1b3601a40288ecd0a86019ca118be908e20734162819b1b1e17542e5904125f2364a0e5c54300ce42540c58d8d284601fc270847d039a066c2da84cf0396425c6cb909908e224720e5c0670316363403f81cb0336066486285b507663664267846d0fe6425c3c287dd2132) (ReplayFast.packedGroup 6 0x365c0d78962832b01ec074818b193e01fc1228077257e0b5a064c08f1b3e0024009800d1b12366403d80c91b1a06546c883c109861e5483490050e624d8472285b526450656009808d283d03260c58c9f001a362411c807b01d201fc0d5846d21d21cdc3c2940e802700346c48d99047201ec07480d70316327c03f83b300263644064808d011e00246c98d9f04de06546cd91c51b1e072c95f8d8d035643620e5c07f011a364c137808f1b3e01ec06b91c51b1e022c6c58009076600346c480db031615ac15b8113026a1cc43ad93610b6a46146ce917d0bda368a09ac07b01b604d20cac0c9001200041d9800d1b1208e403d80e90316327c0ca8d95022204346d08d8d09ce06ac97f8078832b03240458d8b00120ecc0068d89047201ec0c58c9f00fe065495f8d8d035611b40c390d70ec607ec3ef81ca832b062c64f84e7032a1cec40e9364832b062c1228c9e81930ecc0068d89047201ec074818b193e018441c90990e621dfc8418181019209146cd4181801a362411c807b01d2062c64f806100fe368495f81111b1a3654878846d219e362c9ed8dae819300346c482390316327c030807b01d220e439883b301b6035c06a807f17d215ac15b8d9502261d7c6cb83c907a603246c781359c8a038e7f78d9c8193099c94f4013801a36246cc823900f603a40c58c9f28020ecc0068d891b3208e403d80e901b6062c64f81ab1b1a4afc0868d95002603246cd91851b3a139414f8001001647748b040c9807a091427390f90e62002c834829a8027062c64f807b001a36240d58d8d0526366411c80e90b6a1bc443983ed1b161b3c00985cd2695004e0c58c9f00f64afc0068d8901d2367492f84e5056a0a7a006c00d01c63642006c0c903de004c3f6807b001a04446d080c90b6a062c64f84e5133e14fa071c2b70019004e03d800d021a36340888da1019203a40c58c9f00fe1cc42e98d9d09ca004c9fe90ea802701ec006810d1b1a004c6c8877f01d2062c64f83db07a20ae4a068d991b2e11a412640138e6201ec006810d1b1a04446d080c90b6a03a40c58c9f0ba6173c6ce8da309ca150c11890eb026a068c0db833b1b2e51046cc400d819207bc0ca81810e6241a43f68d9501c63644197818b019216d403d807f0b9e368c2a7800d099e0afc009811305360724151419583021cc46ca80e31b220cbc06485b50316327c2728da1057e173c0068da28303062c64f80c900f603a403f81810332068c03b90eb007a13946cd8da10bc24cc20c0cd9501c6364406485b5076642d4197818b193e01ec2a781350462363495f90d506be13e400391e90f3104d603d80e90316327c03081db057e3684272819481c7365406485b500f603a406a818b193e018403f80e303321bc41ed83d91b320cc409a8d9d03021cc401a91f10572368c6c6854f058e4afc86a81958e9a00041af4181826a36746ca80e30fae062c64f807f03320f446cb83db1b32119c19883b300f603a40308be90562363c8708da30a9e0b1c82092e708a2364c6cf87032796369209ac5d30191038e06481ef034601ec074818b193e038c39893b481c703240ca81a301c6368c6ca90c100f6036409a8d9905623f6415482af1b1d00362a787ed00f603a40c58c9f00c2134c26a84e5001a4afc1818838826b153c03d80e901b2062c64f823d0269038e03f91fa819301ec07480d50316327c03f81a10336068c0718d95019236441ed83d107c20f646cc8d970662119c39a80348193038c0648d9d00fe01ec0c58181057e04dc089418181c63654197818b193e03246ce807f0342066c9dd81a3076601ec0748729054249b427281cf20d2031495f8d970e624e346c640e38192367403f81a103364eec0d183b300f603a40c58c9f0222368427280e31b320f6c6c890eb0e6241a42eb886881c701ec03f81a10336068c1d980e90316327c15b8d910676477ca1640c980fe066c0d1807b01b6062c64f8137230a3b9408993d9277901ee03f80c91b3a060403d85631b4608c411d8d8d1b120b6c09b407b81923674071807b1b2206041208d890472366403792ad1b260cbca1282f50e621ce4834907923324d046cb82c31b1d090616d82411b4203246ce80e300f63644197818b193e01fc0d083b305ea1cc4834829b000a135c8c28d9f083e366a17ac2db048236840648d9d0316327c12287b085b706040648d9d05b6362411d941085b703240f7c5d31b3906061208da1030203246ce80e300f63644197818b193e50940f78d9b007a139c87c808f283907be0c080c91b3a038c03d8d91065e062c64f942500c2122c0f79099019236740478d9f0aba3fba0f7c0c91b3a13643c980c91b3a136c0c58c9f00c2038ca12818100f6364419780c91b3a15746cf808f0e961db407282db1b2616d417a8d9907861c04231907107661054214829b1b16003c0f743c381c601ec6c8832f284a062c64f8061030203246ce855d1b3e023c3a987e30aca369484782f301ca0b6c6c98be90d12193c2e485d125d50bd6071807b1b220cbca12818b193e01840c080c91b3a15746cf808f0ea620d42b18da30aca3694381860285b709046d0818101923674071807b1b220cbc0c58c9f284a0184046826125ea42648718833216e09146cd848b24f64dec26c8d9f1b4a039432890b105b61a24223916b1b31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca633d924c8e3b35c42be867704ae424438687130d5a1af4377834508ba35c42be86771aa6195c96c853900ae04049b847078c4212ac74288c88e0b1884324453f81f214fa2e4c5c91fb210aa347c1490b511a2e0a482048d1312cc25c80570a71176631b931d0bb11a1e7bf8dfb05ee3e3a333ca85203d198e4818d588cab022403080eb27f1192e314867f0c95191e5b08149142d18c63778f368c4f0ca418f8437256111462d884508bf3016c735441f883e36a46d645db80b616c480a81728bb30dd41cc45d7887207d442c45d19e1e3a740d58d2e8b930d3c15445b78a8615c22b2c281107a1ed42b1d3870c6d157606286cb242915668a791a08a7f408444244fd845a091a27cc1b12355130e0a18147141511b61ba8de888d31b9c4158837121511969958eca88a3016c68c84b8883f02646d48e9105f63aa2206c01d005a05ba1f0c0d904b10f765528a9f09562a821edc05b23510f6617d82f71e890f5608080ba87a7015c8d443d1a2f61c420e0c1c103310f2e2a584f48793016402a82268787018419790728693036422e43438caa4c0420c4303a1fa448421542f582ee451a16dc10105af014c05b42c7a3d6136a15fd2310ded0ae656c8ae6856b19cc9f342b380620ba4177834d06210abe28391c8855b18c406242ab83ae2caa151c4111de10a8651e8636853f19d41718437064d0a7633c828d13010a6e346870e84e31a44347426f896216ca133c37b081a05841d6424b86f6103492b4241887e088a0f7c37b081a3bda0edc43b0516476a0e5c02f003e05b20e3c09700da0d444624195812e157c073418b84ea18a4539418782924e6c2d441818daa42a20bfc43d248504d63ac814e81c70b546e040d783ca48da068c67505c619ba064c0330c620b9c06240c782d628bc00440c58a0e4732061c5350a7601fe08280b480f710e497140358cf63bca009c545047a20e2007c35301cd003607c824a801726b44da8449089a26da003c54501e214540f587750ee2201c3a184f5000e0282002c0fb23b100060058d91056e062c002800100f636540898333285d002e002800100f6036403f833d06760cd46d28d991b26002c6c5842925b63b7c176868d08c1002e0068d890016365c1de800100f60cbc6ca818b193e00146c681ab01d2445401d942c8017000419782c91b290016000807b021a36541988d99065a364c1978d91019a00346c4818b193e00146ce800b0e624ec49f9400b80f64afc0c58c9f021a36540028d9d09ca00041978d91001a362407490eb1c8a06bc9f6400580020cc46cc832d1b260cbc6c880cd001a362403d80e901b603540c58c9f00fe2fa47ec83cb07aa0f746cb8e39035e16d401a93f30e61000603d8001000a367400780010316002c03d81130026367c00281c68027152c93c400b800201ec0888da1000a002c6ce400fa57e002e2a28270800b150c2a792791b4100060028d91001e00346c4807b01b2062c64f8001034606bc6cb83cb055a1174209800986fa47fa000c00d1b1200041a48001001a0d0a000c00f000a3644000800d1b1201ec074818b193e01848398003007641f46c783b3039500060068d8900f603a406c818b193e023404580c5000200246c98d8b00ee10a4398875b2312061a002c18b193e00146c7825d00f603a406c800f018e1cc4834829b0766002c86080131b2a4fdc6c9829d001a3624061929121a208cc6c5400b800a363c12e80c70e6241a414d800f00f603a40c58c9f00c205fc0058838818f00146c7818b193e00ec0068d8900f603a406d80770356363495f824506be038c6cd4005801a36240c58c9f000a06bc1618d9680170234045800b1b26362c3b9829a800b004c6ca800f001a362403d80d90316327c0618005046608ec1168d8b1b46363495f80c70e6241a40648d9d23c236948b9870b0766118488e868a819301ec0068d89045a363495f823b1b4608cc6c580db01ae03540c58c9f00fe2fa42f580c901a21d846cd40d180ba122c019826b0bb24612064c07b001a36241168d8d257e08ec6d1818b193e139c44d8d9a818f01ec0068d89045a363495f823b1b4603a40c58c9f217a43ac6cd90d511363672002c0131b2a00346c4807b01d2036c0c58c9f00c220e484c90731dfa1cc43c980050b6a43ac14e84c926d5030e0068d8900f603a40c58c9f011a022c0628d931b161dcc82d4013801e00346c4807b01d2062c64f810d1b1a08b482d83b30026023404592c6802700346c4807b021a363411681111b4203a406d818b193e018441c90730e62000c01e90eb0fe2366c27280d0801f00346c4807b01d2062c64f8d990472003c6ca810d1b1a06ac063800d1b12062c64f807b001e36540868d8d0356366407482ab1b1e00ec445807700121cc43ad89630565003e03d80e90316327c030800d1b12366411c80c921321e4c84188390efe1cc400980db032a366c09a8d910782500427c80c3030201cc007835f01a24d8209ac0130316327c09a803b1b1e072e133807b01b20aa209ac013001a36246cc82390316327c030807b01d2032441c8731032a366c03f907327fa06bc6c68d97055a04d46c741958316327c01e81948193004c6cc800d1b1201ec06b818b193e01fc046808f000200240058d931b3e03246c78269238a366c0ca87310eb641a40618d91055a) (ReplayFast.packedGroup 6 0x40d40f18e8b105923e64a783ff11f101be037806d00d6245a48dc3bd1ecd245e7b48ec0921f01b403580691a620ef467348f580d601b43cb806f1f9649843068ed291bf06b468648b18cf20602454c62108d5008e49d80e100de01ac03488b1123624c46cf890f19b20fec47a88a91246245c22e80231286113446f8ce71d823a7c35184e51d85237e49d891b1262367c66c88f51162243c1fd88a91246245c0118943089a038422e8d9900de01b40348025002e3da41de84c91a62249c27194131ecd008e6cf890f1276246c4988cd911ea22c41fd88a91246245c1bb80e108ba3674036806b00461c3c14d867d126e0bc4314814b11be0b541a183bb07723a6a491cd9920063dc4437827b0276248c49584a90c42297431c4d9f9b3a3664070806d00d60fa41f1838308c2367c6d0c60b0e19367e036806b1b3236741f48383122e03841f18461272e23d42218797127624c436d891b00de19f4346870b126e177431489270992192442487cf201607949084d9d926222c449d8d9d124e1bc448783fb0bc622a26cec93b1b3a1bbc38a89429b3b246c264893b0dae22c4037806d00d6243c1fd88a91b3e3a8c2f283b71b39367e458893b07f622a448d83b50bca367649589230c42366e2548e329b330fbc4584d97886a46ca6cac6eb1711364e2b0870c9b2319a4337834d2545363e26087492135363604980e6931b151c858468f8d1e37e407e8de68d1f03bc0788f8c87331a3c0a483989203370c4808e4913191f667028fd10a2e3f1a2ccc7a308c1114e21b842a870b16641c24235846a114c20b87d90eda07b26c5c6d11b0f167c6c34d8984a609026c3c59d00650536077803f0299119699584651b72146476c4d57810a34f612b8112866b160c35642d986ba1c4a130c261066a0b6269bc8a51fc23392671c9a716e2278c1fe8ac48473338c119822d04723b8a671cce3045608d47434ce39cee39ca665cce31ab206a46654ce3834e06bc72a4cc59c263acc0da8ce69203392422184671202338a3f7c90b0fde47d2450c0951141109e2138cc49a0b03ac45b49ad8cae49424d3c9ad274e269a0a6c11904020532672c03901e606c403b4a3388760a2c1d84a2388164a4a502c6cf0b26165473a817e88d712ac52e846a93f314e40a8853491ab05242c384ab1cbd033621f8a31087e28ac0c38a27019a288c2c3843b13f210dc50283750dce1884395881f19ae2862274d01722de13a2066c437087e281450a80cd088a28cc4ff40cd887610fc4fc8437140a235421f80cd143e286441d8a2b1462330e31093489467110c2238a3711b31bbc305871091ab1f342c8900b03ca48446be476f810a0b3a066c43f0876330c21f8a2b087627e421b8a0506ea235446c8a15030e289c37d86fd05e60dac2be86ad143219f451886e70c4213243828849107a1ed43e7886d072616142c5858d148a09fc1418721093e28cc3b7879f26a2402c8cd81eb019a0b62661c5e5131128ce5188a2b140a110c222844713fe28dc3779377053619f45198705149e21242fb88531349330626486e70dfa20ec42188370ffa1c146ab8fd6997b409c8664a678952299a65bc04121124272659c019254d32ae38b871913092b6e23083451a7905d6017801f02e918b63168adb07fa26e2146c05d22bd0a1e143828d00652b6e3168a8a8d17220c8664187887e10ec21b8be91956178c6be8cb30bbe3e740f2860717d233bc68e814915b62c7c5a38187219a12943dd8b550ef635c411f868a95b72fa49018715269e2b6a659c5e31f3a480c3038cb2995710fc21b8f9d2406181c21d85e3195632ce9a7899899571c642f184370bbe3e740f2843f17d210ec6548d1d1afa1c5c59b89eb219a090c8134ca999524cb40a28143156d2b6e0b8845f08263ba472a8adb195327744c8814913512b6e72a92031d662b6c0d381f927563562651c7cf0839327e222841a97d31844376864307a1293e662902903f126264c48a4f13f2100c4f94a4f931210041fe8a148c87165c37d86112206190c52785f10ac2480c95d925e95b7395478f81a51d652a7e92983a4867729e45578b5307e22bd219bc33b066e3d4a542cce1063d29ce9ae85f087334c441cc4a4f8b2e190c6628d36947b4d2c505c5cf24064a024ddca4f15b526d63469102935b0ffc20089c4933f1b2436186cf2855260609881a08fbf08ac3ef464b8dc2192a27cc22b09f1070609381c08977140c25d49758db63a4a4b1c547235924ce2a493dc923b144c1ac490b8a8650e2481c67b030123460eb90b8918b19dc96c48c181d649f245dc037257922960fe9182913b19c48ba489580da465a16dc21905b5222e376934c90fb02246df4875820a4dca2dcc6d50b7121ce21c8fcc90e30e1c78a486b8ce23c2a434c5471ccd17be68b85ee90cb006c66048638daa3cc2430c6711f25216645288c09067122c24a85b2900b38247a147f589ae121c29c47e98202487a2d5c1010b551f8e11681ad04991f7e07688ba8fbb4df42f092748fb708cc95247d78fee1cec03b475180c608e43a847b1887210fc7bc47af80ae123429484b68f5b0d3433292348f2f1b1c3cb479da7923eca3b1c6210ec51e6e24584b68f3319e497947958bee085c29c4773888a1d823b1ce85202d1d861bb83c48ebf3a1466b474d89ae1d2239ac2530c39)) (q (ReplayFast.packedGroup 6 0x2e4c23782fc9d2b0dd438c93b31681365655081a31b7636b46a3837505021e3c3d987cd08320b546ca4e93924e2b82748cd3107ba3094748860b1b8d3a467488ae09d1707947454e918e322bca48fc3ef123e1b4c4de852707f610d41be90031ee22b8402c81590dde115c0ed8e8f926e216a0b6c3ef1b76249c21a837d20063dc4377845713de01641f3816d247d3a2e2c892109d0b0b544be4a3d8c2228f2740ce8f171139de06d82589ceb39d46fbcdf70a2a144c6f94df79f5614646fb4e759bf23ee428b8fac9ce705a45114e6b850211b264fc445193e4c2c3b04aa5967e0ffc5524e679cce2aa2193c43f064d399e1408a629547456479f43af881a0eba450c10301750f761ee8aa2802f005c4504d8d802e36326c5c0171b15361e00b8d86870b005c1c24a05802e2812143c017050d1c7600b871c943b005c50e4559802e15620cac0170329397e00b935a84e3005c1384e55802e421a724c017253d391600b91c4801f005c0074b33802e2cca1c8c0170721352600b8d489c73005c8424e33802e4242711c01720d521ce00b88729c33005c7664d15802e3452709c0171dfd15fe00b857e9297005c4a54e05802e39d21c4c017071110be00b842e9bdf005c956496b802e25aa6f3c0172101365e00b92229a53005c9224cd9802e492a503c017245925ce00b8ffc81cf005c0734033802e00ca4a1c0171fb9196e2be8e710132082c11f906687bb0f744a18b3f168a25cc5038cd91aea2a340a48d29167a4a1c41487bd0cb638245704d29802e35d42be86770dda222c30691031a5235c434692230cae14e26bac6d51b2d336659c84ab1aea33644de4d75967212ac0a285a9104a21049e28b4099b3178c59e8763168125ce48f8de692870f746ba89731c0a336438c8aa91286178c5c485870c1634ec5c88def15e538263058d3a99b325cc6ba83dd0daa10d42f191b30e3226145c4858719b2169c09d84111ee1336666c88249c0f0b043564cd9908210d436a91cb1726256413d8cd89c0b25cc1ee84392606379a6fdc439050a472c0e94de988ae475a6f3c0170c16454468a497387ba179c3068d3b12e5273e25589ce9b7f48fc1f34db986fa10448574a4f8c1649522cfc1f90b3e293a689c60b24223a5c2fa43dd87ba344c00b86770c1637342be8d71147a179c12b90910e261ab41b3835c9a27344c1ee42af8cee1a3428382af056a09dc3628da386960a6a689c0170cee502c3058dcd1b4a36fc38e85e687bb0f7455148d58f1a02ec08186ac9193232459c47078d1a368a1eecdb91542182c51e83dd1162344c6de43dd9b72182c51e8aa11b7a0f741ba88d50e321c1a46acb8117122e4450c86e70c42235251ec6ed1479344e00b8da51b9a344c37791e31b421a542f380e70b0624ea6e5d24f1b4136e66d28aa10c1637346de8db9050a36fc6898dc7802e1bbc68a4dbf802e373474a4db9802e373430586bd1a29344e6d68d130e0f2ce459e87071681344e38c8b8915e62e4c2c384451a2523264648b3c9b5f442c8eb4dad94a21c645314da98daa10f48e54da58d1a182c6d1cda112ee451436386ef113a4a449084d9fa3e617d26cec27b24b1263e2c286b9131e4842689c62305aa344a2e0c5c11bb5366636486cd06fe0a6c80e889c85e30bc4958834b0e1d36565c98719168534c66988a189a8f2aa438c8a8c95432a845904d1386ee10641a187d10cfa208c8818d94911b015c44643278cf602cc1934aa7802e478c9168d1295472e1438c8b3a95431c6458843dd95422a9c1ee8aa50ec62a8a698c719140d032625784b10191343600b921503ee49542838671085215643368ffd0b02341605285388f6f0b8c3db80d099b310448014cab8d1240624d8c27b02760022062c507018a4a842fa4985970a3a045c6497b802e361c8ea803292ef182c36586c50be219846d049738c1624c24b6c43924c5032600b84b7242a07dc0644965802e453a0b6c0170c22351492886ed1b96231c2c886d302da10d41be9367269600cc19192f913c1253e85b880292874d7c5c2489782aa225a49dc25720cd225e00b8896926f005c1448e750c5e362a498c5e70dda4a047ab934a9257182c5a34579841a09620abc01702ca055a1b2c017016610b41b2836d044e36342bc84ff0069249e49389d507ee2bca493c3f9080626c2491c1270335246e788819a9233138c7b64915867a3412127c67725c509260a2846a817f093c05f8248921f138c79d475f895218843af48f9813a0c0247ac83f0eed017e2a184ce80471b3c2d94017802e0fbc02f80230e32253a45ec6072695229e11188f104411e5e21f8320885b10fc05980e18cf60ca2037c0bf00f101b63108edc80d708c412340698c324e8a012c169087a00862d986cf0755005e0118ea500461c64011842d00d200840708025002e24544a7879708ba2464222806f121e138c035897b0992504c4b6406b80da01ac48d8ebe8f2f400c7b8886f04f604ec4b28977095238dc2d4442d804600849cb86ef195501a603483f90806229a034c91507ee22f2010c42d0046008468e83ff0e2e2612010c0231a8e008c47c83fd07fe22f447a85e512da248c035806d07c61c2c036806b0dde0fa436189730f2e01a4010921103f2094c39a81e30d4e4fc2491c5e512ca161c377806b00d21c344bd85fb0c32) (q (ReplayFast.packedGroup 6 0x21e43da8719141a188c51d86810eaa2a5c50883f3138d1d5643f884d10ee3b7c3aa8a8c941b2db45068a9494772bf437b88790f6a1c64311879903a61cbc51d8a970d76296a51dc87f109a21e43e788771dbe28ec3aac4c90eaa1922506c6291dbd1a064e18a9307e62832266c6290d02133432442998c521a0c14c47558cfa20ac3df899d0eaa060c71085c7088639fa773c32106523f6490d4ee38806262a76fc8790f6a21dc5228dea9dbb2e3c462857d0cee1ab49be84d705921e7276cd03d20cd2c6e5a78d75118a2c6c7314ed78cf210ec971489786fa225a28fc8e90a3d0d9621f8364916f151445b4e7d8d9617ca6dec6c91b790fce1f9931a971f15f473847b7886e1eda4c0c0c7171d0f5e1eb89808b27164c73e4da7865e4b821e1c0f50785062e33f818a96170dec5854d8381e64a722dcd3070b711e5637e87948c5700ec315493981f24f52002c231000922de1188602800f08dc003439192720e42128c67504a10cf619e88b69a932a048de46259b063522193c3271b4e434a251c4a30c4a18d2769c719151d3b361b990370ded3b2e21b89f69d53129c4df4ea58cf24b8a1b4c67b01560da2590caf30a1e05dc5904dbd8d9e36f49084ea38952129c4eb4dff8e2a37fc38c8e9799de34944618b6a8b2b1b3c2ca85931c0a0eb2354c5b31cfa3a5c24f86a907593a7e38c871519de2d0470a89cd16aa1b7c1fd85c09d370fec5df4599887a3be206ec0dd0b313a5e1bf89d504de384a710c1831c420f1274acb63250e2d62749c02f0a1d225e2088435112e3dc214ec60b24a102b621f80ad05392b7616e80e69513195c2fa4a4994922b7251dcacf15262a2451d8e4714f92bf636d8afc95032a041fa83f9152d2a0657583ff1501109e2138e9182ee0eaa469caf116d62c7c3b089cc82cb3c74530415782ca0a3c144815683e7165c0f988d282cb10f48f383b102ca384a0abc43d02ae384c1d5440387f6100c4fd4e8f88c63a2e1be8435200648d421543af86fe0eba733c4ab16a9385638c8e0f8e2a2bc257ec6dd0dbe2bf26dfc3f907f6271a539c6c514e536f630584270e21038e52c8b6f01c62c626dbca5916de0b5458c4dad87f20fec4e24dab8c160f424abd0ab02924c4a28fc41105471b544ab843d02ba147c1514d1787ea36aa53fcd1714fe36ae1fc8a9494e71b2c3058a731b41365636e86db0e322d926bccee702dd351e05585389a6318449a54ced88b61a549bb4cbd8c22481264fcd870be130960ea861c971339dc30e49a3934610041ff89c0955b1c645568cfc95a3159c5684b818b0615ec8e149a39346100c5484ab995720ffc5b04b45a0463b9a5a0c71919d9166e811859a96730dac1314b218912157c5794b1184ee19b2581d26724ca1222579c591158f0e9409485f695831b4c2c886d0957701342d94aab893e405a554c45b01cd2a8622a80e693ab05ac4ea40cb8706224c6df80ca94c7492407343d38a6a0f4c29c4a5182ae08a24fac1c90c3927be12b800e93ab05640194387870e40fa1f6c383087227bc22b923f07d926f65a683ff155526b655d83ff16c5254637784571d1d25364fa83ff141d24ae56383ff16e5249e4388f36923f2b041ff8b6c84cf0a3c13348998afa10b401a93e500ba336a441c12902dd1dce8fe85e68ecf0694581406980d22262397c0c70cb7132c45a451f8702147a1eec71507b9196639786f68b3f1434334451f84a608a414291b3205e406c78b861c89971c54265451d8cf210fc6bc44cb818e0f7638c8b4685a719dca0542bf8d1a4ac2103d2f905dd06ee1b993b2818f0f7406381bb0bca27520ddc0c707ba1c642f289bc8373369430589ac818f0f742ef877303461b4c6de80c71b7606e46a981bb168a298c7338aa90486050c1cd87bb0ef6082c04e8b810cb6127c9cc41bb8e322cf45288a8d0dba0a040a18883073506e60d180c71b761dcc1ee81b9168a2aa4590824302863a2c65e41b9818e068c6dd83dd0bbe1dcc38c8b3d16222a340b6c6dd02861a2a063cdbd07ba177c3b981fb03461b4c45882bf086a35d497191cb0b3e25444a68b4514c62e245c092711726090c0b686230b22484430580c703ca48fc69d9251017a081c5c88af309e2135c3bb87790306147c3b3880d1b6e19640dd81b90a3a132c169803901ee04f4887459f8346167c201891e8b3f177c45881fb1aea36b436984352396068c380871916722d0c04e8591125648440638d3b24a2079491f80bd1682383c27884d70a3e36dc6d88ead0c8a0aec6d542bf8ee607ec6de83dd03461b4c15f8b450b3e2a84493459f87ba1dcc5908e8b0bbe2e2453181fb0da636942c89211193e2bcc377859e857f1dcc0fd83dd03461b4c15f83fb1d262a863778da50b2228162cf9210857f0f742ef8dbd1b5a1c0438c8b3d16221b746d2892b1686494431182d509e20afc32c47739b2a281469883dd0bbe1b4c6de82851d2e37ec5508e811a8e36b435d82810f661efc3b98e95168928166ca8d3107ba22c474b86d302d210f46128da9140a46cc2d98e1503ca37ec7484e9787f60fdc5a24e9187ba177c7408aa11b7a36b464fcc9f06ee1c045a1862305aa4c3420e867d0fa224ac3e1871308861d826cace911a620f743698dfb1b7a0f7436982851b4a2a846ca81a31b7636b46a382810f1e1ee43d28e95168a) (ReplayFast.packedGroup 6 0x18061d483ab00b23fd22e3c4a91c6e335a2e2c05b0bf200bc0b745bf8b5a1b42274c4a509d116a63068dc6898715f483344678dde38243058da11b3e15842878d13005e07e220ec6ef1b410fee41e885326a238a4756415da4a21224278817702ba4cfa071c591083a12342fb401581c6005483043f3a62e16fa00ac0e3002a130c38c8ae915ca178c1fd8ae685fb119c17e40e38e32038c00a8b6f07e62d9c2f28b5d16ea1d7c5a144eb907a208431a86b50b4d038e00a85e301c50fd68ae8e9087e7178c00a42998cf202540488ab10649038e38c80e280e71044039429781ee01e20afca1d0d59057624f9266824b36f436840e382be0fd414c8b6d0c52130c5ac8b6307de057436f80150996132403980e3105a212409240e38f9e0a5c6ba80e280e71b5421d8679146636e4145836b215e46cc0b0832900e602da0afc71505320fbc26183f511620fcc1fd8a5716d6132c0af84a90b46210c2c288270c1616a42f8813b09e23dc467f82d5162d0fee46184ca87e71b7c1fa84c3053222c41f786d5002a2d5c67784eb105a21242658b5b09921c144ba867d077a17142e385850bf648442f887132532135c9488eab07f610d47b8919518490a6626183f50dbe0fcc5ac86f710f220f43e788210c02038c6ba82988c031b5421d91b305310fce1fa84c311621b7c1f980151bb613ae311883d10a618d470d849f04f61044801829707f6398c4624297904220f414c829687eb130c27583f51a2e233c53d44eb898605743008a95141e2d6427581490f76209c74a460189861b7c00a84cb0dee21e441e9347124a0a5c67785bf8c161c72275ca95141e482c5ac44c38bca00520afcb3d16c64d4c5ab415d802a05741f782a302ba0fd400a8a93151a345c46185e514f5057636f815f02ba1bdc43c883d10420b4c14c43b78daa46ca0aec15f002a094c0ae86df0dee21e441e882105324a2c1db858710ee20ac6b885fb09964d4c81a8b6c8533168426193531191057636f813b02ba1bdc43c883d0f6a4c646e48a9482bf005412986df02be0a6421e822303ca13ac2f281d30dee2c541fd887906ee328a14cc0150dbe057c27586f710f21ed42f2829889d7094c94585e5177e0a5e14b8b5882bf1b7c09d815f02ba3b3454844c396b22d8c59f8e0b169910762c88ebb09110ede5498a571d322d8a1b6c1870dfd082e67d84c31381038e58c8db701c60ddc20c841d16e6110c0f292110c1637b2039c67901b20db44cf8320802b01cc830820b00e6005438c8e15135e2ba44fd85df018e2b941bcd3530952051452e420b8e3201cc00a89131c1e440c3068cd880e71c6436f83b704161bdc43c8821139201cc509837916ba05142d48b6f09522d0a039c073076e00542ef8b5d0dbe082c5b785c105a62d42039c6df076e082c37b88790f6a005438c8acf0416272403985df16b913365a2816e87f72c5416a8a54876f0fec5a083b7002a1684306893087f70edc00a87190dbe13341fd83f2899b440c33e80c709520ed499f43fb87f64b3a1f9c6f710f220f49a984ca87731c545aa43b7802a0de438c86df16b227041fd86f710f2214c67791030cfa3ab41dac4f123f90de62ef801485332d6452a86bb15210a5e5a48eb9167509f61b586791dcd082e1fc83fb1391079e1f08d9682fb031c5c3413d814e039a00ac0150bcd049632683bd0b7d01ce1b98e50802b2bf438c80151a4a2bb47688b7513922d9c1fd86f710fe21dc42687bf10562d0c2648e210b8a171c22186b50bf64c9c32440158e32005447980731dae2ba45758ae715c213244d78afd024a127c758935110861ff427581b5035e16c40cf8e16824b2b9c57084c911e60fbc0128ee3024a212441e885326a23ae409e8ae30cfa26944624125948605f45738ae1099218a44d783ef0c9a192433e8683027a04949a887f9108613ac3bd81b5036e082a0bec099013a2e3c571413d94862b842538ae30cee15f45c788c51aea1ab49be84d715aa3e6416a8f8509ce350a092c911121a20f470d9351094609ec024827d284e400c3c88ad50e3e163409e817d03ce0de4092407391e62bf46df8ed70c521c5438c83fb139a270c47983ef1b5a132c2648073093e4d4441d87cd106e19341dc83b5209e263c2d88f71136d01ce1fd89c3099218a447983ef052e21244278073105e1ae41db85c4852f23cc1f7802507f6270c26486290c9a0ed41de8073105a17142e385850bf616cc90681592422494426b81f91d9235d47544073915620f44368eb90b0a26fc354857d1db22e3a00acafd0dee21fc4268879107a1c6400a8aeb15ce2ba49619351093e2b842648eb90c922b8c33e8edc802b2bf437b8879107a01cc265829726a2127c00a42978dee21dc41587bf10fe213438c8b41138a2d8c5b68183099218a42e386491c4217ec6a6401595fa1bdc43b882b0f7e21fc426887910a620f438a87191c364d4475c84a30092005476b8b1a802b48cc3118ed7002a295c5a588c51aea13c47428b16802b1334264864d0c92019414b867d002a3b744df4015830638842e285c70b1a08f400a860080e72bf437b88810e5a21dc41587bf10fe21343fd8879107a1c641f9849f26a22cfc4e28b6316da24b44948a9509923f5c0c18629053213346f58e210c9a13ac2e391110b1a162c14b8073047a41921f9cafd0dee)))) (q (q (ReplayFast.packedGroup 6 0x117c10385e7086a0e9c397839f087610f437e86d50b7e005431982ef1e0602ec52088dc817715f42c181af01762b5a2dfca3b11ba1a8c3558617059e3f6433586cb0d8a26ba103ca4910ca26ec3108a66810305642ef819d00421bcc21a86fd087a0e9c397816b08be10ec36a8081002a3ccc57185df14ba16b446e82070afa01fc0d78ad68103177c010816b02b20e7c36a85bf010e03542d680808b7f177c01086f3086a1bf41d3872f02d605641cf845f0daa16fc2d68ad90da223cc04a89648b7f1bcc4a389650b7d251e4a38f3295c72cac1658f07010d2b663528ad9059e0d4413982a895b31a8c46e8a4125a52b5e4cb89e313b2129c4e34023804616cc144828f02512ac600a8a75002a2f1c59b8b7f1c8e2c3a546c2031315297694b8ee51712137228fd1a90a3e12ca4f2d351278a27921dfc9c7077d01ce4dd8a4910ca1d7c03949b99eae461c244402380460eb2488c5950b6506be30d81ae83e7262c0f9487d8e322b8a2cccb2d05aa29b228fc4b90d8a20421d4c1290b6508e684d8b2b0a7900969138b028043008401286d52396354c1be900303ea404a012c6d5236600920d4cf9f03523afa0abc9111645009601086d523960ea4145851f02ae08e4147845f002a3ccc2f38169004a0eac6eb8aa306e2079452189b913d227ac4cb8f7713cd055e36a91b307521cbc01086d52396005479985df05163dd413d845f09660fd47c0864d02ae0eac09d83f510fa297433143a98042147c2cc85e700420ea40abc6c90d9e055a44fcd09113e3c82521cccb1989271e7c08f4905f237f2249caef1396297c4948b6883e7356478f8eb3250637c20abd05123fa181c0ab84930bc607ca4e0c1f50b3a14342fb446381ca118a488cb5315ea29947238b9e91df2ebc5d6867f1761237e3108649250a18da326cbaf0c9a2c92456c6c70d8a1272436c62f10230acc4e3444da036077411442b98c5e21aa039cb010572113456c8b16804300846ba80728cb72ddc38b8bc48043196c039837d0daa1e8c010889723d6178c379465b804201cc43790031ee21b5416282b1096604ec0e191951022196a309c7150c2520463c88cef1c2a2c2457a88a916091e4631a89110ff50efe6b38dfd25d20efa039c79112061e44857837f051600841b580730cf2052c19482df098220421fac3f507ee2ea23c8c6d5236600843c885e50e5e12cc05e845f15c2005443e8f3307ea37f44568f7510d922b61fa86d507521b3c364820710d921f600a8de090db3e0478688699afa1c5c52f809d16a5219657d8eed088e112456b4791851e4b7a331c3f50bbb4a244ac8bc287ef12942548b9a87eb129c2548b968763164c50883a50a12235a11cc865033904a636588bf128502064b28eee804300844e0808102520b1443641298042270475b80d90daa04a41be9003085642bc14491cb05d504a601089c126fa036408486d5025242bc14586cf0d921e42094c02102520b141d44129804227041fa85df033e042c75b937d01b2042446f86d50d9e1b241c092a310fa4b8c8d991cb0e5e005479980e3074a16cc45683a1148608e40db81ad0d3a3d1c7c38fa711de21a2010c02106fa3dc4801828f076205bc0948e1087631b541fb91cb07610fde0108f710b620df41919003051e0a2485786d5239617748ca861d252e0fda2eecf7102b21e8c1f0861912f63a3a010c0210032009c22f80d504b2198c558816e876300545214021876200841d586190d9e0e040fc85f280430ec48fc80211f3a179a1d8ca8d07560e041d88289051e00cc01085e703320eac36486cf0c0e47f424985dc951b117c1918ae1002a2a32570c6d52395008657083b107560084144828f0d9e0e0470c83a495cf370c6be4ae182b216b45588ad583f218642f94ab18bbe1b548e5801508be4834546cf33035e290e60989ca913f138c79146639ba602440498c5f0016370c44f43f7802a1d5445a41ad87ee06b427092e91bf906b679681ad1d8106de7d18ec3035a3cba0d7c663035e06dc0d68ce6835f3a1c0d78d0a947713649bd927b01ca2c42435c67110d619a2508c02f080714341d243f7880627fc1fb8a14941b143457946539d5a33dc32949fb917e0e124e3c5052399270e32f843093834b2c043804d07611e4618f83290cea50aa3aac6350f221d524d7c3230bb9263e0e185dc9233138c7a748dd91ba246427184e71f8523767e08d6709ca3efa0ffc8dd27a2138c6e28001131e07fc70f49a59a9e1464656499f89ce13947ca498f9c5e138c7184975805e12e246fc8b311bd257e1768278925b093c25b49298306107a48ccd6909c235b2486c90d1a5d24461de872d99d21cb448849138cfe20ba3aac7230eaa06b4488c95f19d51ad670986b4921b3d742728f6091e719ac336809712c9237e0e883b0919f016c6bc48c980b612e2455c0f522c91ff67c58f8909c6352a3fdc7fb0ff922060e183e890ff00bc00f816e90db46dc1d8484f9a46349c2708d208ffb1ff469c482fa67a386a3fecd3309c234d23fdc7fb09ce13947b547fb92323dca3e7c039006e00023cecd4f09c23542126c0f304991e460d7872d19d11d5646f8ce88e5b139c2718ed48c6b1e7431a93f51ac11aee12e8da726fd1ae62dd8fb68d6b27541d546a983062c12340c4a914ba4d4a326c2d514d118d69e084e11ab5) (q (ReplayFast.packedGroup 6 0x23cc470845b04ed124e2498ac90d5616c473844938d5a2cac16744658ce21a348e3816b02b2259433488f32006283428589d505ca287407386ad02160b3a0d9c1b30029116e8e3850b143a1dbc073444981ba22fc0cd8fe288370dec1f292592006418c1e04409897618cc7cb44038dde116c15383e487b70a246c384031c090f566c582a5153209e21e0c3e9037e0b3a1dac37b1d160a9c77d43b18dfa0dfc31980330da216bc82a439d918e2b0493390231c910dfe37e84af093214ec03f922086ef1bbc51e8ac115e618c41528d6486c71bbc181c9650da24bb4152894284db400c21a87a306f61b544a842638d964142103c5b114ba12720f9c40b002a06de20581b39b4a002a0a2c57d27ad03163058977149e03146f640bb8c1635144bd400b817606cc7998719004206cc05d8f3313761c54208814516aa1cbc253800a828b06cc05d80211e660054208857d2032127c00540bb916207cc0db81b3004210441f78207166e27ac5e08b0f017636a40a240bb80422c3c20889eb03662cdc1f780bb028b3c345588bc70fa21f4c3e188510ec225f41da8bb88177008420889eb146e090c53a81b308be1b5433882631746027437f83a304da051467785df24ce02ec99c89b91b6509b671683d50001098e33889eb146e090c2be850724de27e429c80bb0202067c74342078e2e06da0f9c719036f22c40db8671281607ca0dbc1b716e2297c57781b3163a0ddc5bf8b7b0c460b541a1867f16ed07ce0db8021142a06cc58e8b7f15de10444e583ef16ee07cc3e887d50f861dec3b08b690bbe3e749378b5f03ca21a40a2820883e72c745bf8aef16e2272c6e0841b05a207947ce855d16d22d4c3b087c1107a330c39741b78366008420883ef0e2a2bc436f8b1f036e1f4420d81e51f3a196446941b795e21b7c43d86f6836706cc0db86d5050906de0d9828b001210d433c836b0652014c0f98d75016e06d67808334836706cc1038e828367008420881b5040e0df421a830301ca06cc2b08567036e49441d74207886a2b820dac021082210d41be81d10daa0b2416182bb059a002409d826d002a35d4972837f25c61a9c2ef85ad14ba16c43798e4b07020e742f68263036a1c5c24941b583ca00541689291040e0ec43fd872d11ba0f041b181b487632e4c33f8b90873b18749288e7711710e064f18b0517662e340c1872c86ff35d4004837d086a21fc1d781b30a1e1dca1b1c67f161109ce93d9251233e125c94a426d886a1b5433891950d5909963918faf09ce243a131c0bb08ca2e8a103cd7d1a4a21a41048de31c9d07fe38b8b7683e70df414582e304c60d8c76541d19eae38420dbd23513ed06d65bd8449161906ce0728463097902ee5dc89eb03062c3a039c025153d01362be853d19b627e2010c0bb03660b140268021087610f421a80732136117c0eb81dd075a0e040fc8ae6836701340da86f3004210d421e843b017601cc397845f0dfa06dc2be81b303a207cc3568f0113f23374246869b09720d441478d0283e7008405d804d036a1bcc21a845f0e5e10f421d8073036e07440f9857d0dfa0b041b3836f075a27e4367838103f206542f941b3887610d437e86d5035223740f981b3051e0e7428f41f38daa0e7c1ed41b7804210d421e843b009a02ec039872f0346117c37e838d096606dc0f9801507ea3e7c6fe8d6723821ccc39b878b0f9210240ff84731f2107fe16082b71f323d247b389c718a107ce010843d086a117c21d804d017601cc37e872f096606dc0d488dd0c36185c35186ab03e60e9c0f1920303fe35f20f9c2cf1fb219ac33686cd04e6025c1d6815502c225ea0dac5e3009901ce39785e300e506ce36a83ad0d9e1b24366837f0702204445f8d91006614040418a1d059e3f647dd82a8835349ec51d80310571067682a891081771794026c04d033a02ec010843b087a1bf42be81a9213601440d7ccdb0a7106a60ce857d262e008421d804d017610f437e81a907c239dc4468539091a12e400e828f055206b650e82ce835335c430385e6809b02ec026819d0962164c24f8021086a117c37e86d50e5e177c98b857d1d621bcc0cf85951c261b441d6826d0c66381c348866104ca14e416291770016317c7cd89b313ce277c2648916833b02ec24f804d004210d422f843b087a32cc8c892530966002c2ca85df0de606a40ce8051076212da0d4c6d51c920eb20cec5df033a4ce40d4861903f212220d4ca4303e645746e1414d93a2273c4e940bb804210d421d80bb0e5e06b421e804d08be1bf41c681b521360b141658b8f075a06cc1c08e5d035e37f47a48f9103f21eac17d8ef5035205320dac72f035a117c0da81d18afa231493d88dc836b1cbc0d6845f03663e7c72e8d67036e06d40d78dfd1316186c30c820111ba3bd493d91f2836f22843c680bd0d5a237400f937a83671cbc74f83f4835f37f47cf8e5d1e5606cc54641ad90ca26ec254800a81770134010843508be10f40118911002a024c04880d51e66236c2b68dc2809b0134010843d010316c42e2400b94923ccc00589bb278a361474d8e14809b008421e8081081a21fc1d3813b086a117c21d86fd0e5e02ec84d804d03a208e459581bf010e220c30e80d9233e0ba410381ad1d3e2b5a0d6c1b7035a3e7c2708fa08177008421a872f087a0204206887f0276) (ReplayFast.packedGroup 6 0x179c30581770911009613e80250bcd0d8e15885ae84fb0d8c1bd800907520e841cf827d1b320d8a1d4c363001228cc6cc43638bce002436a85911422231c1d4815902d638141b18965113a3f6423243a98b22284400483ad199e499a14ec42b129618720e0ce9303f105fe3548bb2801322c4205800b02fe002437681c11a6105fe20885e70816002c00481c100fe06dc1d182cd05920b0c20886d502d2031c37f91950d3a05fc4cb89d913d2278c4c8809d094e3604278829c82ff4b94063817f14be28545b88aef16a62da404e84a7030616c46da417fa5ca031c09d840d047e39dc26e817f0b22182c908871303ca16c421483810e5a0ea45cc8205094e1ddc41f8cc326a22f0a206c5b114ba1cb41328477048606ac6aa89a5143d05fe1f0861905b100260bf840b001610442f382c3001236ba0bfc2c30012102c005840d02fe116e3648daa881b0b0c00481b70816002c012c60b24ce009492843a993fe27c44948a2684133f94822870e83e72f0c5db81b399824f1203fc8b100fd05961288053053d01fe03f8d7503e606cc03f8b2f07520dec21a90031ee2404c0f2813b04f605948f78d7d16821c546928aad1c3623d4104440985623cda0b2c3a9036601fc0f98f7102762cbc3304081a026309494a85ed0c12127450e86c510b60b1469e8aa080ff0ea40d9837b03e60594040840900fe00a401586330b1d01fe2f091ef0de219dc1bd86d5081a05ac0ac845b165601fc36784af26ce14ea367c0331c0a0a94367445b881a05640b5845b23de1bc433b837b0e4600c425783b11ce2476c05a82b10f8a0f92391c6f106f600cc1528adb07c910362c98722881306cc0408165075207cc33b940b262e15f433b837b0daa178c3b0840d08111d86378837b0daa1c8c9b383d28e471b5492c859b1c090bfe00c851e810305940d981f305fe47bc33b83a90bca1c8c3b0816b01020ddc5c74761836607cc8f7857d0cee0ea439181b513f213c492c819d1c0e127c33e8b41267e3492391c5e523de19dc1bd86d50dde1bfc2d782a507620ac492c46f39a06257a1d8c6d502d605641d842ff85fe179a367c6ab059d0bfe0b28677075206cc474826705fe1a061bb804d036b0dbc0da4377816a040c0da42ffa62e15f4125c6ef19da478c49d80e682cb0ddc1d481b303e6092c8f78b410e2a1c646928aad02ca3fa45aa8a61168e4d2425388451b021e9c27882ff15e636721bbc1f30366092c1bb845ba3de28f21bbc1b30daa07cc1bd83a908b616bc15881b303e60dec1d4845b049647bc92c815906ed116e0d981f304960ea436a837b02c6496437782890739092e1d481b308b61a0412543dd9f2e35948fe424b83660f741d4845b03de35f45a087150e3233bc7f48b55049227320f7c1ef054e092a340ca23027619865a087150e3233bc7f4846b16a90f7622d83a91bfe0f72318d0330dfa18c436383a503220f8c0f1861b15b518c61bd83e5070e03746c383a488b718c422d8643a8161a74881445b836618c40f9837b08b60ac477b86d50752166c5f48b0a8c63116c1d481b306f607cc36a82b10b5e23a40d983a908cd16be37786312046249a2acc5611b3d116e22d81b303e6496409d83a907ba2d0467786811a49092e230824a85eb3e5c6b282f488b706cc8ed81f306f6479c32181f303660dec92c91db0bce1bbc44086ef03860f9c22d86a30c2e1c3222dc6fd184a1c2c88343a9875235d42ac845b036607cc2d785bf856218ba2d7c3a90b5e1564147828908b606cc0f986610d9a05642df46cd889214322dfc55905820ea433081b303e6116c13d86712066067424f871516821c641ee863d16d633045bc43a98ce216fc1d4843525c50ea62ac8289051e16fc33882b907520e9c97145bf83e606cc22d85590b7e18bc330c5af0bcd18be147828906f61b5437889fb07d20f94317819701ba381232cc6712066147c2868191070e24241f186c5197e4a3c2e2c2710cd50ae625b92531c320ae21eac24b03de0f5406e82a7005e225c23045af8ab216bc1d38ae08b5f116c0d9855903e63dc42d786910b7e16b6474828f04c611842d645bf856215622d7c1b303e615641478671056216bc479866b0d8a0e1a2d7c1b30ab20a3c0f98f71056223a41448095203a16b61f1819107b515b6378837b23ce476c92c86d5083616b4351840d0de215b404b8661070a233c0298e708b5b19c42be91068b3f0b3c84d85388adb19c429c922100a646a22acc1b303e649641bd864f0ab215b40b581590b1e23dc4b2456d83661564378837b03e6479c801845b0ada106e1bd91e7083515b61538461141649722acc559036607cc92c845b0ada056422482e5a4b205640b5896506f6479c801859114222754152827905ca16562308efa8adb179c2acc1b303e649641bd91e72006116c36a826702c605540d6451f805612e482a450d92ca204401943d584ce0dec36a824b03de03741528965070906b6131896507aa1b1c563850d0a1600cc152827905ca11841f181bf0359098e13188be897b00cc2868558892f23cc04a89650b3e00ca22dc67103661bbc676868d238e1c3422d8a071c0d116e8e381f303662cbc1bd86d524b2479c13b845b02d605641b1445b8dde1a3438691c719da19c420682e92392157c0738a1d066909de92c868d19da2cbc338826702aa))) (q (ReplayFast.packedGroup 6 0x167a026c0090042002c1bd840b03b64964144828f0252141c90a886b0562480c88f40218012240c00486770daa020401040238cee1a348e3857f02bd0086026802300420dec20186ef001219dc36a80bb029612ec8f186ff074e055c0aa81610a3e287401982a50781055e3778677099a016c029853d0a76160472a414b86f600240b1824f02b23cdc15283b081770dec20186ef0cee1a348e380bb0afe09dc883892307d10136011802106f61bbc00486d524b20a24147804c817719dc34691c70afe381a026c677055e12ec1ce86330a3e362a010c0210daa02ec00440218042002433b80230daa15f48d985e50c1636f48338c25075a095c1479177009900862f38023001215f40cf86d523664c5c03f80c7055e182c6de9067091249441f08e7705b246bc8fc8d8d09e2287422e867d1ce20eb4083849f04f60084521814b105e07ca0a5c49916e1030e37e8385006614346b284910185037681986fd0339008e00486d50822008c145843b0cf6052c1b5824f232a0ebc15f86ac80470b0c00486d5004602ee33b808197d21bfa012c2091b461272011c0230822179a011ca3d0012093c1d180c70cee1044205807f028a15f40db867d0d2a1a4c7f2860b1372499c8338489093e46bc8f680210046107c0bf815d03e5008e5378a6b036629b2010c9e313ce277c66089e480130024010837d215e400c0118289004a175a010c025001202040108023087a476c1448e7311d20dec36a83dd0bcd02060128023087a002436a808106f623a48ed864306c5020636a8023087a1bfc00482a3010205a42f3910323ae183444586950d3e232c72f4081887a116c1d540259b52008e0118009004a008404086d506fa400c14480bb07b9020601184350012400c1be90af0176404c1478f7101ba220c3d181f71c0a009401082891b0e28d436a84b3232a020206ec0bb0012008c801837d215e10d480981f7004a008443783b51ee21e8c702807f0daa115413981f703ca04ec13d85b1081222b427885090bda298c11f8d7d0cb6349410287770ef220fc428928904ea2f0205dc6d5004610d48e5402581ba0024011837d215e400c1478f71086a02ec80988831ee20df421a860b184a009422c894a817700240119003051e0a243d180ba81bb00240119003051e0a241be84350f461b5435a80dd0dda4d9c65e40dd80fe0024011837d215e400c7b8886f086a0a3c0ac826d06460a242e487a30d6a361c13d80bb14e6182c1038a5d0b62031c2788509004a1164531894b1ff21e441c08a4713fe2bd45848621013a129c6ec40259d161a5438940238012009401180bd02ee3e7205ec6d500420dec7cb859724b20a2405e859b1aca0e9205ec021260a496414786f106f61b543178937054e065c230925c8047009403f80090042076c0ab8267017a008c15c82e502aa0e7c0c5827b05123dd417783a5056203720c5c39f02ae0b940aa813b00fe008c004802500420ae425981db04ce02f40d1837b0daa0e348ed83db054a0a9c1f5846105260b1c1f3818b240606f40df849b077e362c368842712ce1614688429387d60a9c15282930dfa04ec05e83b30d8e2b1c82884f109ae00cc0c585090d36441c15e856b057212cc0d1840711de13ac424865b1a4a357c325860087b70024012802123b601fc0ab802305720e7c17281db04ce02f420d86c7158e414427884d707b60f8c90181bf0be60b3c2af8a1c87b71bf4230834b06a60d140c586ad0ad6196c9a18d5e873f055c172815500fe0024012802103b6099c1cf827b051219c424b867d0d224b4425e897112a625fc4bc85330753132446f439f82ae0b940aa8009004a0084011826706f61b540d642e580fe0024012802103b6055c01182b904ce02f492c827b05120b947ba82b105de0b1431840dd9b0e037473c42ef89e2135c0c585dd1076211c32d84af1a490b96010925904ce098c1ed819105ca1b147f1902d070d0b96010903304c6496413383db03220ac437e80210b5a0f8c34887ff0cd5008e012816300460ea20abc1570bcd09f65d28bad09922e120abc009004a00840ed837b00fe1b54139839f25ca05640b582e5164200c4177815704f6062c15885b115e613c42c8859501b20f840438177124617cc30b827d0cb6244c692427d93d61d545ca418b973628ac5368bb3177610345c6809d099237920abcaf3001200940ac816b05ca1b54010837b04fa1b5c278807f23b616bc14982a702ae15ac32d8d251abe062c5e0860199722e522d7c59501b2021c68142e5918e00841ed82e4873f16440128023073d1666010837b08360fa41d386008b1f00843918b2b0d9d101e7d88d771c06101c3e591c0895f09d4786897c82af1bf40da8157220d109e5e38b7b088e2cd215cc3f51309055e568869a8047002401081db24b20a2414782b90045009601286ed001218445f48711084e4a02012c1571b4a00943058c250af605dc689449d88ba0a6a24ccb2d088a2c120abcda508ce055a232c6ef23c6287407385831aad10362cc8bbc82af00240128da500fe0ea406383f5096628cc3058dcd1b7a0eb41d5827b05120a3c7ba86fd1b0e17c427884d7081a198c41d88430f9a203c0ab851b0ad6419c70382571c6510365de8b2d14da2ecc5dd82d509923e0a1d4c591073f01cc933427d964212645794025804a) (q (ReplayFast.packedGroup 6 0x2f433380150d1a26d43388e0702c22a0415f856b094e06dc3fc8fd682531c5409480bd02aa005434686711c0e0a4c15f415584f638541b993b316f104a653b86df0e2a0a7c15f40bd8252000438c8b4c8003002438c8129152a00040aa89a7017a1c542338b72817b04a44978715017a2dca0aac129141e1c54151819d16e500060948a0f152a0b1c5b1801514fe000452c82a302aa255c5ac816d0bca2712000c129058e283c54a8a7f0e2a2dcc179809d002a0a8c50786710d1a23542f28ae9152a2d8c4e284130286060c000920d1b610b1e38c85df058d05560aa8b18858f00240948a0f152a0a8c2f189a68547058c5ac4129801204a20a5c92107fe23ea094c2a302522c1c2f282c7054604a4583814b0e32132c4908b4916960ee405e88c316a10b1e15181290bc62c1a15fc0c7168d0a8e15185e505461c54094814b001206744d542a38e320a8c38a85e30012052c0d684cb057e249405e8466857f002415f8b65126a230c5ba80bd817a036413686710d1a235423242bf895618843b192f708d502f637780bd0e1a4ddc3078aa8835b33bc0d688a916f10a8e38a8129001226ac0a586ef10b233b48f180e7143a160c05d846684f337a40d9412980120a8c36981290e32282454785e50bbe26fc5a5827902861b74529868b1aa62c4a151c1290e3228245a4800902c62a3a136c6ef0d1a471c1364277818e2e0a094c009025106763778124825304a40a58e0902521c540ce86d31a3e1c6467e8d5314c209dc9cc81430bca273213bc4a7099504a613b812908ce052a13bc719025209dc1518715163e2df41ba8e3f14c219e415f42a38e321c5458f8a1716c22df42b4931d215509de38c812902961c542338a9c82531c6409441258da6164453981248253193c0a581290cea09dc47b82a3057f1c54971836b030e132c5b58b79055f129c6608cc284ef052c094819d0dde193c47b827685471bbc13bc68d04db33b413b870c82531104094867125c504a638a82a302522c545488a5506ea0a049d98b5a8253193c0a584ab11ee09b41578129058e0afc338868d11a90b1e0a489572732295c2f18992857f33b4232899c855f27cc73589ec84db2a1c525826d14010a8e54e8a6116c206b4255939882c3312454983f914f9052e004814b002a1c546d286668297052c151871502c20052151c715002a2ce4004801502ca1a34063910315fa0a7c38c86f710f220f42b28cc314b50a7e38c8a97177e330a0b2c7191c2a34745bc816514c1052e00a8715029605866d28baa82970054338816106d6132c0a5868d0d5a0a4e2b59103036e21e40f741b7894e20f440493490a36187c763414b8012347c0a5828f0e322de466188450f7a43342f28646829700240a588790f6a06da0b0c0150ce2002422092e302c21a348818afd0e3217047504161802a19c4004844125c60a2c14781610e322c9a147cd01163d0a2e0048d1e851319c41a585c484f30a0420081430aca0e6c43c87b90dee2104734414d9d46053213bc679154d09d60498a6284e74c5c38e425181b62b420ddc43d14a1062e37783ec82cb0a040dd416184a211b20aac15502ca499a039c59102c201cc0c5426d82924e62133d31d279d094625584a702f9093e255863c84930ccc8a542398126025c2fa420988722782103cacf07fe39ec56742059a362ad20f9ce19193d07be6ca86f683b737343058d14837f18242859250836f1c6458f8a9d139a42ec50b41b38de2282c45e41ad8c8e2a720cecd1d19de058c67e418b82c2499a0bfc5670d5905ae0eb844c82d3186c3564163829240ac68386f682c3072c590415f8bf640d20aec5390a02039a0acc3072381055e7d08fa309ca35620aac25100ae0a7a0a5c6f70db64b22094c2490d5e170206ec23b1009030e1e48dd6817b1a6434b80e6817719c470e4081a5f20bc203fc07f15fe1b9c584407f8dd21bac5da40258d1a19c48e486690d8a0092026c02104ca11c431a40219aaa267c3ce400b8afe14e2004c00b086a0edc004400b80120b4c00486d50042002c0ed837b009a01fc04080bb05120a3c05e81ef00160dec20583ab0de20ac42cc40bd8cee166c28f80c28177002c378837b08161b5492c841b054a0bd2040c021001601fc026840b00120f542df856c80ff02ec03f804d0042002c0ed80090bce058404040bb80fe013400480210016076c2059259051e020633b868080ff002436a808100fe0204026802100160dec20586d5017605540b081ac817701342f34081809a0024010800b0816076c92c8289051e179c1588658809b0084005804d010202ec05e91db0562002c378837b0816282c1f440bd82d6056400485e100161bc40ed867706f6102c36a83b106fe00a42c740bb810205ac0ac8009009a1784010800b0de20dec20586d5262e0c0a040c04d0042002c20580bc809b002436a8081009a01fe1d391b2809b1794010800b0102013420590330562002406e849f051e076c03f86770afa06d41bb82c11c0e27e433e8ad109e21a6c89083e107c6480c05d933f03e62e4a05dcb71120228aa040c04d0042002c0ed80090cee0dec205925902961b1404080bb0976231c4ea40bb854a1bca040c1630b6208e2026c0210016076c004867706f6102c026815902d6058c22486cd12ca0a241528279092619dc35186650d4a) (ReplayFast.packedGroup 6 0x246c4728432813b01cc010800901be082c36989ab0dc6081c6a98251013a07d433f8d1d05020ea46dd409d80121b4c6a9820b0ce2472c9b78989013a15f4064409d8012081c1288621160e076c04e8d1d06aa02ba039c0df004201cc3778ced23c628740738583017602fa039c0090416081c0df800903ea26ac33f86e70c42092c369859100e60b547278d1d04da21520dfc0090416002410386d30b2206fc8e58a1d03b6099458341db80120abc6dd40bf8dde1b4c2c881db017e119a039c251050a19e46dd80731afe15f4102426d86ea1df2132c57d0a0e05543ca8440815b12a4056425194be22bc51f424b8c5a2c72105cabd13be0ff45b4420793ce2ddc1fe8aca83eb2b3c4f483fd16f506b64ee8b5f07fa2ada06fc1ad004224fc2f1931712ba25fc06f8097012200ac26f897112a632cc26484a71f8a380428a84730fb21aac7ca41ad835a38240fa420587f621220a9c57d02a6074a0d6c1ad0cf20dac0fa813d8dde33b48f184651666041409e41f58bc6008445a80210bca33bc00484a90cb634740c8817f0c420e3c71a41d1857212a444c8a18835b17940048021035a1bbc0638ced23c6119450e80e70132041405d85e303a22adc56788c3157907460e881f514d6230c53841f589520a0472185c716520b545db41d194d219347268bae835b002468e80210bca33bc71282810bc605fe0c8817f0b8e184a0c8d30f16d105fe5ca85c7177102b626486e7202e3b8441285fb109a02b4386415f8b0e057a0b2c4d70fea14ea0a5cf4b1e9a139442740af85020a82053c57b04a21ab2010c0a70042002442c40a7814e008400485e5003200a414880af262e02f2057c0af0122024c1298221027605940a5846b0c4623da0b2d3030dfa0bfa057c8ff07fe2492010c0090042029c38a8719135602bc3778ced23c6039c50e85830176081c31181650bbe16a46f48527134606444c4837913390596010871513561bbc8f18ced01ce160c50e80bb040e188c0538719015e0fbc0b28989019611040bf89a3032226741bc84ca8323100410582810bb226da0bfc6d3236601ca065c6ef08ae032a0b2c0210e2a26ac37781da817f1bbc70480c5140902be51c8401132500862f180090e3217940108a9315222a5c3af84ca8043132c05f87190e2a0084254857d049602ba09ecd9720cd02be0b280ae817f008438c87150dea17940538205157229545ab86210dde0a0433b857d23c618dc2658a1d107613243568837015b19f4382402180121c6405385e50966132c056813d0dde33b48f180e709ba160c12b8465004207ec51a80bc804333b437791e301ce03a40d183b308ca287404280990042099405f87830f0e1f1c83c840506c24904721413d8e3202b438a813d19de05963b18b6a82bb19c42e2413d8e2a02ba053c0a70bc600240c382990e2a26ac2d48278815f2b341ff8b78814f029c0ae85e6815b12a42538b48814f02bc21f867906d6057405682b106420ca405388950af605fc39a40ad887e02b4004829907de059409e87150e323a5c265413d887e19e466f8ced23c604f42324165887e19e466f838704da472c4b286c307d20f940b28adb03ea40220b2c58305122e020aec799015f0024057867902ba06dc33e8ea70cf221643778ced23c6130c1368d97040e002c5c784f1093e4cfa0aec009015e1c540b289aa816315fc0738de70156355a057c0090bca0fbc33c836b035a0bfc0ae81b703220ac415382a502aa19e40db836b036a189c0e380b1118a12e424780ae832315f41b5867902aa06d414986bd1aa62b6c1f1819103a2073416741d183a20a1a149c2930706224c1f48973039235c2149c57d06d619e41498adb1faa0b3a149c3870afa19e41438adb224a1b0c0e8d12f243a14e20aec67905fe33b40ae83f2835b00242f281650e2a1c640d68b5482cb09b4233415d8afe02ea057d051062a039a012c57d004a04a400a836b085a4cec33980350cca381a012c57d002a19cc094802525c6141c2c88794804b002415a8129002a104c012867302ba10e49b786c30d7e21844fb8fd905ce02bc00f8d190622141414886a5118a2a8c16740af8bce10e4339936f0d8607443608cdf02ca02bc16c86151ea10596339936f08721afc98b84b9052640e4231816482bb0b1c00a40258012104c98b8673017626d4063836706de0b2c17285e700f60094294815c856b005409482f502a7094c2f293170ce610e49b7815305460bbc35f82b5015209c217ac0150bca0b1e43682c685e302bc3c442ef8ce614e429e82290a0a2322172c53509ae18d216cc53d08a208a2169c6730a7219a48e680a9002d0b1e2838673195507c60eb81dd2515054e0f8815304450afe0ca8d92856b0c4495582e700650a8e0ad8e5285270a4c4394167a1be0c6c111406980d207d44e08e3b02ce0e244e141658512039a094c1650252005438a80c5053f00243334165801205940948155002906de2be8d2c82ab4c5c2be86730a0e055429c80ab062e09c4356416582ca04a400a868d036d0a4e173862482cb1c540b240c98b22032480c41b7a62e15f433986ad06de27e42808a1c833b19f41fd41558cf6141c8a686bf056a1a44138857f1a8d034628380d10f6e1b2c6864129801204a453c8155017a09ec43e83730e324ecc5a741559da604a638c81290e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2c21c8bbb006a29bc140831101be054c2098b09186e23348e58bc282a7115c3778de90412062c14d83ea81bf0024565802316622eec01a8a6f050217940a984f3096630ec6fd4023806a07fc5e2800915960c445dd8eb50f1e1ecc3e68a6f02fe008c5e182d501be0bba011c1ff178a05fc67686ef00122eec75a8acb082a0c44346867116221c345c8846d0abe129c0118b9c82ff07fc5e2800915960c445dd8eb50f1e1ecc3e687b9108229bc5bb8b091fb6391c1688bc3113a187c31b40358cb605fc33c8437006a110c3058cf882ff00d42218b77166211142238b0911b22f1201ac67916ee0c1c5d68035040a0dac59886ad0afa2e440048b9d159612941818a31050a2eec25982f118c2094c23b8c26806b0c1c5d680350cf20c444bf867d02fe10dc0e88a310cb6002434686930e1634ec5658bc31612379c90587b9220a2eea0e8c03512fe196c3858cd882ff19e41838bad16ee2cc417281fb050a502c1b58acb17760bc4129817f03a212cc613847718c10bc61b58bad06224c2486687b30f9a466c1688221267609ec27982f085cb0c1c5d68a3105ca0c0c59843078cf20c44369924d166200245658285062a28c201ac679006a0c1c5d686d3249a0c6c4588aca86372cc45188311062b0c543d982f521990c563e6900b03ca1644908865a860f00d451883110b420024565814906062cc46a98c6d17fe07640b8430382920c4485587b30f761f34413900b03ca3e749438bb4806b2eec21f83030cf22e4401a8b9d094e0c1c37f40358d461a9421f803527ca226436992d6862300840048d48860f1e642598c788607196c3058712840b19e4102857b1a5908164bf8de70cf210dc9718bad12fe1ab419a856b0afa2e445ce84a503fe2f148818205104a2034290809915ba0c9217ec1f709790bd60a185e513cd0bc63dc87bb1082209c934863a85df29bc16a8acb1d6a393c510878e85cb002456542d981e64632163cfbd0d723af215acf33004a26ea157c02114f50a9e4ff814915f10a8e0108a7e82c300840b08abd15fe0fc45b4429388fe145c1e58e6d014109de2d88fd2844319e43cb41db80123472046c08d237d06ee8da84d31f6219147ad41af867e154c87d87030fc106a63e7807882fb0e24219413d80ce023c2a4909881870cbca1340b181f20bec8a0824306ad016604880970a71015602a86770afa0bc4149405584d20254149801f00ba013c02c805501860a8c11081bb04521bf43d8842505620b0c1748f7503520cac1a68e07145e36940fd86170162178c152872f113e1ff409e81af036214fc6ac40b183f6179c80881a3004206bc05881db02fa1c0c7c7853f1e5105f65c5898102fa2e5413b86dd0b81076e7ac8d591f4237c448a8fa6835f06bc44f933703b61ff40af808901da14fc8c682311f490a8e04a825505460d341389234818709a49478fe701850a8e15186710c36381a152c02113310a8e149805500b225b47ba42a180423522149c26900120a42144c4d71dca3ac429a4279850209e20cec57d0cee0674356428785020dd416a89591cc220ec42287cd0f4e0bf420c427980122a0a136c05511e2328437f42658a82144c444425189c216da125c75b0fda16ec2a78cd30941082e00d897483b737d465784e31be506fe6fa8caf09ca37e20d7c06100ce35720afc5530aa23ed209ece591992138c72b40b19ac63c9c7b18fbd1f6a03cc19e40a99eba153c7b1404d810e034c55d4021801201340108905125e0ffc4bc404d8012013401085e319c50136054804d0cf20dac01089a70e2a04f40af404d815200845c6867906d60fbc6718b71035e1bbc67691e30bca092c59984dd0162365c2c18085096601320d7c02116e21c5c0afc92b178102a610585e30416076c01089ad154a02a44de82510bca06fc70581af103e1c646e3882b02be2db2128c02103b6082c05e8a35035e092e6768464815300840ed89ad0416247c26486770afa092c3778ced23c617942328023143a039c0df82730d5a02a42fd867d129a11a438c881f19ea2a52125c1db00422d02105c1db0042269a0fad29509ae136c24a85f083b700840fa8ac50042178c0ed41f5804207d41058ac500422ecc0ed8b7117762ea45c686e709921c5c5e086ef19da478c6e3846501ce17ec05482b91dc107d60108b71158a2ecc5158b8d04162ea45dd81490b0e169440f882b0f9a1b9c26490350bf61c5c5e086ef23c6335469d81f508862cb4206919a8417008456285e503b5081e30c8488840b2e445da8bad1c162e720facced0dde1a3438685fb00460fdc77041db96e20ff44f141bf96b20ffc55941af8e2a24aa0d6c57f1ce105fe33c843f0bca094c059857d054606bc5c740df8cfa223c8cd40cb975a052451840c98156044a05fc5cb234d02be0e588328043002401080df10b102760e5859280e719cc06d85010aee27e2010c0df0012008403981ad013a02bc4da81f5220619f406f800923fa13c46dd84a9267d02be01080df00e6002410389ab035a36ec2548d1d0e2e4f145d389ca813b008400480df00e606b4105809d0dde33b48f18a1d01ce160c05d81f5118636ea04ec0df001226ac010820b040e1b9c3108073035a161c68e871713964e5440f872b071e05fa039c5df0da6037c1f780730706027437784570196439c9bb83e7247e) (ReplayFast.packedGroup 6 0x1047ad8ddd01e215ac05f8f0f034600140f681bd033e066c91f8e3d076600b4013811502623bac01f80ff040209a47ae8067051a243474085e70c323d8c00382371ebe09147b2822707be1bbc7ac818b0e060d042278a1b013e197c03d42279db61c3483182590872089a146c0bf22b23c3a134c0bf1e1e07b40de8e3d1bba068c91f8eeb0402066c08a80411eb647dc26b8f63000e3d7a122c3470ac2470a0f6cddd00823d6c2b581a3000a034c69785d30b9e243405481a58bbe069428884b283c334bc01b805b0b6a15ac2478491091a122c4318f5f1eba24349b6900e816301047ad80bf1e1e4564058419781e239bc05040b180823d6c167805d1a5e02c40048ddd0346114471e81a71d3a013c7ae8543032e069601b8cd0809f122c02740b18ad6068c00280d31a5e2434167848b051a16c471e81a71d3a013e2e984da8083377407881a3000a146402784e109ce3d7469782c5010e0b2c7a0801f1eaa0bec020937b0e8a3d9483c833306b5013e6ee85190086127c2b5804f016206940f080971ebe14dc23f84ad001216840138019034623ec0b981471c790786697851901e202fc78780ff256609120d2c04f1a5e37743f581ec8163013c6978f551bba02c428c87411006205c42e804112c60bcc17b8f411eca3d4c13487ad069a0bac7af864f06b1013e6ee81a5003e013c0f08f40852704dc74e41e18a3203c41658f5500821d1c40e89631eca4dec2db8f5c834b068c002808681ff151c2a28f651c463d8a05fc1a3000a03fc69780bf1d3a069485c8e3c817f03fc69781a3017e07847b0800501a63d6c91f85b512aa0b141658f5d26fa3d047aa8ddd05f61fba0f0c0bf012603fc69781a3000a0b14595937d05963d0471e8ddd1eaa02240768203211645047ac873d12aa4ca48aa8f5d1ec602a47b280670462190205fc0ff1a5e068c00281e1017d066600280bfa47a438471e80051dd607f462392cb26fa3d046ee82cb1eaa422c7ac8199033639f405f41e181fe34bc0d18005217103fe11f81a300e206c42e88e3d024e078407f426b801205c207fc071047e03fc0548f5d036238f42e8812701e6068c0cd85b5001209dc7ad9335007a48648da418b9ea60cdc0c5409f81120ba430282f31eca027c19f909e846b135c7af4205824e09dc7ad803700e24cd427385d309ae3d847f58f5f039607ec14941ed8e7622ea0c5c417011607b411a87710bf905fe0d38e3c82a71464737899a822308bc1168f5907ae3a72087c22f21fd0016002872e8213081477540ff9e1e054c69740db8a8e15c2058d0b71175001608880b11ec2036c0bf819325a63d6c2da85d30b9a062c93d8e9d1ec6042407f81071ebe37dc32e80631eaa3774787810f0e7a1f9c4188005123a22dc196864f0e0243f47a9417f8222036c7b2826b02fd0a6e101905f217d09ae0588f610a8e03a42738d2f021203fc7aa8ddd0a323a34087411181623d844868f5d09c204447ad42099dd6481c74e41bb839a3a72088c1091eaa03fc6ee805101623d840838f0f022206ec3a3881d0a8603a42b941d18bda3d8a0ddc0b11ec2065e28885151ebe123425b411180a2043c28a8f5f091a07fa087c041058a3d02058c0b10d463d92058c10b1a5e04146ee8037021e3c3c07480b103763d8c0e89335022201e40a9c1a30ba206c42e78196822307447ae855103763d8c0888f550666042c6978061020a3774044810f1e1e03a43988153107208ac77541d183763d8c0588f5b02223d54199810b1a5e01840828ddd006e043c78785cd03a2135c7af854d0a2e41d47758153238106ee05881111eaa0ccc33e810b1a5e01840828ddd006e02240878f0f01d2154c1188cbb212e42dc0dd9335225a0746085810f01b6068c8d885d0837734bc78788c1034617440d88e3d124616d42e981bb1eb9054e399873f0e6202c47ad81111eaa0ccc0858d2f00c204146ee80370112043c78780e902a624e441c8f59045a3a7409781d10a2e08162f68f5e83a3028c05082f703f64b6c7a941538aa215347ae927b1ebd02c60e88f5d0aa204447aa8333021634bc03081051bba00dc044810f1e1e03a40588153197642dc8968ce5034617440cbc9231c79054e0878f0f0462035630b8f628163043c78780b1046208b47b185cf1d3902c60e88f5d0aa204447aa8333021634bc03081051bba00dc044810f1e1e03a406a8c4719761d2c41c90b70e7e1ea48968ce5034617440a980b11c7a172c2ea81971e8216c41358e4907423f4a0ffc4b70bf214443508e3c83a304447aa8333021634bc0828ddd006e02240878f0f01d2121c44d85d31ec617442a982312259062e6978f61121a139c0bfcfef1eb5054e7878d2f0ba206c41918e3c82730a0431b931d0f1d035e16880d681bf39dc1f08d8d238604e2065c1a702b100d600a8b7b161a111459a4023806a037c51880091596008c17a80ca8047008c598865b0012054c0dc8bac82a72ddc0048acb14de037c518831102a60e6c3dc87bb0f4a209c0bf8477048623e418089e7173a02642f18b8f15562ed20bfc0df14620c441cd87bb0ef62afc5ce86770afa33c20a9c0091d6a2eea06fc0231662037c3618dfa81bf196c0048acb00462cc421c8b77177600d4537828101be0154160820908562c2422c894b119a02ec5e140df96ee196c0118b310012)) (q (ReplayFast.packedGroup 6 0x1c407980bf0e621cdc3f68785025607ec1018ddd016e21d43c6801f0bda3d6c99a850f1ec602a423e824b099e3a742da9203253239541718437158504ae0038617048e08c47b140bf806e339471e40b1806e38f4775811903fa08ac058823f017e34bc07980371c7a3bac11581fd000e091a05fceeb006e001430b8f63017e377402588a7016d049e01b8e3d0a2214943508ddc8213042408fc61b1e1d0426044854f00ce00dc71e8007000a08c40768203231a036e1958e54817f00dc71e8007023208dc100861b1e1e1f7c058c7810eda07aa035c5b50b76015491f8e9c80b73a7408b84a080873d841658005058a014404380431eba3a0402a8f6300b6150c7a08f5501fa00142ba881b20f2501400b8f5280b71ab433b84b280ab16ec0dd40438086122c02a8051097101567b080430916135c7af80551a5e03dc01b8e3d0072001c7fd9163102d01562888515096a015c6ee40439eb63d8402186191ec6151402a8d2f03ba179a02ac00709ce4d5407b91d080873d6c7b080071e1e010c69780410469010e01b84d700863a744aa81cd0331010e7ad8f611ebe144c2a080fb006e38f4003822d0b1237746c781fb079e13f2020d35521e6099201bc055006e01047ad4037800a2344697805b1bba001c0218f610c2e3d8c01b8f5f0a9611fc28b80b100d6200a058c4f51ebd01ae85b91c0806f015401b84d70bc6177c135404380aa00144688d2f008615142a08f6325e23d7a02dc005006e23446978007188e265416b867b00b63d0401d806b1ec2186c30b85250dfe3c3c7b18f5f062e0c3c07982310a96023c7aa8f53065a44b2035c005006e0b5c4ca80550ad601ac2ef85b10e9901ae2b58005006e0b5c4ca805511a234bc0358f5b0e92010c2a2809fa5e23d8a035c05322be015202dc005006e2654623912e80ab00144688d2f1eba01547b0890d0a8603dc0218f5b0b62016c288856f01b6205a02dc0431eb603dc01b8007000a487c8538ddd091a23047af873b0a2a50ea02acf5d000a234430d86171e1e3d8c0358f5b0b62016c0e18e9d0b760154259405b806e16c402d8617025a05ba035c61b1e1e185c7b1800511a234bc07980a91eba001c271803d00f21cc43f6824b236a3a742da81270386066a021c037000e02fc9aa90f3111100de003800503f600dc6ee821904263c3c775822b00863d6c0358f6101f6091c3c190b726aa027a035c0371bba087c6239194808700dc6ee82191e1e084c775822b043e014c0fd8005008601ac0038c4701e6091c3c190b701623d04a0d8f5506321bfa058c52f188e09b2021c005008601ae0588d2e808700dc6ee82191e1e084c775822b000e07ec7b080fb048e1e0c85b821f000a311c02192af063a3d02021c071006e377410c818a806f07ec0218f5b025634bc0c48f0f006e3d840c580eb000e230408487371ec61e140354037806e3bac10a80431eb6311c2d886ff0a5a12ca01bc1891e1e04ac697803701d6010c7ad809903f6001c0f287df044a1e0c3c0843d216e420c39f88c1014214440c580070b62185c2ed90a71ec6070c2458e9d1eba047c250418b8c3a226c4864189825634bc01b80431eb6016c0fd8007041a3bac0c48e9d20ba06f430d8f6103c2062c09185112519062e2e9890c8313186c08f82331a5e03ac0308089000e3d840c5875b02fe06242a185410b6a08d47ae418b9ec234bc01b80eb000e1cf439892b9014223047af8511121a123494684d682ff08cc003875b0ed620e483692b70656112c1d9841508ba3d62095c0431eb60014058404f9eca0ccc7aa4043808603c4075812b1ec1010e002817f1d3a234402181fb000e34bc4ad8f610c363c3c1168ccd0d56013c7aa417f83f6001c0028c47024e070c8708f6311a234bc4ad8f610c363c3c11882470f0642dc4608205087a4652095c2ab1a5d048e46080eb23a501f6697800700f900463f6875b099e00440c4410981f6001c46087330e6e1cfc3c292b90fbe0422090c0fb000e459c40b40ff800a00341988f6512e63d6206dcd2f000e459a05fc0050a22146416b8ddc8163075c06940559a5e001c2978ddd0a463d7c02a8549090603ac32e8511016213548e0822d0e62131c3ad87e710ce063427b812102461ba43148683224502c669780eb006e001c3eb409f91a234ba03dc2fb02b1015689588c0800f02fc78780070c363d82027c2f305ee0bec7a980551e81001e00380bf1e1e068c0028258800f001c05f8f0f043238f403d8d2f0072013c2b5890d1eba03dc2a190a080f74324003404f800e068c9be80070ad602fc7878c471a5e013c03d8e3d05b640f433d809f06da135a04fd03d0e920b6a03dcd2f009e3d6c27380f7017e3c3c0d38e9d0ba604dc01784d714523d7c7b28513090a3a2406d404f808238f40d3804f1d39010624585f8800f01047ad80b100f603fc74e80631bba03c405f8f0f0346001462380d31a5e069c71e805b013e3d6412c857903f6086c30c8eeb0dfe3d8c08f8545000e331c7af8f53091a197c1a08309085e0bb204fd2b5001209642bc843904ee1bfc016812b0ce2027c21840ff9d3a068c0028c472252002407f86ef10e2034c13b817f1a5d03fe1f18e9d0346001405f8f0f04b2418c21c8c4700120d140698d2f0dfe069c3388e3d0af209dc8dd802d013f0c245d0407b8162) (q (ReplayFast.packedGroup 6 0x23401b8e3d022e00447af854b0462023c00387f1112203b47aa8ddd06d63c12046c5b50b760232054d32f1a5e02a4775809301e600dc71e803900223d7c021854b0462023c0038005225a0cac073855b1eca0ccc3558f54815334bc01b8d371c7902362438f5c811700dc71e81fb040621d46ee40898a2e1e82021cf6300223d7c04792971eba019c2a4804301aa3d8404f890d1bba022c1658f5501123d642778f6508ee2632044c0111ebe023c043c88512721ea2021cf630c2e001c01b8e3d1ec6010c697803901e601e439d881d0e6242dc04492971eba3d8404f8ddd00ae021c74e822d0119021e7b18089013e377402b80911ec2021c74092971eba00447af85490906001c01b8e3d008634bc01c80f300f21cc43f684d10dce1cec40e90b700ce023c0028c47011a08ac088822f1dd63d64097929912e60f7c7b2913b0c7e00cc12d871b023604748b685c2811b02440088f5f0a92019c047800510720cac07f80e71eaa159c7b2808d1ea605bc2b840438112021c30b800501a61794021409f806e38f410180a0811708ac116820881133d6c0088f5f252e3d742a480371c7a001c30b8f6101f6144c020856f1a5e205440c873f0f0a1a846ee8d8f26fa07ec0e684fd1d39021e94b8f5d00223d7c01b8e3d0b6a173c8c781891d390046008808b013d00460448ddd010e3c3c01b8e3d040602840088f5b008e001c0588511017e34bc99a81228117021c78782310112377401b8e3d01da001c26b85b50ba60a6c74e4089810e3c3c0908f63046202242928f61024214ac0088f5b000e311c07781fb011602a439893551a5e0db484d408b811604aa090c08b25e23d72077c0871e1e03ec00380ef048d022e0438f0f02423bac115808b031a02242928f610a2200447ad8097000a065419580e6832b13842a1806701f643fa090c5ed011214947b080111eb613842a180871e1e03ec28880371c7a001c7b180ef0462091c2b781fd102e048477590971a5e01ac485418d89fe02220c4d007217d02260448d2f203613040c48087006e17b4120408981123d840088f5b0312021c78780371c7a001c9aa87310ed617b44528eea8313021c78780891ec203ec0088f5b000e3d8c11880ef048e07ec2608d2f09ce048444340ef8efe02a4095877f015203bc00380111eb61e0c85b93551a5e425c7b180871e1e00dc485806b00aa092c08ac1991d3903be0088f5b09c204aa044c0871e1e49ec05840878c363d84077812b000e00447ad80891a5e4d5439d881d216e03dc03080ef010e377408a8e9d026e049c00d8eeb0116062411b818b8c323d8a0c4c54300223d6c04b800521320cac07385611eca02341998f5304a23d540b7c51125b904562a180ef01e2001c0088f5b011234bc9aa87310eb642dc07b8061000a12847b185ed032a3bac195808b04664262078c0371c7a045408b829281df00447ad800701521cc49aa8d2f0113077404440a98b6a00447ad87ed0eb6242c7ae85cd01b63d8a044c08726fa3772043c0111eb6021c2da927b1eba186c7b080f10a32242c2a184e1212e205c2b74087806e38f40438eeb0402186c0504087811200dc71e8007024e3a7408b85ed1ec608ec0438e390656135c7ae80a90b761fc407580ef026b34bc1658f54810f049c74e85ed1ec600dc71e811700223d6c0038f61010e04ae26b8f5c810f13842a184a10b761d943fb91b4802300dc71e80070f5e377400884d71eba021c7b080a101e2080c1008f0f1dd64564697890d03521cc40938e9d04960742093c12f026d021e3d78ddd0022135c04341099a5e04247a08007000a1aac2be86a31eaa3d9407a833328361ce483c909d06b6377417992fc8213018401b8e3d000e311c02e86ab0afa1a8c3538f55096e1e6c7b286ff066612347ae88f10aa2377432e861b0c2e3c3c7b1823104060b62050cf6101e200dc71e803f000a042409385b5026a3d740958f5b22b2034c0088f0f039a3d7c74e8515217e484c050412b8a8604aa09ac0f1006e38f401f80070b9a174c7b18e9d01b6045c3ae873f0eae266c050814f1eb614442d080512325049e7b080f1006e38f401f81271eba135c7af85150a823a3405041279ec200dc71e803f0a86049c7ad812b8a3213840cb41279ec2042401b8e3d000e00148ac80d31e1e073474e822d024e3d7c28a8588824f00dc71e8109000a034c0e68e9d022e45647878051007e001c24681ff09721d042d0813482133d8401b8e3d007e001c697895b1eb6042446081230e76145440e8f5f0022135c7ae80f10a8615d2084cf61000e34bc4ad8f5b01e2243493d889b1ebe3d8c95c874121063ac406dc0371c7a001c2da85d327423a72008d27b00223d84043c5230162047a008c005010e34bc00885e101a5021e06d8f5d0a860692008d2751bba036c2468f5d0a8616d40028051010e12d428880371c7a001c8ac81cd1e1e3a74350822d00221cf206dc48d0ad616d401b8e3d000a243402887dd22b2034c2f084b51bba3c3c0e685110d423a743a09083217d02fe01b8e3d0a4a049c6ee87410e861cfc04480ed21061e1406d8eeb017e25549db8e9d0b6a42fa06dc0070fbd02fe2f68f5d00ce00147b180a90462036c3a540b19eba001462380b11a5e185c7b181091bba012c05c8285098102c60588f5d0aaa00dc71e8007000a) (ReplayFast.packedGroup 6 0x4e7a016c02d0be500ce21285ed0dfe1b5432b402d8cae1b049cf4027801619dc013936f005a15f44fc402d8cee009c37f84250bee164436384230b020f4a013c677262a15f43608ecf0da61b542fb81f71c1a002c84d8429012a19dc28889f90a6a03640748103020202943568193004e193c173803308f600b4020804b00c233945fd8c0517fe301c60184e50662023c2a0810e80972f8c5eb8bdb17c22f7c047854100ce021a020c7310e721f9c83c84fb18ca221463e402d97ee2f3c6158c2d185200e41af894f09f5009e3698c3905d5002e33b8437009a240c14c836b00160ca419080ab05ba005c020400b804e19dc21b86ff12060a64026802d05ba0c34005402d86d61b0c21b82990cee0c9422980ab12e6432a013c04d086e19dc2f684ff004e1bfc21b86c306d64e242188def015616040254027809a140c27f85ed012e10dc33b802d00360e2c1c884311bde379c16e80ab065206b400d8026809b08e402684370cee35ec2f8404d81a2240c32b404b886e19dc19283291ce20b8472240478346010e00482a4808315fc35640378062007c1484027925a202a008cd29000f182c6d083530e2100160028d2f004e00447af808f006e38f400380431eb601042da80471ec6152c02584e71ec2174c74e81170476013c35587f101ea3d52025c0471ec6010401b8e3d000a34bc01c802701b6401439b807c808f01042e680268083009c26e80431eb60014697802700223d7c003855700823d82021c0371c7a00146978039004e001c0218f6101ee011c44d8f63227e036a023ceb1004d010e08480058096010c7878011006e38f4003800503ba45649be8ddd1cea14dc00480a1134205244eb85910099009e02580271eba00447af80371c7a001c7b08055231e1fdc39d80471a5e00e414b4047808e07ec0508ddd00863c3c129937c80ab011c0218f0f03f602846ee821d041e243483b8ff8808f010c7878047000a3ffc0258f6100223d7c7ae85491a5e24340218f0f00223d7c01b8e3d000e00e407b804100f23d6c39d881d0ade144428a87e91bb9009e02a85b500863c3c0238037000a04dc0e48027026604c406f40558b6a010c7878047006e38f400381fb00aa34bc01c80f1024e3bac30c861b1ec63d84486823701ee468a02ac5b500863c3c0238005038a48f40cd40479eba010c7878e9d00b6011c0088f5f1eba01543ae88011265017e2b3870b224101560088f5f1eba3a7402384830a92015401b8e3d022e019c0478007271612843ed936307663d8c7758f59058a3d04022805f09ee200c390825f25223d4a02fc005012625cc0088c470c9e4ccc2f5922b08521c2404040559d3a3d740088f5f006e38f40038d2f0072017c0358055231d01ae0218f0f0c36243202fce9d1eba010c787805b8b76062a02ac7f30fee401439d806f1e85011e74e80471ec2012e021811e808f14440088f5f00863c3c28a85131bba3d6c02b87e90b5607ec775804701ee456469740478ad600dc71e80111ebe3d742a4806700863c3c047800722b234bc486803900f205fc3984043806e38f40038005008608c40238f61013e03ec6ee804b1eb6017c288921f03f6091c3c1908300d63d7402a805a80d7011c04f8ddd00963d6c02f851100ae1e6a02fc047013e377402f806300c23a742628d2e80bf010c0238f6101f600447af854b0462023c8a58047013e37740258f5b00863d8407d80111ebe152c118800700d63a7403a805501123d9419983391eaa3d4c0bd81fb09010156023809f1bba3d7402a84c5121901560088f5f090642dc84b80471ec203ec01b8e3d000e017c02a8f251a5d022624585d3145101d60238f6101f600447af88171ff501ae01b8e3d022e012c7ad804700863d8407d80111ebe152c0038573102e420c85f84a10b6a3ac47ae404b808e027c6ee80431ec203ec0088f5f0a9608c404780070a260104697937d009613847ae81cd05963a747aa806304923d9496980db0eca20747fd404b893e03ec2b788190f0a091c0fd8d8e808f01ac025804f00223d7c0458f5b08fe00dc71e80470086152c118800700ea37740468f5d015204f40449097216e200427a84a500f2463c02a8d2e811b00447af854b006e38f40038005188e02342da85d301ba3a7203ac47f0a2e01d4350408d9fd6007c0178ca10dfe085c0fc924d0169022602780111ebe010c2a58231011e019c054874a80d7012c0088f5f01163d6c23f8043006e38f477588a50eea201c1e585110a2e12946ee84f91a5e4df42608d892035012e01b8e3d01163d6c023800700963bac08c81fd00d6053a025c08b1eb6010c11880111ebe00dc71e8007188e02dc6ee808901e603e46978f5500960c6404686fe8113001c01b8e3d00223d7c021823101163d6c05b8ddd01123a7426280b0816f145c2c440b1809e00dc71e808b1eb6011c0088f5f0086152c11885fb011e001c6978061213242dc03c91fd0be24cd42ce8fea8113013c01b8e3d01163d6c02380111ebe010c2a58231011e001c0028c47022e1d9c04487f103f637742da85bb1eba3fac017801f03f202dc39480b4815303cc07c8134811b0dac10b909a80d716f44524055808600dc03585bb00aa0452027c6ab0d46013a045c0a91d3a00dc71e8043011a42fc84187830116001c05880c109f902c602180a91d3a)))) (q (q (ReplayFast.packedGroup 6 0x34e63984e518e1031e9818e6480bb202c02e40bb8476034a03ccb5b16b2188406380ed16be00245488b3b01764ecc1b9837515ca2c54049843710f220f466186391c362d2424f8b5d23662e3c17186bf015601e205dc0c706d62d7c33c8b5904f602ec00a8129167210fc1108cdf05be127467740bb96b2031c59d836b16b62d7c0498879107a330c5a4819d0afa2d7405d8cee81db002415740c796be00245ac8a5515220abc2b2876910f2024e01081ef0bbe1c6406380210e2a1bdc0498b60818f1c6401089b50bbe031c37b86b10db62dd45b685a316b5024e0048d1d0126178c4e64093828e40aa02ac09300a9021e049808681d3024c72040e581260b62008c09300210386049875081bf024c1e140dd812624e2006c0930019004e049801281b7024c89640d981263bf206ac0931969034e04987f081a3024c39240c581261c7a060c0930ea502fe049874e816f024c3a540b181261c9a057c0930e4102a65b98e6716c1029636985e68147013c25482ae814345e4085943c813f272c38b800713d5024e04f8719013e1c54049409f927a001c38b89868127001c4a2408f8cee432a027c2a3009e2b12046c14b109e139c48c408b8cea4bca044c0f5065e4034061406597fa1bfa02ec4b30972015c070405580ca49fa01fc6fd25e6061c0c08e77007e02bc26f403f807e1864928403f807e0c1402a86650dfa05a201fc03f06d6022c18f403f80860154179917706260c2c45982c30c361a3c397864f0c6a06fc02e85b1091a12dc72d8511007e028c3a0873d216e4304158800504c23dec69f835f1ef9015637e92f31cee10dc0c081870112186c30c88b3008602342c8800715aa122402a9251005e049c8c2850f05860ac41f1872f056a055a046c6fd25e60f8421b800708c1022637e92f307c239dc21b8089040d022e37e92f320dd02266c691af021a2a12040d00b03fa433203fce1b159d01f641e84eb136218f203cc8bf02b901be33b814480d7008419d40538042199a027c0210bdd00b636d802c806b008414f4011807644b2003c00700221a8c8334007809e182c6d086c70be210740089067006a001c4988da51ae2235a027c60b0e2636843639211000e004403593a306ba0d3c195841d256a17949489103253217c426b86c50012419c063806f04521bf421f866b002a008c6b8917109e215ac6a082b9006e013c03e841f00fe014c03180ed07b201e47ca407f9e320f646ea407d94ca32e4536406f9b421b1c90886bd20ce085c8ca406b8022182c389841d1b421b1c90892910be21b14833806b03f200bc037860b0d8e17c48338035279a337a037c6fd0cd635c46a0406b8c160044389841d1b421b1c90892910d921164210829c806b182c2aa855b1b95001e30587070022182c6b880350022419c0358da10ab6001c689406ba0ce182c36385f1001201ac6a040078022182c003827480d7072c2f28174806b004483380350d8e1af49088215232900d600890671b42156c003860b04ea00448338da10ab6182c6d28d711a2500466e6860b006a01ac12a820d242217d43638007057e0042035c60b006a04b4035806f07a21b1c56a406f806a00240ea81b902e101ae30580351a7601ac0bb848904d500d66e6860b006a1bbc69d806b00de00446de81b30bce16440928ac115aa0314811406f806a1a4c20e406b91b210743058d3b1b9a094c2ac89ee806b369400a860b0012008c01a806b2206368403e86c70d7a17c4908865709ae0d2495a845d01ca0d3c03f825900de010c20981fb042200140af91b3232a191457b88d70d1e3ecc6fa8fa907ea054a035c06b006901f60048da5002a182c8818da10d8e1af42f892110cae135c94c929106924ad422e80e500fe104c03e407f8cae09cc12981c080fb09640378043050a0b1c3438a6a80d700246d280151b9a182c349835319b227bc22e8043082606e4544842119522ff481240358012369400a8dcd0c161c4438991d700d61b1c35e867d0d261a542f892111b1a38e469484f10cae135c0f28257020e040467081f90086104c017850f2366110418f80cd018e09ec72d8035105e2b140a189e280f308ec2a785bb12de17fa03acca9025223f2035c10d0c161c4438986c7068e17c42b0806a80df083c0f3406b9b9a182c6c6800f1bda4842000c5110001016e021802480b34ebc4d440558b2217cc9338a2f1a55014e7008e030c8a377a027cf6f1f9e19147e44035802a2b3c01a885f16690136010801480970a9c541404183be18d2016c6e10dce2ee2013ca4d14ea111c52f400b804e00b400540338dfe1b0c215402d8cee141c131855d055a19b417e869104e215fc682400b805a002c33b857d0a7214d402b80331e7227e49b886c11d9d00ce33b802d0afa14e429a805700b200cc25c820b0062182c0f940338cee01040dc402d804e19dc020809709fe140c32b85ed009600b400e803302f9012e32b80970cee1b242198033943a017c865402d8cee009c02086570bda00b437d86c3086100b66b286770082195c2f4850309fe025c27886d106e20e0c1c48607005a09bc2588053171d00b600a807f004619dc2be860b143a1ab433e8d250c52194c42a884b1046192413e85870321009e013850709fe19dc019802d0bd2012c90884ff0a0e19dc87e90ca8097025450e40418daa) (q (ReplayFast.packedGroup 6 0xaba04acee518e10156009802f0da615f4259872f0af61b540b08c6f09c61374638402f97ca00bc0098055179a1b4c2be84b317ba3b945ef85bb012a006c5ec4055805e004c2b586d303d212fc397857d0bc612cc0218bdd17b20ae48bf8093281213b2017cbe500261b4c01780550bce16d42e9809597be153c033801917ae1b4c2be861b09662f3c5ee823108fa1a8c5f3800d212e135415d80ec80ab073c017cbd90086008400c86fb0da61b540e181c91796436c027802f2532088c020c1291c5500be2f18042802700bc02085b500262f3402a8bd9008605040e18bca80ab004c020802f179a174c5ef8be300aa2f74048c4e10e5d0156009802f179a073c5f18be50a8a01dc36984b30416187428890c50ae6215c5ed881317a608f402a4013808200bc00c86f90d5a1b4c030938f0122026402180b50e5e139427380950966082c0c9851101a6323c63190c50a8a31ec0098572816b174c646872f1932153c0218c730032319c9c786d309c6321430e820b10ae43148a98c4f18fe0ecc06a879301860b0c61f409980321be4356802f008202442da80990ba6073c0e1872f01a6050460340998e5e006437c86ad005e010404885b50d7a1b0427284e7012a064c4c78c03039e050406940958ba60232048cc1903d21cbc0c984e71829004e40983310025010601780190df21ab436992d300822f344fa85e680831cbc36985e70c3a072460c84e5182d00be00c86f90d5a1b4c397802f25a6010404a809101a50256020802f0da62f64048c5e703be1872020c0190e5e1be4356802f25a6010404686d501222f9404a8bde8123006437c86ad25a61cbc36a809109ca326404ac5bb02c10246021802100321b4c37c8c8f18c608ec652861d04ae31341a882a9038e00c4344408d990232142728bdc8083006437c86ad005e4b4c39786d30daa127c2f3861d01460102017c17903d249ec0468091005e08ec64c8be5031e3252048c01918ce2f5c0c78c64805f1be400c817903d249ec356808d26f611ec00f802f006216d4397806301222f8c5f28be100ee144c04a832b065e2f4c15d82a9012f00845ec40958a8a030440384f481231b4c36a84e71932324c2a58091189e03640d181a702e6301a048c2bb06a20aa40108c72811b006437c86ad02f207a49bd801f005e00c40c985b5190a2f746308c870a8a08ec04680d918960aec1a882a9004231ba046c6d30daa068c0d38173180101de00c938f01fa2f5a039c231049901c68a18c3e809b19941f5403ba8422522015c6d30bce185c0f440298032318c63d8c2921162fba00ec6d3039e174c2f3401b8da61b5402782af095601aa00cc6a5056e0b2c00c80ff0d7e1be400d801d0cd2135c076831101f5007600c804d05922f6200dc01901fe1be4011801b051203b200dc0190da612cc15c8bdc803303fc0fa86ab0582006c61e82b7189a097436a82c918e2011c010803b00321cbc07f86d30df23234a0b80f70966082c03b85110e621ccc0ac875b0f162fbc8268dd118061a240d08e2702ea084c60b8c29183a0ef4878401b856e0b2416080190e5e03fc36986f90daa139427186ab187e32146398c4f005600ec259820b0042011c2888159003a374434481a118320ef400d81d504a6013c60381290095006e60c80710da61b5461681e3196207ec0ba401985821aac16582c9056e03ec1798019003a00a401581030e5e1b540108073159202d40a8801b011a024430e804f039204a43c882788123186478b407380561cbc07f86d30daa1cd42fd82af009e05842c384a9278e0a82015c0ff014900a608180ff0da61be426b8cf30a6a02e4450801f233a1cd42f3401d8e5e03fc36986f917e200745f684b302ca14e45f7848d09ca12e40288bc8803b1cbc27382cb1791006601482f30d5600ac04c86f90daa0b2415b82cb003214f400e8be317b22f7428c806a803b1cbc07f86bf0df2505c26b92d30cd23abc5d040198682026400c80ff0da61be4259851102ca14e45ef8c3d18e2313424680eb0042011c02190e9119212e4398873318060074834873f0d420bac7ef90c7185201cc4b58c7a80570d0404c872f01fe1b4c37c84bf005603ac27184e50d56321461f82b70966179c29c81a321d2123439884b920d2007496080ee80570264355872f0da61be416482cb17b22f8c2708bdd096614e424688c9179602440a0402981fe1be404c86d3005612cc0b28029012a1cbc07f86d502c2024626483108057026407f86f9021e00ac0b28091005100ae07f86bf0da61be415c802b0052135c337804d012b025417c82c918a902561648c368123043c39784e327220be41658bd480571cbc27182f301fe1bec36982b9017a024417c802b17a1024607f86fb0da62f54015c16b0bcd00a661e82f918b1006636986d50052025400c802b012212e41b58291012e04440878bec82231b4c37c82ff0e5e0ae4003871512d212944b0410f98760be462b409786d61b4c37c80950d7e025c337872f01fe23ac47688e71186238a077cc4f01de4e0c64d410d8e2a00d2085c16313b504261dd8aee8203040460841078daa28fc4fe8a5e82032f640d58c2281ff0b2c2f1804301f70b2436986f917b21aac639872f09ce13946378c71096649ec679853881e3153432a40ef989e326c3228c8c81db2f4c5ef864517cd) (ReplayFast.packedGroup 6 0x6400083332702314a000c2fb196e00047124013801e006437c86ac8023000c00c804326fa30dc62e80050d762faa007c00f059a000a007c011001e001c086400f8022010c00181d70022010c00e82530daa1b4c37d82af0036000c042872f013208a40e680170c3a156c00f800f0025007e3699374802f000c0088043039a007412986fb04521b5436982af00360214027872f0132008435f86f90ace185c4b9801301ce005c2598dd106a200cc0f882d3181a2b7c0838b0d15060a1c577401d8022010c00180831ff21b4c00886d500420074715804b0daa00443698043055e0fc4027872f0d7a178c0b0871715a602b4011401d8da6000c00880430daa0064041801d097211ec1058dcf22be0084157804f0e5e02645fd8bf7180603e4238806715de2a6c50a83730bc607341cc816117ea0a0c13f81850fc61e14068401d8daa004436980190086000c04280830e5e0264630801d184e11c471588d1180100767fc800280371bec36986f90daa0bfc0638cb30b71004e010801918c2309c60a8c7908e20422008c6a300060044638937b252e007c7fc861c80230064001872f18ba31cc07e86d30df2019c2a184e118de12cc8ac80510972144430e8c23091a15cc29c881309de037463640038022000c0098bdf0e5e006c5ee84e10c2e2f8a00dc01100061b4c105801b179a173c87081a1039e025a00dc6d30966004400c8bd70df2006c29780571ba21ab45f184b900ee0074014832f065a2f4c5ea82bb012e3f62014cbd117c2150400c8bd700061afc37c802900562f54337940500be41e40708bda8057002c15940298006006437d86f906d2005c190401d8da6015c25c80190df212cc29786ad05fe082c00186d5058600dc1588bd9015602cc1868bd3008e25cc6e78bd517b6329c5e5401b80221b4c2598019011e2f2436984b30a2200645eb86fb0df21a8c29c848d101601745e88cb7065e0cb45e9804d17a9004600880138006185c00180190df2033c35640118e5e000c008801d0e5e1b4c259801280231cbc00180110036007627384e30c2e323200dc72f0027000c30b808c8023000c008861700321be435686d305fe1cbc00186191852004c645848d1ba22324405811317de300c0388973040600a2009cc8d00321be463180f50da6144427885411ff61a2440a847b100213d2008c6d304161be417f80610e5e000c00c84e50afa18640478c2d00221a24649803108f6152400d8c3f0026068c0d590e11831006e0188c2d0032319c00186d524020324043897318fd004e616801918ce4e3c28880610006506c04387310e7231fc3f3907912e60d4c27b94050192193c1758c5a802330b400c8c6700061b4c2468dd11192202c5f88113180e30fc4b981b1040618ac63f40038da6000c009857d0965000e00980030c36006c397802f00321b4c36a803909c615ec0158c291842007407a86a3181230c411d83330aa60b0c60f80110346069c26c8d1917ed00ae39784e30da615f41fa803b0af6186c36a86a3005600f40d181b1058602f40fd853f0082007426c8d1917e9010637d8c1702ce31ea01ec2310e5e1b4c1fa84e307de018436a803d1922305c1998553039e039402c814d021500ae351872f09c61b4c2be83f5007608c4079858300c205e40d5803d192200ac199855303b200440728c03187a07ec101847517dd00f601e80410aa6152c93d8c96808308c406f804106660aec6294041846203cc06d403b846203cc030801918c61a8c00e8c6b181e154c0d5803b017e1e1438c8072807700649c082bb188900e601c803b0a9649ec641403b8c36309c01c803b0d46322201dc01d182a06ac118801918c203d41998011058630ea01cc61b184e08c400c8c6101ea018464086a30a9e322400683332106030441a8039182a00ac2dd81ab03b23d0c6004039984e08c437d86d30daa073c2f385b50c061c0c63c90df079a059c03a8c0080371cbc001802f00261b4c00d8c1b003a0254647401b8c3630bc0d5822d003231a43518c9d066603d4397801b190e00f427180db191e153493d8c948037006463483330da612cc291852f192a03c45f940038036000c01780130da61cbc2be857b096631bc27190f518e1006e3698013005e000c00d803b0966186c00c8c61190e010c613823108e200e40e18c0080731b54027804700421b4c01c90dd03f6010201dc01300360064360803b18c2148c2f8403b8006010c0e18013005e000c00d80211ba615fc01d80390f9e14bc600403b8656011c23988aa8037026439740038e5e000c04c8055002607a40178003007a006c00c8c1118ba08ec3518c770666154c01d861b020100ee00c8c5d01ea036a001c05503d200bc00c86fb0da61be40018c1118ba31bc679848b0966202c5f588c90a2230dc03282fb0195000e009802f00aa07a400d85570b6a006403d8c6101ea011c0108c1504763294625803b19120ccc2a980bb0006036a03dc01300aa3fc40f4401b8e5e00643698c6918ea011c00d85110132321c679848b10162fcc03d8c4081331b5436980a2803731d436984b300350156017801300aa3b9404c8c8e8037006c64340998da61cbc04ac4e30afa12cc6434055812a304401780130da6015404c872f09c615f42598c14812b004c02a85bb012a02662b586d30daa15f4397806b09d2))) (q (ReplayFast.packedGroup 6 0xc2f28017000e15f498b8001000600ac01780091a3a0274031836b00de007c1668023007e0324016827100d1018e021805b0afa000c01780511d4a050c01f8d71233a39647d985b1171e4df403940178012000c2f2801680c300ac0038033005e008c01688de802f01f401a80330086016c00080070046188403d81431af9000600381db000200740318017007601843c740178e2e005a031c00d000e340400bc01700020034035804680c31ee4420805f80be00ca029c04706ea009414082670725013600380628077001c82980330502020a007c009001e00f4223803a8057001c017802300ce015a014c06d000500562f28003802a000c00480071a3a33bc38b804d00a6207c41480330f9a1ef40148d010062003402c8077005500a6019802f000e015c9ce90ab219a1e3c02d8d7d027609ec14080590a3a035c6c44015800600240038079002a00f40148047005e015c2c386e30066013440f91130c42008a026c02f000e405c02b402980f200c401780290b0e0094004803d000600cc0068281009a35bc03085a68007001c0018cee80e701cc6ad80751f5101ce04880731ab9020e004800e80ff103c02d407d800e016203dc281263e00aa001c003006501de0078149145901d6272872e80e7139c3974071800e06d2036c5e5008501a600d867b004606dc019867d0d4a1c140ce8848808b20ec0f287cd246d0046008804500d24792035c023004a00cc034c621027100be017803280cf13243974065804600cc3978cb90ad634b2028c0511d4900be003802f0e5e177c67785e300b6010c1cb81da80c7340402340618c7620a435b8d7280bb01b4011402f800e017402c8679005d017e944802280bb0a040ed40398a2213c45798038806310dc018401b800e3492000c001003500ce000803280b7000404f40278002009a011c001004501660008e2480af00040c840558002357a028c0010199013e0008f32809b0004715404b8002260a024c0011651011e0008b1c808b0004557404180022d4a01ec001153500ee0008a8a804b000452f401580022dfa009c001177100460008b22801f0004569400b942a0006007801100160084000400b8026002c00a80bd0f32004200ac27b002a0044009808b04f60094094809310f220f4002863c802b002400a809310f220f43da803c804b002c38c80070771004e00880130003005400081288027001c677809310f220f4009827b000e093c38c800b0771004e008800b003a02f2005c00b002219ec01780450e5e00ec012809310f2214c41087b5107a21dc00886dd19ae011c38a80130c464d4470d8719093e09ec1938a01222629140038a248027011c020803b004a024c43c87b5002219ec02490cd002501260238025012621e4020803b0f6a004433d80490f1e004e501843f0025012609d80470082004413d83650e32284a023c7150022011c33d82f30e32004c0038ff2808f0094049887910421cbc66b86dd00761ed441e887706ea433409d80470c464d4438c872b093e16142d98078808f00940498879007605b4397882119ae010438c80790bca2722022c719005101060aa80108077002401ac0071a39004600887190069004643c8010806b001c3da803b05161c54451803526422c7a01dc03b087200640e9403b800e228c094803b0086024c43c856503b500f62b1807e807700ec38c85e500f100ee00687150b42001c38c8a61006a04a404988790aca347403e8d750e2a02a201cc0e324cd006e00e838d054a0084019801b0872001c0298039163a2bbc1ba86e50e5e0a842f282af0c42366c2f1816080730e3401bc71700a5006e006838d07de008415285e5055e094c02381fb0066001c0298f3308be178c39784a90026006c259816b00d600e47958d67006e1c5c7128dfd0136360a01cc5e30e6a1cbc0b5929511b900de082853124ee4d140b5815b200100ce0038de0806319e4009401181260042017c187002500ae140839a80532da438a800716d500060008ec4803f0004812401d80020a1200dc0012365006600091ca802f0004483401380021bfa008c719001e1cbc0948015000e004400985e50086016c00b80090e2a1bdc2ef894115e22d544e68b1f153a21e443b8b6b06e6129c345846d107a1efc1e2818309464f14022813f04fe112c1e382950161005e463843900d24b8a009c007021a003c03c8007002200942e083b880231b6436f8af0801f001c5a0400d800237ea002c4a70e5d000e254872e8003003c0018001058a0b340e68043014a0af463b80050ba600443228c708003000400780190df2185c35640018006004c00080a5014207a2000c00300260b1415e82cd001e00640d18083001a000461a8c371886302c6208c3317f20ccc7fb83bd0476154c00e8c1e801b075c00140018006077400980030106000400f81a3057a0b34397800f0d7a1c3436a8017003607ec00682a10132014c6448c4b182a321c6008c270d0a0ccc1de823b003b03e4074400d802e003c37d86f918ee304463a8c6f00ca0014611833300c608ec2a98049022e097407c800d016e03143ac918a8037000c0078019011e1302000c01300060b1415e82cd001e1af438680190df61b4c7fb82290002023c25940018df2006437d83290e5e005c0008bed01322faa00bc01918c2026462e4001801e) (q (ReplayFast.packedGroup 4 0x1617981a3048600fc7918f1b05860aec1668f091e2602246874001801a001c00a804f00420ecc007800b00260024000802b0066009c14080170c9e008c02f8061002215944228005105a1ef42368393035e1aca00bc007001a0054013800b00361c5c003800d002a003c0058001006635ac1478005050d005600480071a3a005c00185e50086002c00080070066015438b8005002a00ec2364015803a005200bc00d009900560068009000e002c01a8d010012002c0038037001a00240058001000e00cc02a8717000a0054220905300320a1c00d4015800e002c38b804b0066000402a80051afa00bc02b8375002a193c01185330c4211b49e2904f04fe0a0c41d88450b1a162c3e687e50f7a02bc040919b0f3e4a6c23c4015801a19e40198001000e0154002800306ea006c3118e6104f6005433e802300ca4f1401c8651008900561b5867906860b442c8831f00e20b5c90f85b2801b002401a8033003e001c00680011afa01540028015002d007e003803100b1002e0048029003e00cc0008041004a00c4002800b008e00f41ba801500b6050c1ca805d0f71009600e801f803e003400080410066000c0368009007a0014029401f801200040198041004a00f4001800b000a179400bc05b0086050c9cc4013805e004c22380488003) (ReplayFast.packedGroup 1 0xb0056001c001802f001a005402783b30042000433c836b00a23a9400e80a708de1374002807f1f15)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39159 : (runProg 6 (evenMask 217) (s39159,get4 s39159 0) p39159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h64 h79 h84 h96 h108 h109 h112 h116 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u110 := (R u126 (R u112 (R u109 Z2377 109) 112) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s39159 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z657,(R Z4966 u96 96),Z657,Z657⟩,⟨Z1410,Z6138,Z1410,Z1410⟩,⟨(R (R Z2425 u45 45) u48 48),Z7009,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩⟩,⟨⟨(R u84 Z179 84),Z3863,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z882,(R Z5322 u115 115),Z882,Z882⟩,⟨(R u1 Z1669 1),Z6602,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2837,Z7189,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z362 71),Z4278,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5480,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1900,Z6776,Z1900,Z1900⟩,⟨Z3211,Z7399,Z3211,Z3211⟩⟩,⟨⟨Z500,Z4718,Z500,Z500⟩,⟨(R u121 Z1271 121),(R (R Z5661 u100 100) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2072 120),Z6869,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3470,Z7652,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z700 u110 110),(R Z5015 u114 114),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1476,Z6306,Z1476,Z1476⟩,⟨(R u57 Z2509 57),Z7061,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z269,Z3982,Z269,Z269⟩,⟨(R Z942 u20 20),(R Z5353 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1714,Z6714,Z1714,Z1714⟩,⟨(R u120 Z2908 120),Z7219,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4428 u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1124,(R (R Z5530 u100 100) u124 124),Z1124,Z1124⟩,⟨(R (R Z1950 u46 46) u54 54),Z6798,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3321,Z7445,Z3321,Z3321⟩⟩,⟨⟨(R Z545 u79 79),Z4788,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1322,Z5749,Z1322,Z1322⟩,⟨Z2136,Z6896,Z2136,Z2136⟩,⟨Z3524,Z7734,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z761,Z5208,Z761,Z761⟩,⟨(R Z1547 u96 96),Z6390,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2626,Z7100,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z305 7),(R Z4044 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5403 u114 114) u115 115),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1767,Z6734,Z1767,Z1767⟩,⟨(R u121 Z2952 121),Z7258,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z450,(R Z4465 u96 96),Z450,Z450⟩,⟨(R u71 Z1158 71),(R (R (R Z5593 u96 96) u100 100) u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),Z6821,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3375,Z7491,Z3375,Z3375⟩⟩,⟨⟨Z575,(R Z4828 u96 96),Z575,Z575⟩,⟨Z1358,(R (R Z5862 u114 114) u124 124),Z1358,Z1358⟩,⟨(R Z2210 u44 44),Z6922,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3574,Z7771,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3822,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),(R Z5246 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6502,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2757,Z7140,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),Z4214,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1054,(R (R Z5431 u96 96) u100 100),Z1054,Z1054⟩,⟨Z1819,Z6752,Z1819,Z1819⟩,⟨(R u57 Z3029 57),Z7297,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z480,Z4552,Z480,Z480⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5616 u96 96),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2019 71),Z6843,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3427,Z7592,Z3427,Z3427⟩⟩,⟨⟨(R u108 Z592 108),(R Z4890 u114 114),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1387,Z6006,Z1387,Z1387⟩,⟨(R u108 Z2272 108),Z6964,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z677 u30 30) u46 46),(R Z4980 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1420 u20 20),Z6174,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u112 (R u109 Z2429 109) 112),Z7039,(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z892 84),Z5331,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1680,Z6626,Z1680,Z1680⟩,⟨(R Z2849 u56 56),Z7194,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4308 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1106,(R (R Z5501 u115 115) u124 124),Z1106,Z1106⟩,⟨(R u109 Z1908 109),Z6783,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z3256,Z7404,Z3256,Z3256⟩⟩,⟨⟨Z515,Z4735,Z515,Z515⟩,⟨(R u121 Z1279 121),(R (R Z5678 u100 100) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2091 57),Z6884,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3475,Z7689,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z704 u110 110),(R Z5043 u114 114),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1487,Z6322,Z1487,Z1487⟩,⟨(R u57 Z2518 57),Z7071,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z288,(R Z3998 u96 96),Z288,Z288⟩,⟨(R Z969 u115 115),(R (R Z5361 u100 100) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1726,Z6718,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7227,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4445 u96 96) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1128,(R Z5557 u124 124),Z1128,Z1128⟩,⟨Z1957,Z6803,Z1957,Z1957⟩,⟨Z3326,Z7452,Z3326,Z3326⟩⟩,⟨⟨Z549,(R Z4797 u124 124),Z549,Z549⟩,⟨Z1336,(R (R Z5777 u114 114) u124 124),Z1336,Z1336⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6903,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3545,Z7741,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z781 u48 48),Z5221,(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1560,Z6414,Z1560,Z1560⟩,⟨(R Z2634 u52 52),Z7118,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4070 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5408 u115 115),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1773,Z6738,Z1773,Z1773⟩,⟨(R u121 Z2957 121),Z7265,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,(R Z4470 u100 100),Z459,Z459⟩,⟨(R u71 Z1167 71),(R Z5598 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z6826,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3382,Z7531,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z579 108),(R Z4834 u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1369,Z5954,Z1369,Z1369⟩,⟨(R u108 Z2217 108),Z6932,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3585,Z7800,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),(R Z5275 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1612,Z6522,Z1612,Z1612⟩,⟨(R Z2766 u125 125),Z7153,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z334,(R Z4230 u114 114),Z334,Z334⟩,⟨Z1070,(R (R Z5437 u96 96) u114 114),Z1070,Z1070⟩,⟨(R (R Z1839 u44 44) u52 52),Z6756,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z3033 57),Z7313,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z485,Z4588,Z485,Z485⟩,⟨(R u84 Z1220 84),(R (R Z5623 u96 96) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2024,Z6849,Z2024,Z2024⟩,⟨Z3437,Z7598,Z3437,Z3437⟩⟩,⟨⟨Z620,(R Z4899 u124 124),Z620,Z620⟩,⟨Z1391,Z6030,Z1391,Z1391⟩,⟨(R u109 Z2332 109),Z6984,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3679,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z681,(R (R Z4986 u96 96) u115 115),Z681,Z681⟩,⟨(R u84 Z1434 84),Z6194,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u109 Z2439 109),Z7043,(R u109 Z2439 109),(R u109 Z2439 109)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3915,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z915 u114 114),(R Z5342 u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1695 65),Z6650,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2855 120),Z7203,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4319 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1112,(R (R Z5509 u96 96) u100 100),Z1112,Z1112⟩,⟨Z1924,Z6787,Z1924,Z1924⟩,⟨(R (R Z3260 u125 125) u128 128),Z7415,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z522,(R Z4749 u124 124),Z522,Z522⟩,⟨Z1302,(R (R (R Z5700 u100 100) u115 115) u124 124),Z1302,Z1302⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6888,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3500,Z7697,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z714 7),(R (R Z5049 u115 115) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1498 u125 125),Z6346,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2551 121),Z7075,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z292,Z4010,Z292,Z292⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5373,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1756,Z6723,Z1756,Z1756⟩,⟨(R u57 Z2940 57),Z7243,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4450 u96 96) u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),(R (R Z5579 u115 115) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1966,Z6809,Z1966,Z1966⟩,⟨Z3351,Z7461,Z3351,Z3351⟩⟩,⟨⟨Z557,(R Z4801 u100 100),Z557,Z557⟩,⟨Z1340,(R Z5788 u124 124),Z1340,Z1340⟩,⟨(R u108 Z2177 108),Z6907,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3550,Z7747,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z795,(R (R Z5235 u96 96) u100 100),Z795,Z795⟩,⟨Z1578,Z6438,Z1578,Z1578⟩,⟨Z2735,Z7122,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z316 7),Z4084,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,Z5414,Z1023,Z1023⟩,⟨Z1788,Z6742,Z1788,Z1788⟩,⟨(R (R u121 Z2964 121) u125 125),Z7271,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z464,(R (R Z4507 u100 100) u124 124),Z464,Z464⟩,⟨(R u71 Z1174 71),(R Z5604 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z6832,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3388,Z7549,Z3388,Z3388⟩⟩,⟨⟨Z583,(R Z4839 u100 100),Z583,Z583⟩,⟨Z1375,Z5974,Z1375,Z1375⟩,⟨(R u108 Z2223 108),Z6936,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3593,Z7818,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3839,Z141,Z141⟩,⟨(R u65 Z851 65),(R Z5308 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1623,Z6542,Z1623,Z1623⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7166,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4246 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1075,(R Z5442 u96 96),Z1075,Z1075⟩,⟨Z1871,Z6761,Z1871,Z1871⟩,⟨(R u121 Z3060 121),Z7346,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z489,(R Z4616 u124 124),Z489,Z489⟩,⟨Z1235,(R (R (R Z5641 u96 96) u114 114) u124 124),Z1235,Z1235⟩,⟨(R Z2053 u56 56),Z6857,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3446,Z7612,Z3446,Z3446⟩⟩,⟨⟨Z631,(R Z4935 u124 124),Z631,Z631⟩,⟨Z1395,Z6082,Z1395,Z1395⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6992,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z689,(R (R Z5000 u100 100) u124 124),Z689,Z689⟩,⟨(R (R Z1469 u30 30) u61 61),Z6214,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z7048,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩⟩,⟨⟨Z247,Z3935,Z247,Z247⟩,⟨Z935,(R Z5348 u96 96),Z935,Z935⟩,⟨(R u65 Z1703 65),Z6678,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2866,Z7212,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z392 1),(R Z4414 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1118,(R (R Z5515 u96 96) u114 114),Z1118,Z1118⟩,⟨Z1937,Z6794,Z1937,Z1937⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7436,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z540 u79 79),Z4784,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5723 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6892,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3506,Z7709,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z722 7),(R Z5195 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1536 126),Z6366,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7090,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z296,(R Z4030 u115 115),Z296,Z296⟩,⟨(R u84 Z1004 84),Z5381,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6728,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u57 Z2947 57),Z7252,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R Z4456 u96 96),Z436,Z436⟩,⟨(R u7 Z1145 7),(R (R Z5587 u96 96) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1974 u110 110),Z6813,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3357,Z7468,Z3357,Z3357⟩⟩,⟨⟨(R Z569 u44 44),(R Z4824 u124 124),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1346,(R Z5816 u124 124),Z1346,Z1346⟩,⟨Z2204,Z6911,Z2204,Z2204⟩,⟨Z3568,Z7754,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3808,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z805 u79 79) u96 96),(R (R Z5241 u96 96) u114 114),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1594,Z6466,Z1594,Z1594⟩,⟨(R (R Z2744 u54 54) u61 61),Z7130,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4115 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1046,Z5422,Z1046,Z1046⟩,⟨(R (R Z1814 u100 100) u115 115),Z6748,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u57 Z3019 57),Z7278,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z476,(R Z4530 u114 114),Z476,Z476⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5611 u96 96) u114 114),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u71 Z2012 71),Z6839,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3415,Z7588,Z3415,Z3415⟩⟩,⟨⟨(R u108 Z588 108),(R Z4857 u124 124),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1381,Z5990,Z1381,Z1381⟩,⟨Z2232,Z6940,Z2232,Z2232⟩,Z3608⟩⟩,⟨⟨⟨Z163,Z3859,Z163,Z163⟩,⟨Z859,Z5316,Z859,Z859⟩,⟨(R Z1627 u30 30),Z6570,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7180,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4266 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,(R Z5471 u124 124),Z1082,Z1082⟩,⟨(R Z1895 u45 45),Z6771,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u126 Z3204 126),Z7372,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,(R (R Z4688 u114 114) u124 124),Z493,Z493⟩,⟨(R u57 Z1254 57),(R (R Z5646 u96 96) u115 115),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2059 120),Z6863,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3455,Z7644,Z3455,Z3455⟩⟩,⟨⟨(R Z646 u79 79),(R Z4950 u124 124),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1401,Z6114,Z1401,Z1401⟩,⟨(R (R u109 Z2347 109) u125 125),Z6996,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z663,Z4975,Z663,Z663⟩,⟨Z1413,Z6142,Z1413,Z1413⟩,⟨(R Z2426 u48 48),Z7015,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u84 Z181 84),Z3864,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z884,(R Z5325 u124 124),Z884,Z884⟩,⟨(R u1 Z1672 1),Z6606,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2838,Z7191,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z363 71),Z4280,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,(R Z5495 u114 114),Z1103,Z1103⟩,⟨(R u109 Z1902 109),Z6779,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z3231,Z7400,Z3231,Z3231⟩⟩,⟨⟨Z503,(R Z4729 u124 124),Z503,Z503⟩,⟨(R u121 Z1274 121),(R Z5662 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6873,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3471,Z7660,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z701 u110 110),(R Z5019 u124 124),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1478,Z6310,Z1478,Z1478⟩,⟨(R u57 Z2512 57),Z7068,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z270,Z3986,Z270,Z270⟩,⟨Z943,(R Z5354 u100 100),Z943,Z943⟩,⟨Z1715,Z6715,Z1715,Z1715⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7220,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4430 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1125,(R Z5540 u124 124),Z1125,Z1125⟩,⟨Z1951,Z6799,Z1951,Z1951⟩,⟨Z3322,Z7446,Z3322,Z3322⟩⟩,⟨⟨Z546,Z4789,Z546,Z546⟩,⟨Z1326,(R Z5752 u124 124),Z1326,Z1326⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6898,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3530,Z7736,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z770,(R Z5209 u96 96),Z770,Z770⟩,⟨Z1553,Z6398,Z1553,Z1553⟩,⟨Z2629,Z7102,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z306 7),Z4046,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5404 u114 114),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1768,Z6735,Z1768,Z1768⟩,⟨(R u121 Z2953 121),Z7260,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z452,(R Z4466 u96 96),Z452,Z452⟩,⟨(R u71 Z1161 71),(R (R Z5594 u96 96) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),Z6822,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3376,Z7494,Z3376,Z3376⟩⟩,⟨⟨(R u108 Z576 108),(R Z4829 u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1361,(R (R Z5864 u115 115) u124 124),Z1361,Z1361⟩,⟨(R Z2212 u44 44),Z6923,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3575,Z7777,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z825 1),(R (R Z5256 u100 100) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6506,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2758,Z7145,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),Z4216,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1058,(R Z5432 u96 96),Z1058,Z1058⟩,⟨Z1822,Z6753,Z1822,Z1822⟩,⟨(R u57 Z3030 57),Z7298,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z482,(R Z4566 u114 114),Z482,Z482⟩,⟨(R u84 Z1209 84),(R (R Z5619 u96 96) u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2021 71),Z6845,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3428,Z7594,Z3428,Z3428⟩⟩,⟨⟨Z593,(R (R Z4892 u114 114) u124 124),Z593,Z593⟩,⟨Z1388,Z6010,Z1388,Z1388⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6965,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3674,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z678 u30 30) u46 46),(R Z4981 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),Z6178,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u112 (R u109 Z2430 109) 112),Z7040,(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z901 84),(R Z5338 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1689 65),Z6630,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2851,Z7195,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z367 71),Z4310,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1107,(R Z5502 u115 115),Z1107,Z1107⟩,⟨(R u109 Z1911 109),Z6784,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z3257,Z7406,Z3257,Z3257⟩⟩,⟨⟨Z517,Z4736,Z517,Z517⟩,⟨(R u121 Z1280 121),(R Z5679 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2097 57),Z6885,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3489,Z7690,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z707 7),(R (R Z5045 u114 114) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1495 u125 125),Z6326,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2521 57),Z7072,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z289,(R Z4000 u96 96),Z289,Z289⟩,⟨(R u84 Z997 84),(R Z5367 u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1729,Z6719,Z1729,Z1729⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7231,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4446 u96 96) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1129,Z5558,Z1129,Z1129⟩,⟨Z1960,Z6806,Z1960,Z1960⟩,⟨Z3327,Z7453,Z3327,Z3327⟩⟩,⟨⟨Z551,Z4798,Z551,Z551⟩,⟨Z1337,(R Z5779 u115 115),Z1337,Z1337⟩,⟨(R u108 Z2164 108),Z6904,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3546,Z7742,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z782 u48 48),(R Z5222 u96 96),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1564,Z6418,Z1564,Z1564⟩,⟨(R Z2635 u52 52),Z7119,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4072 u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5410 u115 115) u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1779,Z6739,Z1779,Z1779⟩,⟨(R u121 Z2961 121),Z7266,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z460,(R (R Z4490 u100 100) u114 114),Z460,Z460⟩,⟨(R u71 Z1169 71),(R Z5599 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z6829,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3384,Z7539,Z3384,Z3384⟩⟩,⟨⟨Z580,(R (R Z4836 u96 96) u124 124),Z580,Z580⟩,⟨Z1372,Z5958,Z1372,Z1372⟩,⟨(R u108 Z2219 108),Z6933,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3586,Z7802,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z845 65),(R Z5283 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1613 64),Z6530,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R Z2767 u125 125),Z7155,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4232 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1072,(R (R Z5438 u96 96) u115 115),Z1072,Z1072⟩,⟨(R (R Z1842 u44 44) u52 52),Z6757,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z3034 57),Z7322,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z486,(R Z4602 u115 115),Z486,Z486⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5624 u96 96),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2030,Z6850,Z2030,Z2030⟩,⟨Z3441,Z7605,Z3441,Z3441⟩⟩,⟨⟨(R Z621 u45 45),(R Z4903 u124 124),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1392,Z6062,Z1392,Z1392⟩,⟨(R u109 Z2334 109),Z6985,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z683,(R Z4987 u96 96),Z683,Z683⟩,⟨(R (R Z1443 u96 96) u124 124),Z6198,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u109 Z2441 109),Z7044,(R u109 Z2441 109),(R u109 Z2441 109)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3923 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z917,(R Z5343 u96 96),Z917,Z917⟩,⟨(R u65 Z1698 65),Z6654,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2859 120),Z7204,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z386,(R Z4320 u96 96),Z386,Z386⟩,⟨Z1113,(R Z5510 u96 96),Z1113,Z1113⟩,⟨Z1925,Z6788,Z1925,Z1925⟩,⟨(R (R Z3261 u125 125) u128 128),Z7416,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z523,(R Z4771 u96 96),Z523,Z523⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5703 u100 100) u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6889,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3501,Z7698,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z716 7),(R Z5052 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),Z6350,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7077,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨Z293,Z4012,Z293,Z293⟩,⟨(R u84 Z1001 84),(R Z5376 u114 114),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6724,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z2941 57),Z7248,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4451 u96 96) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),(R Z5580 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,Z6810,Z1969,Z1969⟩,⟨Z3352,Z7463,Z3352,Z3352⟩⟩,⟨⟨Z558,(R Z4811 u124 124),Z558,Z558⟩,⟨Z1341,(R (R Z5805 u114 114) u124 124),Z1341,Z1341⟩,⟨(R Z2187 u110 110),Z6908,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3563,Z7749,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u112 Z797 112),(R Z5236 u96 96),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1579,Z6446,Z1579,Z1579⟩,⟨(R (R Z2740 u54 54) u61 61),Z7123,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4086,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1030,(R Z5417 u124 124),Z1030,Z1030⟩,⟨Z1790,Z6743,Z1790,Z1790⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7272,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z467,(R (R Z4508 u100 100) u124 124),Z467,Z467⟩,⟨(R u71 Z1175 71),(R (R Z5606 u96 96) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z6833,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3390,Z7568,Z3390,Z3390⟩⟩,⟨⟨Z584,(R (R Z4843 u100 100) u114 114),Z584,Z584⟩,⟨Z1376,Z5978,Z1376,Z1376⟩,⟨(R u108 Z2224 108),Z6937,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3594,Z7824,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z156,Z3840,Z156,Z156⟩,⟨(R u65 Z853 65),Z5309,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u64 Z1624 64),Z6550,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u126 Z2806 126),Z7173,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4254,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,(R (R Z5452 u100 100) u124 124),Z1076,Z1076⟩,⟨Z1883,Z6764,Z1883,Z1883⟩,⟨(R (R Z3069 u115 115) u124 124),Z7355,(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨Z490,Z4618,Z490,Z490⟩,⟨(R u57 Z1239 57),(R (R Z5642 u96 96) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6858,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3447,Z7613,Z3447,Z3447⟩⟩,⟨⟨(R u109 Z632 109),(R Z4939 u96 96),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1397,Z6090,Z1397,Z1397⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6993,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z690,(R Z5001 u100 100),Z690,Z690⟩,⟨(R (R Z1470 u30 30) u61 61),Z6222,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z7056,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩⟩,⟨⟨Z266,Z3939,Z266,Z266⟩,⟨(R Z938 u20 20),(R (R Z5350 u96 96) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1704 65),Z6686,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2877 u115 115),Z7215,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4422 u96 96) u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1119,(R (R Z5516 u96 96) u115 115),Z1119,Z1119⟩,⟨(R (R Z1945 u46 46) u54 54),Z6795,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3317,Z7437,Z3317,Z3317⟩⟩,⟨⟨(R Z541 u79 79),Z4785,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5741 u114 114) u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6893,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3517,Z7713,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z723 7),Z5199,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1544 126),Z6370,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7096,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z297,(R Z4041 u124 124),Z297,Z297⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5384 u114 114),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1763 u114 114),Z6731,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7254,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z440,(R (R Z4462 u96 96) u124 124),Z440,Z440⟩,⟨(R u7 Z1146 7),(R (R Z5588 u96 96) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1975 u110 110),Z6815,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3359,Z7469,Z3359,Z3359⟩⟩,⟨⟨(R Z571 u44 44),Z4825,(R Z571 u44 44),(R Z571 u44 44)⟩,⟨Z1347,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1347,Z1347⟩,⟨Z2207,Z6912,Z2207,Z2207⟩,⟨Z3569,Z7760,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3809,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z811,(R (R Z5242 u96 96) u115 115),Z811,Z811⟩,⟨Z1597,Z6474,Z1597,Z1597⟩,⟨Z2748,Z7132,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z322 71),(R Z4116 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1049,(R Z5425 u114 114),Z1049,Z1049⟩,⟨(R (R Z1815 u100 100) u115 115),Z6749,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u57 Z3020 57),Z7293,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z477,(R Z4546 u124 124),Z477,Z477⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5612 u96 96) u115 115),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2013 71),Z6840,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3422,Z7589,Z3422,Z3422⟩⟩,⟨⟨Z589,(R Z4862 u114 114),Z589,Z589⟩,⟨Z1384,Z5994,Z1384,Z1384⟩,⟨Z2233,Z6941,Z2233,Z2233⟩,Z3609⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z864,Z5317,Z864,Z864⟩,⟨Z1659,Z6574,Z1659,Z1659⟩,⟨(R u126 Z2818 126),Z7181,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4272,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,Z5472,Z1088,Z1088⟩,⟨(R Z1896 u45 45),Z6772,(R Z1896 u45 45),(R Z1896 u45 45)⟩,⟨(R u126 Z3206 126),Z7377,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z496,(R (R Z4702 u115 115) u124 124),Z496,Z496⟩,⟨(R u121 Z1265 121),(R (R Z5648 u96 96) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6864,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨Z3456,Z7645,Z3456,Z3456⟩⟩,⟨⟨Z652,(R Z4953 u96 96),Z652,Z652⟩,⟨Z1404,Z6126,Z1404,Z1404⟩,⟨Z2401,Z7000,Z2401,Z2401⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z675 u30 30) u46 46),(R Z4977 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1415 u20 20),Z6146,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R Z2427 u45 45),Z7017,(R Z2427 u45 45),(R Z2427 u45 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3866,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z885 u20 20),Z5326,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1674 1),Z6610,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2842,Z7192,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z364 71),(R Z4292 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1104,(R (R Z5497 u114 114) u124 124),Z1104,Z1104⟩,⟨Z1903,Z6780,Z1903,Z1903⟩,⟨Z3254,Z7402,Z3254,Z3254⟩⟩,⟨⟨Z509,(R Z4730 u124 124),Z509,Z509⟩,⟨(R u121 Z1276 121),(R (R Z5670 u100 100) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z6875,Z2083,Z2083⟩,⟨Z3472,Z7668,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z702 u110 110),Z5020,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1481,Z6314,Z1481,Z1481⟩,⟨(R u57 Z2515 57),Z7069,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z286,Z3988,Z286,Z286⟩,⟨(R u84 Z945 84),(R (R Z5357 u100 100) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1723,Z6716,Z1723,Z1723⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7222,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z410,(R Z4432 u96 96),Z410,Z410⟩,⟨Z1126,(R Z5549 u124 124),Z1126,Z1126⟩,⟨Z1954,Z6800,Z1954,Z1954⟩,⟨Z3323,Z7448,Z3323,Z3323⟩⟩,⟨⟨Z547,Z4790,Z547,Z547⟩,⟨Z1328,(R Z5759 u124 124),Z1328,Z1328⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6900,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3531,Z7738,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z779,Z5218,Z779,Z779⟩,⟨Z1554,Z6406,Z1554,Z1554⟩,⟨Z2632,Z7106,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),Z4058,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5406 u114 114) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1770,Z6736,Z1770,Z1770⟩,⟨(R u121 Z2955 121),Z7262,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,(R Z4467 u96 96),Z453,Z453⟩,⟨(R u71 Z1163 71),(R (R (R Z5596 u96 96) u100 100) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),Z6823,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3378,Z7504,Z3378,Z3378⟩⟩,⟨⟨Z577,(R (R Z4832 u96 96) u114 114),Z577,Z577⟩,⟨Z1364,(R (R Z5868 u115 115) u124 124),Z1364,Z1364⟩,⟨(R Z2213 u44 44),Z6924,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3579,Z7797,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z827 1),(R Z5266 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1605 u79 79),Z6510,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2761,Z7147,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z332 71),Z4218,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1062,(R Z5433 u96 96),Z1062,Z1062⟩,⟨Z1825,Z6754,Z1825,Z1825⟩,⟨(R u57 Z3031 57),Z7299,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z483,(R Z4582 u124 124),Z483,Z483⟩,⟨(R u120 Z1212 120),(R (R Z5620 u96 96) u115 115),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2022 71),Z6847,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3430,Z7596,Z3430,Z3430⟩⟩,⟨⟨Z599,(R Z4894 u115 115),Z599,Z599⟩,⟨Z1389,Z6018,Z1389,Z1389⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6975,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z679,(R Z4982 u96 96),Z679,Z679⟩,⟨Z1423,Z6182,Z1423,Z1423⟩,⟨(R u112 Z2433 112),Z7041,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3895,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z5340 u96 96) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1692 65),Z6634,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2853 120),Z7197,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4317 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,(R Z5504 u124 124),Z1108,Z1108⟩,⟨(R u109 Z1914 109),Z6785,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7412,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z518,(R Z4738 u96 96),Z518,Z518⟩,⟨Z1288,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1288,Z1288⟩,⟨(R u57 Z2099 57),Z6886,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3491,Z7692,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z710 7),(R Z5046 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1496 u125 125),Z6330,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2524 57),Z7073,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z290,(R Z4002 u100 100),Z290,Z290⟩,⟨(R u84 Z998 84),Z5369,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1734,Z6720,Z1734,Z1734⟩,⟨(R (R u120 Z2928 120) u128 128),Z7240,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4447 u96 96) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),(R (R Z5575 u114 114) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1962,Z6807,Z1962,Z1962⟩,⟨Z3337,Z7454,Z3337,Z3337⟩⟩,⟨⟨Z552,Z4799,Z552,Z552⟩,⟨Z1338,(R (R Z5781 u115 115) u124 124),Z1338,Z1338⟩,⟨(R u108 Z2166 108),Z6905,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3547,Z7743,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z783 u48 48),(R Z5233 u124 124),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1566,Z6422,Z1566,Z1566⟩,⟨(R Z2637 u52 52),Z7120,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4078,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5411 u115 115),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1782,Z6740,Z1782,Z1782⟩,⟨(R u121 Z2962 121),Z7267,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z461,(R (R Z4505 u100 100) u124 124),Z461,Z461⟩,⟨(R u71 Z1171 71),(R (R Z5602 u96 96) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),Z6830,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3385,Z7541,Z3385,Z3385⟩⟩,⟨⟨(R u108 Z581 108),(R Z4837 u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1373,Z5962,Z1373,Z1373⟩,⟨(R u108 Z2220 108),Z6934,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3589,Z7809,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z847 65),(R (R Z5301 u114 114) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,Z6534,Z1614,Z1614⟩,⟨(R Z2769 u125 125),Z7158,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4240,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1073,(R Z5439 u96 96),Z1073,Z1073⟩,⟨(R (R Z1843 u44 44) u52 52),Z6758,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z3056 121),Z7325,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z487,(R Z4614 u124 124),Z487,Z487⟩,⟨(R u120 Z1224 120),(R (R (R Z5638 u96 96) u114 114) u115 115),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2031,Z6851,Z2031,Z2031⟩,⟨Z3443,Z7607,Z3443,Z3443⟩⟩,⟨⟨(R Z623 u45 45),(R Z4924 u96 96),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1393,Z6070,Z1393,Z1393⟩,⟨(R u109 Z2336 109),Z6987,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z684,(R (R Z4989 u96 96) u124 124),Z684,Z684⟩,⟨Z1447,Z6202,Z1447,Z1447⟩,⟨Z2444,Z7045,Z2444,Z2444⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3927 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z928,(R (R Z5346 u96 96) u114 114),Z928,Z928⟩,⟨(R u65 Z1700 65),Z6662,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2860 120),Z7208,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z387,(R Z4362 u124 124),Z387,Z387⟩,⟨Z1114,(R Z5511 u96 96),Z1114,Z1114⟩,⟨Z1928,Z6790,Z1928,Z1928⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7418,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z529,Z4780,Z529,Z529⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5707 u100 100) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z6890,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3503,Z7705,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u7 Z719 7),Z5053,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1533 126),Z6358,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7082,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z294,Z4014,Z294,Z294⟩,⟨(R u84 Z1002 84),(R Z5377 u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1760 u100 100),Z6725,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2945 57),Z7249,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4452 u96 96) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),(R Z5582 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1971 u110 110),Z6811,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3353,Z7465,Z3353,Z3353⟩⟩,⟨⟨Z560,Z4812,Z560,Z560⟩,⟨Z1343,(R (R Z5809 u115 115) u124 124),Z1343,Z1343⟩,⟨Z2189,Z6909,Z2189,Z2189⟩,⟨Z3564,Z7751,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u112 Z799 112),(R Z5237 u96 96),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1590,Z6454,Z1590,Z1590⟩,⟨(R (R Z2741 u54 54) u61 61),Z7128,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4113 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1032,(R Z5418 u96 96),Z1032,Z1032⟩,⟨Z1791,Z6745,Z1791,Z1791⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7273,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z469,Z4514,Z469,Z469⟩,⟨Z1182,(R Z5607 u96 96),Z1182,Z1182⟩,⟨(R u71 Z2007 71),Z6834,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3403,Z7578,Z3403,Z3403⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4847 u100 100) u124 124),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1378,Z5982,Z1378,Z1378⟩,⟨(R u108 Z2225 108),Z6938,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3595,Z7826,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨(R u65 Z854 65),(R Z5312 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1625 64),Z6558,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u126 Z2807 126),Z7178,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4262 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,(R Z5462 u124 124),Z1077,Z1077⟩,⟨(R Z1893 u45 45),Z6766,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u64 Z3078 64),Z7362,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z491,Z4619,Z491,Z491⟩,⟨(R u57 Z1242 57),(R (R Z5643 u96 96) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6860,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3449,Z7615,Z3449,Z3449⟩⟩,⟨⟨(R u109 Z635 109),(R Z4946 u114 114),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1398,Z6102,Z1398,Z1398⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6994,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z692,Z5008,Z692,Z692⟩,⟨(R (R Z1472 u30 30) u61 61),Z6266,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z7059,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩⟩,⟨⟨Z267,Z3974,Z267,Z267⟩,⟨(R Z940 u20 20),(R Z5351 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1706,Z6706,Z1706,Z1706⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7217,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4423 u96 96) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1121,(R (R Z5519 u96 96) u124 124),Z1121,Z1121⟩,⟨(R (R Z1948 u46 46) u54 54),Z6796,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3318,Z7439,Z3318,Z3318⟩⟩,⟨⟨Z543,(R Z4786 u96 96),Z543,Z543⟩,⟨Z1319,(R (R Z5745 u115 115) u124 124),Z1319,Z1319⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6894,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3519,Z7715,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z725 7),Z5204,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1545 126),Z6374,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7097,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z298,(R Z4042 u124 124),Z298,Z298⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5388 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6732,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2949 121),Z7256,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z441,(R (R Z4463 u96 96) u124 124),Z441,Z441⟩,⟨(R u7 Z1148 7),(R (R Z5589 u96 96) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1976 u110 110),Z6818,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3372,Z7471,Z3372,Z3372⟩⟩,⟨⟨Z573,(R (R Z4826 u96 96) u100 100),Z573,Z573⟩,⟨Z1349,(R (R Z5858 u114 114) u124 124),Z1349,Z1349⟩,⟨Z2208,Z6914,Z2208,Z2208⟩,⟨Z3570,Z7767,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z814 1),(R Z5243 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6494,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2749,Z7137,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z325 71),Z4118,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1051,(R Z5426 u115 115),Z1051,Z1051⟩,⟨(R (R Z1816 u100 100) u115 115),Z6750,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u57 Z3021 57),Z7295,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z478,(R Z4548 u124 124),Z478,Z478⟩,⟨(R Z1206 u56 56),(R Z5613 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2016 71),Z6841,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3424,Z7590,Z3424,Z3424⟩⟩,⟨⟨(R u108 Z590 108),(R Z4866 u124 124),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1385,Z5998,Z1385,Z1385⟩,⟨Z2241,Z6961,Z2241,Z2241⟩,Z3610⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3861,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z871,Z5318,Z871,Z871⟩,⟨(R u1 Z1663 1),Z6578,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,Z7185,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),Z4274,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5476 u115 115),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1897 u45 45),Z6773,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z3208 126),Z7378,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z497,(R (R Z4703 u115 115) u124 124),Z497,Z497⟩,⟨(R u121 Z1268 121),(R Z5649 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6866,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨Z3458,Z7647,Z3458,Z3458⟩⟩,⟨⟨Z653,Z4962,Z653,Z653⟩,⟨Z1406,Z6130,Z1406,Z1406⟩,⟨Z2418,Z7001,Z2418,Z2418⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R Z4979 u96 96) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1418 u20 20),Z6150,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u112 (R u109 Z2428 109) 112),Z7038,(R u112 (R u109 Z2428 109) 112),(R u112 (R u109 Z2428 109) 112)⟩⟩,⟨⟨(R Z189 u100 100),Z3868,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z891 84),(R Z5327 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1675 1),Z6618,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2848 u56 56),Z7193,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4306 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,(R Z5498 u114 114),Z1105,Z1105⟩,⟨(R u109 Z1905 109),Z6782,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z3255,Z7403,Z3255,Z3255⟩⟩,⟨⟨Z514,(R Z4731 u124 124),Z514,Z514⟩,⟨(R u121 Z1277 121),(R Z5671 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z6877,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3473,Z7688,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z703 u110 110),(R Z5027 u124 124),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1485,Z6318,Z1485,Z1485⟩,⟨(R u57 Z2516 57),Z7070,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z287,Z3990,Z287,Z287⟩,⟨(R u84 Z948 84),(R (R Z5358 u100 100) u115 115),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1724,Z6717,Z1724,Z1724⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7224,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4434 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1127,Z5550,Z1127,Z1127⟩,⟨Z1956,Z6801,Z1956,Z1956⟩,⟨Z3325,Z7450,Z3325,Z3325⟩⟩,⟨⟨Z548,(R Z4793 u114 114),Z548,Z548⟩,⟨Z1331,(R Z5775 u114 114),Z1331,Z1331⟩,⟨(R (R Z2161 u46 46) u58 58),Z6902,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3534,Z7740,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z780 u48 48),(R Z5220 u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1557,Z6410,Z1557,Z1557⟩,⟨Z2633,Z7111,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z309 7),Z4060,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1013 84),(R Z5407 u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1771,Z6737,Z1771,Z1771⟩,⟨(R u121 Z2956 121),Z7264,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,(R Z4468 u96 96),Z456,Z456⟩,⟨(R u71 Z1165 71),(R (R Z5597 u96 96) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),Z6824,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3380,Z7522,Z3380,Z3380⟩⟩,⟨⟨Z578,(R (R Z4833 u96 96) u115 115),Z578,Z578⟩,⟨Z1365,(R Z5871 u124 124),Z1365,Z1365⟩,⟨(R Z2214 u44 44),Z6925,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3583,Z7798,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z840 65),Z5273,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1611,Z6514,Z1611,Z1611⟩,⟨Z2764,Z7149,Z2764,Z2764⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4220,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1067,(R Z5434 u96 96),Z1067,Z1067⟩,⟨Z1831,Z6755,Z1831,Z1831⟩,⟨(R u57 Z3032 57),Z7300,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z484,(R Z4584 u124 124),Z484,Z484⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5621 u96 96),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2023 71),Z6848,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3434,Z7597,Z3434,Z3434⟩⟩,⟨⟨Z605,(R (R Z4896 u115 115) u124 124),Z605,Z605⟩,⟨Z1390,Z6026,Z1390,Z1390⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),Z6982,(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z680,(R (R Z4985 u96 96) u114 114),Z680,Z680⟩,⟨(R u84 Z1428 84),Z6190,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u112 Z2435 112),Z7042,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3907,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z904 84),(R Z5341 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1694 65),Z6642,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2854 120),Z7199,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4318 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1110,(R Z5508 u124 124),Z1110,Z1110⟩,⟨Z1920,Z6786,Z1920,Z1920⟩,⟨(R (R Z3259 u125 125) u128 128),Z7413,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z519,(R Z4745 u114 114),Z519,Z519⟩,⟨Z1290,(R (R Z5697 u100 100) u114 114),Z1290,Z1290⟩,⟨(R u121 Z2112 121),Z6887,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3498,Z7696,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z713 7),(R Z5047 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1497 u125 125),Z6338,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2550 121),Z7074,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z291,Z4006,Z291,Z291⟩,⟨(R u84 Z999 84),(R Z5371 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1743,Z6721,Z1743,Z1743⟩,⟨(R u57 Z2939 57),Z7241,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4448 u96 96) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),(R Z5576 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z6808,Z1963,Z1963⟩,⟨Z3339,Z7456,Z3339,Z3339⟩⟩,⟨⟨Z554,(R Z4800 u96 96),Z554,Z554⟩,⟨Z1339,(R Z5784 u124 124),Z1339,Z1339⟩,⟨Z2171,Z6906,Z2171,Z2171⟩,⟨Z3548,Z7745,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3791,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z784 u48 48),Z5234,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1574,Z6430,Z1574,Z1574⟩,⟨Z2719,Z7121,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),Z4082,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1017 84),(R Z5413 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1787,Z6741,Z1787,Z1787⟩,⟨(R u121 Z2963 121),Z7269,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z462,(R (R Z4506 u100 100) u124 124),Z462,Z462⟩,⟨(R u71 Z1172 71),(R (R Z5603 u96 96) u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z6831,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3386,Z7547,Z3386,Z3386⟩⟩,⟨⟨(R u108 Z582 108),(R Z4838 u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1374,Z5970,Z1374,Z1374⟩,⟨(R u108 Z2222 108),Z6935,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3591,Z7816,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),(R (R Z5305 u115 115) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1615 64),Z6538,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2770 u125 125),Z7164,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4245 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1074,(R (R Z5441 u96 96) u124 124),Z1074,Z1074⟩,⟨(R (R Z1844 u44 44) u52 52),Z6759,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z3057 121),Z7336,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z488,(R Z4615 u124 124),Z488,Z488⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5639 u96 96) u114 114),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2052 u48 48),Z6856,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3445,Z7609,Z3445,Z3445⟩⟩,⟨⟨(R Z625 u45 45),Z4933,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1394,Z6074,Z1394,Z1394⟩,⟨(R u109 Z2339 109),Z6989,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z686,(R Z4990 u96 96),Z686,Z686⟩,⟨Z1461,Z6206,Z1461,Z1461⟩,⟨(R u112 (R u108 Z2485 108) 112),Z7046,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3931,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z932,(R (R Z5347 u96 96) u115 115),Z932,Z932⟩,⟨(R u65 Z1701 65),Z6670,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2865,Z7210,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z389 1),(R Z4370 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1116,(R Z5512 u96 96),Z1116,Z1116⟩,⟨Z1931,Z6793,Z1931,Z1931⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7427,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z535,(R Z4782 u124 124),Z535,Z535⟩,⟨(R Z1312 u58 58),(R Z5715 u124 124),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6891,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3505,Z7707,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z720 7),(R Z5056 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1535 126),Z6362,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7084,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z295,(R Z4026 u114 114),Z295,Z295⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5380 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6726,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z2946 57),Z7250,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4454 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),(R Z5586 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1972 u110 110),Z6812,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3355,Z7467,Z3355,Z3355⟩⟩,⟨⟨Z563,(R Z4813 u96 96),Z563,Z563⟩,⟨Z1344,(R Z5812 u124 124),Z1344,Z1344⟩,⟨Z2202,Z6910,Z2202,Z2202⟩,⟨Z3566,Z7753,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u112 Z802 112),(R Z5238 u96 96),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨Z1592,Z6462,Z1592,Z1592⟩,⟨(R (R Z2743 u54 54) u61 61),Z7129,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4114 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,Z5421,Z1044,Z1044⟩,⟨(R Z1813 u100 100),Z6747,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z3018,Z7275,Z3018,Z3018⟩⟩,⟨⟨Z472,Z4518,Z472,Z472⟩,⟨(R Z1203 u20 20),(R Z5608 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2010 71),Z6836,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3413,Z7581,Z3413,Z3413⟩⟩,⟨⟨(R u108 Z587 108),Z4849,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1379,Z5986,Z1379,Z1379⟩,⟨Z2226,Z6939,Z2226,Z2226⟩,Z3606⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z856 65),(R Z5314 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u64 Z1626 64),Z6566,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7179,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4264 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1079,Z5469,Z1079,Z1079⟩,⟨Z1894,Z6769,Z1894,Z1894⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),Z7370,(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩,⟨⟨Z492,(R (R Z4686 u114 114) u124 124),Z492,Z492⟩,⟨(R u57 Z1248 57),(R (R (R Z5645 u96 96) u115 115) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2058 112),Z6862,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3454,Z7636,Z3454,Z3454⟩⟩,⟨⟨(R u109 Z644 109),Z4948,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1400,Z6110,Z1400,Z1400⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6995,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z695,(R Z5010 u124 124),Z695,Z695⟩,⟨Z1475,Z6294,Z1475,Z1475⟩,⟨Z2507,Z7060,Z2507,Z2507⟩⟩,⟨⟨Z268,Z3976,Z268,Z268⟩,⟨(R Z941 u20 20),(R Z5352 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1712,Z6713,Z1712,Z1712⟩,⟨(R u120 Z2907 120),Z7218,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4424 u96 96) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1123,(R Z5520 u96 96),Z1123,Z1123⟩,⟨(R (R Z1949 u46 46) u54 54),Z6797,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3319,Z7444,Z3319,Z3319⟩⟩,⟨⟨(R Z544 u79 79),(R Z4787 u100 100),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1320,(R Z5748 u124 124),Z1320,Z1320⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6895,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3521,Z7733,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z758,(R Z5206 u124 124),Z758,Z758⟩,⟨(R u126 Z1546 126),Z6382,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2625,Z7099,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z304 7),(R Z4043 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1007 84),Z5389,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1765,Z6733,Z1765,Z1765⟩,⟨(R u121 Z2951 121),Z7257,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z443,(R (R Z4464 u96 96) u124 124),Z443,Z443⟩,⟨(R u7 Z1149 7),(R (R (R Z5592 u96 96) u100 100) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,Z6819,Z1977,Z1977⟩,⟨Z3373,Z7474,Z3373,Z3373⟩⟩,⟨⟨Z574,(R Z4827 u96 96),Z574,Z574⟩,⟨Z1355,(R Z5859 u114 114),Z1355,Z1355⟩,⟨Z2209,Z6920,Z2209,Z2209⟩,⟨Z3572,Z7769,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,⟨(R u1 Z817 1),(R (R Z5245 u96 96) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6498,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2755,Z7138,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z326 71),(R Z4202 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1053,(R Z5429 u124 124),Z1053,Z1053⟩,⟨(R Z1817 u115 115),Z6751,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u57 Z3022 57),Z7296,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z479,Z4550,Z479,Z479⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5615 u96 96) u124 124),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2018 71),Z6842,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3425,Z7591,Z3425,Z3425⟩⟩,⟨⟨(R u108 Z591 108),(R Z4874 u124 124),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1386,Z6002,Z1386,Z1386⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6963,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3611⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3862,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z873,(R Z5321 u114 114),Z873,Z873⟩,⟨(R u1 Z1666 1),Z6582,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2836,Z7188,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z361 71),Z4276,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5479 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u109 Z1899 109),Z6774,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7398,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z499,(R (R Z4704 u115 115) u124 124),Z499,Z499⟩,⟨(R u121 Z1270 121),(R (R Z5652 u96 96) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2071 112),Z6868,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3469,Z7651,Z3469,Z3469⟩⟩,⟨⟨Z654,(R Z4964 u124 124),Z654,Z654⟩,⟨Z1407,Z6134,Z1407,Z1407⟩,⟨(R (R Z2423 u45 45) u48 48),Z7002,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39159 ok39159)
