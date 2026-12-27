import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s27914 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 8412553052910864777244) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416071) (lf 8265105227498765598796) (lf 5436416071) (lf 5436416071)) (node (lf 15772442787) (lf 7453250302382673575962) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000834017453136398098442) (lf 918820095219302428) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693907620) (lf 7822338316140471222316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 747674512212148236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726061) (lf 936857586492899398) (lf 15906726061) (lf 15906726061))) (node (node (lf 10182981046450943836164) (lf 963872583899070522) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515703) (lf 8486466144289054965814) (lf 1515703) (lf 1515703)) (node (lf 121510330671253) (lf 6125057697579801018376) (lf 121510330671253) (lf 121510330671253)) (lf 16712130791)) (node (node (lf 85837127663781805736280084) (lf 981901276328181844) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6644342851) (lf 8486421113790339317824) (lf 6644342851) (lf 6644342851)) (node (lf 6510321741) (lf 6272640659568023879692) (lf 6510321741) (lf 6510321741)) (lf 3277079))) (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 7822338307344378200092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829040083011) (lf 9150639015030982262860) (lf 58829040083011) (lf 58829040083011)) (node (lf 6912794663) (lf 855785095008075808) (lf 6912794663) (lf 6912794663))) (node (node (lf 1302673) (lf 819749699509993516) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 9150548925446248644652) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 5903588682303826657288) (lf 14966972615) (lf 14966972615)) (lf 1958119)) (node (node (lf 47832446984211) (lf 981890281211904064) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015911276699) (lf 7896071256936496496698) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976533143) (lf 828755799051681800) (lf 122609976533143) (lf 122609976533143)) (lf 1007709)) (node (node (lf 4228112411) (lf 1035945568885194763) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 9150566950839874437184) (lf 55531042054213) (lf 55531042054213)) (node (lf 1826911) (lf 5682272796012252938260) (lf 1826911) (lf 1826911)) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3539315) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 9150611967044938924060) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 9150639019429028773972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121000009) (lf 828759099599880230) (lf 8121000009) (lf 8121000009))) (node (node (lf 3288473613) (lf 1053936879865249836) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 9150422830154240180278) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 7305577260705321746440) (lf 123709085556881) (lf 123709085556881)) (lf 15839396016)) (node (node (lf 1220745) (lf 981894678989979720) (lf 1220745) (lf 1220745)) (node (lf 35738356211743) (lf 8486421110491804434490) (lf 35738356211743) (lf 35738356211743)) (node (lf 2040021) (lf 1071957875511640072) (lf 2040021) (lf 2040021)) (lf 135255903944894)) (node (node (lf 53330676293649) (lf 1035951066443415563) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747289221) (lf 7896161336625625464904) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038159) (lf 891813891221798932) (lf 14967038159) (lf 14967038159)) (lf 3375425))) (node (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 33538124898341) (lf 9150422824656682041388) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301387) (lf 9150621008329054142554) (lf 121510062301387) (lf 121510062301387)) (node (lf 129207851638955) (lf 8191264187117543702566) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7674638256168252833928) (lf 981884783385329718) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 30239992635415) (lf 7896125297933001785398) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698602707) (lf 828747002958528520) (lf 14698602707) (lf 14698602707)) (lf 2023603)) (node (node (lf 102814874558611) (lf 963882479503720524) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 9150620990736868098106) (lf 1581121) (lf 1581121)) (node (lf 121510733373595) (lf 7010429357724455305228) (lf 121510733373595) (lf 121510733373595)) (lf 3195149)) (node (node (lf 8265006124671624773776) (lf 1117019159478976523) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768226848774) (lf 8412724213885960978504) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101206689) (lf 6125039693076896153626) (lf 15101206689) (lf 15101206689)) (lf 3490125)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8043645193033766928412) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 8412697194487219961932) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778806341) (lf 891813891624452122) (lf 6778806341) (lf 6778806341))) (node (node (lf 112710479093893) (lf 981870490002604060) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 8412634126500250615852) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 747685507328426016) (lf 5302214727) (lf 5302214727)) (lf 15906676941)) (node (node (lf 10537312403) (lf 1026922978950807610) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 8412697182392592056374) (lf 16711688377) (lf 16711688377)) (node (lf 47834326425623) (lf 7674584199774221926408) (lf 47834326425623) (lf 47834326425623)) (lf 2023607)) (node (node (lf 88521223397517) (lf 1035944471588290644) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 8043735284817523802176) (lf 14161584323) (lf 14161584323)) (node (lf 6241755165) (lf 7305658327697637818380) (lf 6241755165) (lf 6241755165)) (lf 3244315))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 8043735265026314502172) (lf 3288653833) (lf 3288653833)) (node (lf 113813212455107) (lf 8265123246295321624660) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108016365720846534) (lf 828753601907441700) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433739) (lf 900814492802809900) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 9150566939844758159404) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412361) (lf 7231754255613330292744) (lf 53331750412361) (lf 53331750412361)) (lf 1958063)) (node (node (lf 14429642899) (lf 1035933474257109003) (lf 14429642899) (lf 14429642899)) (node (lf 104466155454618) (lf 9150449853951027707962) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711868629) (lf 828759097586614280) (lf 16711868629) (lf 16711868629)) (lf 761917)) (node (node (lf 12819112095) (lf 1008926172627337306) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342723) (lf 8486529200181396406336) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690001951) (lf 7010456383720266088468) (lf 53332690001951) (lf 53332690001951)) (lf 3359031))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 7527091331768779194412) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 9150593984532266614870) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 891813892429758502) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 837769595309211702) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 8412580088802280210486) (lf 1466531) (lf 1466531)) (node (lf 15101206673) (lf 8781316786604770230280) (lf 15101206673) (lf 15101206673)) (lf 974947)) (node (node (lf 1515657) (lf 1008916277022687304) (lf 1515657) (lf 1515657)) (node (lf 12953575611) (lf 8412679170193105797178) (lf 12953575611) (lf 12953575611)) (node (lf 2040009) (lf 7305793433487435923464) (lf 2040009) (lf 2040009)) (lf 3260675)) (node (node (lf 123705863954589) (lf 1117015862219309152) (lf 123705863954589) (lf 123705863954589)) (node (lf 7822338331541218279556) (lf 8486457146985404858440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332689952801) (lf 828747003898052630) (lf 53332689952801) (lf 53332689952801)) (lf 3522881))) (node (node (node (lf 614411) (lf 112159246352395) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 8486367059599694495788) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 9150612004428334268512) (lf 130305886871749) (lf 130305886871749)) (node (lf 1062978719843958954) (lf 909828291207708714) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5570224147) (lf 1035927976698888203) (lf 5570224147) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 8633995060882726027318) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569875) (lf 6051252706886319079432) (lf 14698569875) (lf 14698569875)) (lf 135255098540210)) (node (node (lf 120409073901723) (lf 1008918476045942860) (lf 120409073901723) (lf 120409073901723)) (node (lf 11806208975238779502624) (lf 7896107289032050409536) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 120410684874907) (lf 6125012663782550487052) (lf 120410684874907) (lf 120410684874907)) (lf 3244303)) (node (node (lf 11476967587) (lf 6862963500321660567580) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 8486529204579442917448) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181475939) (lf 7305631313796454940698) (lf 7181475939) (lf 7181475939)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 3691372583) (lf 7822320292945868685340) (lf 3691372583) (lf 3691372583)) (node (lf 14027399367) (lf 8486511192379956658252) (lf 14027399367) (lf 14027399367)) (node (lf 129757741859012) (lf 6125057710773940551712) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 7527046280383705464964) (lf 1026906486276390940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 7896161321232462676012) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 936839990213214246) (lf 7449731143) (lf 7449731143)) (lf 61030076833871)) (node (node (lf 14295474325) (lf 1116994971229945914) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 9150593966940080570422) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038151) (lf 828753600028393480) (lf 14967038151) (lf 14967038151)) (lf 2039929)) (node (node (lf 720662262378037388) (lf 1053958870366240852) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 9150539929242110165056) (lf 15235342531) (lf 15235342531)) (node (lf 14832853149) (lf 828755799320117260) (lf 14832853149) (lf 14832853149)) (lf 3440925))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1409392645) (lf 1409392645)) (node (lf 303113) (lf 9150548916650155622428) (lf 303113) (lf 303113)) (node (lf 129207314784459) (lf 8412724220483030745172) (lf 129207314784459) (lf 129207314784459)) (node (lf 1108016365720617126) (lf 8191102056431446442020) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695879) (lf 954857688331354156) (lf 1695879) (lf 1695879)) (node (lf 4362477585) (lf 8486529189186280128556) (lf 4362477585) (lf 4362477585)) (node (lf 12396644407632502292496) (lf 8190984947447971807240) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16040960209)) (node (node (lf 10134659209) (lf 1116998269764829248) (lf 10134659209) (lf 10134659209)) (node (lf 4094124077) (lf 8043681238323460374586) (lf 4094124077) (lf 4094124077)) (node (lf 1843415) (lf 7453277314084833198088) (lf 1843415) (lf 1843415)) (lf 16577847519)) (node (node (lf 14966579355) (lf 1035947770391609434) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 9150639008433912496192) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025195679) (lf 828750302298767380) (lf 123710025195679) (lf 123710025195679)) (lf 3522871))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 8412535047308448284716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 9150621006130030886998) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076604459) (lf 1071957877524906022) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 900819990092513334) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 7896107283534492270646) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 828744803935240200) (lf 6107603027) (lf 6107603027)) (lf 1007699)) (node (node (lf 32437539397651) (lf 1026930675532202056) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953575599) (lf 9150566947541339553850) (lf 12953575599) (lf 12953575599)) (node (lf 104576584825608357357961290) (lf 8781532959386884407304) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3514795)) (node (node (lf 15100813469) (lf 1053967666190827620) (lf 15100813469) (lf 15100813469)) (node (lf 8412670172896167501956) (lf 8486466154184659615816) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1585320401323032608) (lf 828753600967917590) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3211591))) (node (node (node (lf 1663115) (lf 774704907143184412) (lf 1663115) (lf 1663115)) (node (lf 90673421238057828838834188) (lf 7822320301741961707564) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 9150621013826612281444) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742797) (lf 1071957878195994672) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013723795) (lf 1116992772206690358) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 8265096208204882935862) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262509879364) (lf 828750301493461000) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2023543)) (node (node (lf 8043618172539944263818) (lf 1035940073810214988) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691323553) (lf 8486403099391829803072) (lf 106115691323553) (lf 106115691323553)) (node (lf 990912328639266970) (lf 7231817308207136849932) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178773)) (node (node (lf 12013854883) (lf 8633850931400998748188) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 9150620998433449492552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504023779) (lf 828753601236353050) (lf 15504023779) (lf 15504023779)) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 8412616103305648078876) (lf 127005875298467) (lf 127005875298467)) (node (lf 936859236700815496) (lf 8634103159368411021388) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 129757741613220) (lf 7453232291282698944544) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 647215) (lf 1053928084040663068) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 8634031084182186917932) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 107764488560708) (lf 16040730831) (lf 16040730831)) (lf 16040943847)) (node (node (lf 117108525670533) (lf 918839886160166976) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550600218) (lf 8634112154473037873206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577650839) (lf 7453232278088559411208) (lf 16577650839) (lf 16577650839)) (lf 1007723)) (node (node (lf 990879889489035404) (lf 1008923973335646294) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 9150548936441364922432) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 855785093665898508) (lf 14832804045) (lf 14832804045)) (lf 3211553))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 8412724189696705167388) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 8486529211176512684116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 843877) (lf 828755801064947750) (lf 843877) (lf 843877))) (node (node (lf 7600842271574581133446) (lf 1008900883859898412) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 9150620983040286703660) (lf 12953460909) (lf 12953460909)) (node (lf 15101206735) (lf 6124985639985762959368) (lf 15101206735) (lf 15101206735)) (lf 15973843152)) (node (node (lf 1319063) (lf 954873081225707592) (lf 1319063) (lf 1319063)) (node (lf 4094009373) (lf 8633977048683239768122) (lf 4094009373) (lf 4094009373)) (node (lf 15101239497) (lf 891813890416492552) (lf 15101239497) (lf 15101239497)) (lf 16510730462)) (node (node (lf 1318945) (lf 1117012563684425818) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 8412634141893413404744) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070935) (lf 6494001592850987663380) (lf 14967070935) (lf 14967070935)) (lf 3473723))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 7379535393577343860780) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 9150593986731289870426) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288167125515646877738) (lf 7453367402570055188518) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14026940553) (lf 954863185621057590) (lf 14026940553) (lf 14026940553)) (node (lf 12349489316) (lf 8486403093894271664182) (lf 12349489316) (lf 12349489316)) (node (lf 14430150867) (lf 7674521149379438624776) (lf 14430150867) (lf 14430150867)) (lf 679987)) (node (node (lf 85232590957989897410068490) (lf 1117002667811340360) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325087) (lf 8486529196882861523002) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825607806998102042) (lf 8781541966586139164680) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211529)) (node (node (lf 12953329809) (lf 1053968765702455398) (lf 12953329809) (lf 12953329809)) (node (lf 56630687899719) (lf 8412697192288196706376) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321377) (lf 855785094336987158) (lf 15101321377) (lf 15101321377)) (lf 3195211))) (node (node (node (lf 42334217805837) (lf 864776899690758172) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 8412616112101741101100) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 792708309462679560) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 891820490707484740) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 900822189384204346) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 9150539923744552026166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509764628) (lf 7453205256490795139080) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 7986798679)) (node (node (lf 18143888236565) (lf 1053954472319729740) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624206496) (lf 7896125303430559924288) (lf 106115624206496) (lf 106115624206496)) (node (lf 6241869909) (lf 6272613637970259607564) (lf 6241869909) (lf 6241869909)) (lf 3326229)) (node (node (lf 1351717) (lf 9150404801462079504412) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 8412670172889455689804) (lf 1646665) (lf 1646665)) (node (lf 15772475619) (lf 7674593216869081333786) (lf 15772475619) (lf 15772475619)) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 9150422815860589019164) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 8412679180088710447180) (lf 44535120453641) (lf 44535120453641)) (node (lf 8634112179769926238370) (lf 828759098794573850) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293082253) (lf 954848891969896476) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 7896125292435443646508) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 765696606900404250) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941733) (lf 999907981276201030) (lf 1941733) (lf 1941733))) (node (node (lf 1243039678521843716) (lf 981886982408585274) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16711622839) (lf 8634040096878999814198) (lf 16711622839) (lf 16711622839)) (node (lf 990909030104334484) (lf 6493992579054663139336) (lf 990909030104334484) (lf 990909030104334484)) (lf 16712130743)) (node (node (lf 85837127663781805736280076) (lf 1008922873824018516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5033746499) (lf 8633995066380284166208) (lf 5033746499) (lf 5033746499)) (node (lf 6510321693) (lf 6494001588452941152268) (lf 6510321693) (lf 6510321693)) (lf 3326231))) (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 8265060165114212745244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 8265105231896812109908) (lf 58829979623499) (lf 58829979623499)) (node (lf 61029808136231) (lf 891813892027105312) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 837764098019508268) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 8265123224305089069100) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 6124949611188743929864) (lf 16040714439) (lf 16040714439)) (lf 16040911055)) (node (node (lf 10256632915856606773254) (lf 1008911878976176192) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 8412580091001303466042) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798001593970114710) (lf 7010528434717234380808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007677)) (node (node (lf 6375596059) (lf 1117010364392734806) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 8412724209487914467392) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690034775) (lf 6125012668180596998164) (lf 53332690034775) (lf 53332690034775)) (lf 3440941))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 129204361732267) (lf 9150620974244193681436) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 8265123247394833252438) (lf 1679437) (lf 1679437)) (node (lf 991333) (lf 7305703377987562766374) (lf 991333) (lf 991333))) (node (node (lf 5435957261) (lf 1053936880133685292) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 7896071254737473241142) (lf 3959873587) (lf 3959873587)) (node (lf 14027432081) (lf 7453151213295266594824) (lf 14027432081) (lf 14027432081)) (lf 958563)) (node (node (lf 1515669) (lf 981894675969933323) (lf 1515669) (lf 1515669)) (node (lf 34638576148527) (lf 9150503897146556252218) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711950537) (lf 7231979435594699227144) (lf 16711950537) (lf 16711950537)) (lf 3162371)) (node (node (lf 10625756950164884652048) (lf 1035951068926492768) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311429) (lf 8043735289215570313288) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967038111) (lf 7674737328758622568468) (lf 14967038111) (lf 14967038111)) (lf 3408193))) (node (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 7379562415175108132908) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 9150639022727563657306) (lf 130306155323595) (lf 130306155323595)) (node (lf 1071986469458690250) (lf 828759099868315690) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1543675923) (lf 981884783653765174) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 8265060179407863906358) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 7010456377123196321800) (lf 14430134467) (lf 14430134467)) (lf 1859795)) (node (node (lf 120407060603027) (lf 981896878013235276) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738221944865) (lf 9150639005135377612858) (lf 35738221944865) (lf 35738221944865)) (node (lf 122610245066955) (lf 7305577262904345001996) (lf 122610245066955) (lf 122610245066955)) (lf 3244301)) (node (node (lf 2617548835) (lf 1117019160754192486) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 8486511190180933402696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976714698912) (lf 6272613645666841002010) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 8412580074508629049372) (lf 15369281669) (lf 15369281669)) (node (lf 4899512329) (lf 8634058123372137234508) (lf 4899512329) (lf 4899512329)) (node (lf 7315693637) (lf 909828290133966874) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 1008892087498440732) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 8486421102795223040044) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 101165808181280) (lf 6375989323) (lf 6375989323)) (lf 15906676909)) (node (node (lf 117108525670547) (lf 1035930175722176523) (lf 117108525670547) (lf 117108525670547)) (node (lf 2039993) (lf 8634058111277509328950) (lf 2039993) (lf 2039993)) (node (lf 52232641372183) (lf 8191093033839028895752) (lf 52232641372183) (lf 52232641372183)) (lf 16577781975)) (node (node (lf 121506572230805) (lf 1035944469373550603) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 8265096213702441074752) (lf 15235326147) (lf 15235326147)) (node (lf 15101305051) (lf 7453232280287582666764) (lf 15101305051) (lf 15101305051)) (lf 3277083))) (node (node (node (lf 872488965) (lf 3539307) (lf 872488965) (lf 872488965)) (node (lf 401447) (lf 8265096193911231774748) (lf 401447) (lf 401447)) (node (lf 120410416455883) (lf 8412697198885266473044) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108016365720846502) (lf 7305658340891777351716) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695883) (lf 918828891043889196) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 8412724198492798189612) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 7305541231908302716936) (lf 53331750395977) (lf 53331750395977)) (lf 16040943847)) (node (node (lf 14429905047) (lf 1035933476740448320) (lf 14429905047) (lf 14429905047)) (node (lf 104466155389082) (lf 7527172404258653405242) (lf 104466155389082) (lf 104466155389082)) (node (lf 1761493) (lf 7010555456314998652936) (lf 1761493) (lf 1761493)) (lf 14020074998952721350716)) (node (node (lf 14966595743) (lf 1026940570868416602) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853827) (lf 8634103152771341254720) (lf 117111478853827) (lf 117111478853827)) (node (lf 12913148743045081579550) (lf 7305604288900155785236) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408183))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 7822239236948668891180) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551710789) (lf 8486529212276024311894) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930565173323) (lf 909828290939273254) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 5436219409) (lf 837769595577647158) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 9150449851752004452406) (lf 1466515) (lf 1466515)) (node (lf 8265082710607389065360) (lf 5903633718300100444168) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 974931)) (node (node (lf 828750302433935496) (lf 1026930672914726919) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691372719) (lf 9150548933142830039098) (lf 106115691372719) (lf 106115691372719)) (node (lf 1117015867253227720) (lf 7453367386077380771848) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3293443)) (node (node (lf 12953329823) (lf 1035953267681312868) (lf 12953329823) (lf 12953329823)) (node (lf 8412634141899923931268) (lf 8634031099575349706824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348688) (lf 6125039690877872898070) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3547567))) (node (node (node (lf 1155211) (lf 123154362793995) (lf 1155211) (lf 1155211)) (node (lf 33538124849165) (lf 8633941012189639344172) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 9150621011627589025888) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071985919098699946) (lf 8781541985277836836906) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10403094675) (lf 1035927979182309430) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 9150503894947532996662) (lf 105015777091751) (lf 105015777091751)) (node (lf 8043744303020015894674) (lf 6125039683181291503624) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 991349)) (node (node (lf 120409073868947) (lf 1026932874287022156) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441187618913386528) (lf 8043681241621995257920) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 999920078253867210) (lf 6272586616372495335436) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260687)) (node (node (lf 12013838499) (lf 7084324429206577840156) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 8634103157169387765832) (lf 127007486173379) (lf 127007486173379)) (node (lf 7181492323) (lf 828752501724708890) (lf 7181492323) (lf 7181492323)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 6912663591) (lf 7896107269240841109532) (lf 6912663591) (lf 6912663591)) (node (lf 114912455614601) (lf 8634085144969901506636) (lf 114912455614601) (lf 114912455614601)) (node (lf 129757741858980) (lf 6494001599448057430048) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 7527046286980976582794) (lf 1035913685262712860) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 8043735273822407524396) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1071947979034574886) (lf 14027448523) (lf 14027448523)) (lf 61030076833839)) (node (node (lf 1220741) (lf 1116994971498381370) (lf 1220741) (lf 1220741)) (node (lf 32439015923739) (lf 8486529194683838267446) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577716439) (lf 7010510420318724866056) (lf 16577716439) (lf 16577716439)) (lf 206716307161204)) (node (node (lf 990879889489084564) (lf 1117009264881107028) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161633475) (lf 8043744292016778559552) (lf 14161633475) (lf 14161633475)) (node (lf 15101305045) (lf 7231889365801174908940) (lf 15101305045) (lf 15101305045)) (lf 3473693))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 401417) (lf 8265123215508996046876) (lf 401417) (lf 401417)) (node (lf 129206509461699) (lf 8486511196778003169364) (lf 129206509461699) (lf 129206509461699)) (node (lf 9076870067985174806694) (lf 6494019616045590200356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433759) (lf 963864887317676076) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 8634103141776224976940) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573325) (lf 5534689829625983565832) (lf 123709085573325) (lf 123709085573325)) (lf 16040960177)) (node (node (lf 12416376981) (lf 1116998270033264704) (lf 12416376981) (lf 12416376981)) (node (lf 4094124061) (lf 8265042167208377647162) (lf 4094124061) (lf 4094124061)) (node (lf 16711868617) (lf 7674638242969750470664) (lf 16711868617) (lf 16711868617)) (lf 16577847487)) (node (node (lf 12819095703) (lf 1053962168632688730) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 7822338331533634011208) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321431) (lf 7010483405318030360596) (lf 15101321431) (lf 15101321431)) (lf 3359035))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 8633913991695816810634) (lf 8633895976193365557292) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 9150639020528540401750) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261609034) (lf 7305766428382346068006) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14026940557) (lf 900819990360948790) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 8043681236124437119030) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 7010438362724686807048) (lf 6107619411) (lf 6107619411)) (lf 1007667)) (node (node (lf 50031738724379) (lf 1035937874518523976) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575583) (lf 8412724206189379584058) (lf 12953575583) (lf 12953575583)) (node (lf 104576584825608357357961242) (lf 7453376393276635529224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3547567)) (node (node (lf 106113677893777) (lf 1053967666459263076) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 8634040106774604464200) (lf 1630279) (lf 1630279)) (node (lf 15101321437) (lf 7010510428015306260502) (lf 15101321437) (lf 15101321437)) (lf 3227975))) (node (node (node (lf 1155085) (lf 819740903148535836) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 7896107278036934131756) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 9150639028225121796196) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742765) (lf 882809992917844030) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013756563) (lf 1116992772475125814) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 8412670160794827784246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509879316) (lf 7010483398720960593928) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8121147495)) (node (node (lf 8043618171440365453450) (lf 1053954470104891399) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 869299194036617376) (lf 8633977051981774651456) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 999919527894007962) (lf 7305604284502109274124) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195157)) (node (node (lf 15235080355) (lf 9150359765465805717532) (lf 15235080355) (lf 15235080355)) (node (lf 8486466154191170060422) (lf 9150639012831959007304) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772459235) (lf 7010510430214329516058) (lf 15772459235) (lf 15772459235)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 8486403079600620503068) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 9150611993433217990732) (lf 1663051) (lf 1663051)) (node (lf 7986864231) (lf 7674593220167616217120) (lf 7986864231) (lf 7986864231))) (node (node (lf 81605370723245044590002182) (lf 1116978478555529244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 9150539918246993887276) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 5460866824533992112136) (lf 13893198023) (lf 13893198023)) (lf 1958123)) (node (node (lf 14295474325) (lf 918839886428602432) (lf 14295474325) (lf 14295474325)) (node (lf 94905178115550791936065562) (lf 9150620988537844842550) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976631495) (lf 7674593206973476683784) (lf 122609976631495) (lf 122609976631495)) (lf 1007707)) (node (node (lf 2214846487) (lf 1026938371845161046) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128323) (lf 8265123235300205346880) (lf 46734412128323) (lf 46734412128323)) (node (lf 14832803997) (lf 882806691430170636) (lf 14832803997) (lf 14832803997)) (lf 3244321))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 9150593952646429409308) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634004080183119200394) (lf 8634103163766457532500) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121016393) (lf 7010528451209908797478) (lf 8121016393) (lf 8121016393))) (node (node (lf 1187857) (lf 1026915282369413164) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 9150638997438796218412) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 6493920521460625080328) (lf 123709085556937) (lf 123709085556937)) (lf 15973843120)) (node (node (lf 1515671) (lf 954873081494143048) (lf 1515671) (lf 1515671)) (node (lf 1564735) (lf 9150485882748046737466) (lf 1564735) (lf 1564735)) (node (lf 16711950549) (lf 909828288926007304) (lf 16711950549) (lf 16711950549)) (lf 16510730430)) (node (node (lf 35736342749213) (lf 1026943869403299936) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377215173) (lf 8486421118188385828936) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610245099679) (lf 7305658332095684329492) (lf 122610245099679) (lf 122610245099679)) (lf 3506491))) (node (node (node (lf 13490004101) (lf 3441021) (lf 13490004101) (lf 13490004101)) (node (lf 33538393350187) (lf 8264979109117012951084) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344827939107644646129676) (lf 8486529214475047567450) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407546245291) (lf 7674728331454972461094) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879587985) (lf 954863185889493046) (lf 11879587985) (lf 11879587985)) (node (lf 12349489300) (lf 8633977046484216512566) (lf 12349489300) (lf 12349489300)) (node (lf 14698586323) (lf 5903651732698609958920) (lf 14698586323) (lf 14698586323)) (lf 111830139851395718072385586)) (node (node (lf 87421711769747) (lf 1117002668079775816) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292335) (lf 8634103149472806371386) (lf 12819292335) (lf 12819292335)) (node (lf 122610379350227) (lf 7674755336560062316552) (lf 122610379350227) (lf 122610379350227)) (lf 3227913)) (node (node (lf 15100813457) (lf 1053968763756265483) (lf 15100813457) (lf 15100813457)) (node (lf 56630687948871) (lf 8486484168583169130568) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025113761) (lf 882806692101259286) (lf 123710025113761) (lf 123710025113761)) (lf 3342667))) (node (node (node (lf 80999653353768227677749252) (lf 900805696441352220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 8486403088396713525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 891787500862357512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941739) (lf 936856486981271620) (lf 1941739) (lf 1941739))) (node (node (lf 46731190509587) (lf 918836587625283642) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 8043744286519220420662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 7674566185375712411656) (lf 117112149942421) (lf 117112149942421)) (lf 7986798647)) (node (node (lf 18143888236557) (lf 1117004866834595916) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115221553312) (lf 8043699256020504772672) (lf 106115221553312) (lf 106115221553312)) (node (lf 6241869901) (lf 828750301761896460) (lf 6241869901) (lf 6241869901)) (lf 3162391)) (node (node (lf 3020202019) (lf 7084387479601361141788) (lf 3020202019) (lf 3020202019)) (node (lf 44535120453701) (lf 8486457149184428113996) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007363) (lf 8781397861293667696666) (lf 15504007363) (lf 15504007363)) (lf 3440987))))) (node (node (node (node (node (lf 155659) (lf 3244383) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 7379562406379015110684) (lf 11611185285) (lf 11611185285)) (node (lf 4899528713) (lf 9150548943038434689100) (lf 4899528713) (lf 4899528713)) (node (lf 1876069) (lf 855785094605422618) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 954848892238331932) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 8043699245025388494892) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 101165405478938) (lf 5436465227) (lf 5436465227)) (node (lf 1941709) (lf 7674737355146901635140) (lf 1941709) (lf 1941709))) (node (node (lf 10537312403) (lf 981886982677020730) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 9150548930943806783542) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 828752500516749320) (lf 1761367) (lf 1761367)) (lf 2023655)) (node (node (lf 85837127663780156267462668) (lf 1008922874092453972) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13356277955) (lf 9150503900445091135552) (lf 13356277955) (lf 13356277955)) (node (lf 6241820749) (lf 828753600296828940) (lf 6241820749) (lf 6241820749)) (lf 3162395))) (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8412634117704157593628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 8412679184486756958292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526599) (lf 6272640672762163413028) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 864785695783780396) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 8412697176895033917484) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 6493884492663606050824) (lf 16040845519) (lf 16040845519)) (lf 16040911023)) (node (node (lf 10256777031044682629126) (lf 1026926277485690944) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 102816351084699) (lf 8486367067296275890234) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101255893) (lf 7305676339897124077576) (lf 15101255893) (lf 15101255893)) (lf 893021)) (node (node (lf 4228112407) (lf 1117010364661170262) (lf 4228112407) (lf 4228112407)) (node (lf 46734412128261) (lf 8634085138372831739968) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332690034767) (lf 6272586620770541846548) (lf 53332690034767) (lf 53332690034767)) (lf 3457325))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 102815948431523) (lf 9150638988642703196188) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 8412697199984778100822) (lf 44535388921925) (lf 44535388921925)) (node (lf 827465) (lf 7453277330577507614758) (lf 827465) (lf 827465))) (node (node (lf 2214731785) (lf 1116987274648551468) (lf 2214731785) (lf 2214731785)) (node (lf 1499315) (lf 8043645207327418089526) (lf 1499315) (lf 1499315)) (node (lf 15101206729) (lf 7674512142180183867400) (lf 15101206729) (lf 15101206729)) (lf 958547)) (node (node (lf 12416458889) (lf 981894679258415176) (lf 12416458889) (lf 12416458889)) (node (lf 106115691405487) (lf 8265096210403906191418) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843401) (lf 7305766411889671651336) (lf 1843401) (lf 1843401)) (lf 3195139)) (node (node (lf 10805829789) (lf 1053965467436007520) (lf 10805829789) (lf 10805829789)) (node (lf 125908377182341) (lf 8265096218100487585864) (lf 125908377182341) (lf 125908377182341)) (node (lf 8265145767599913156766) (lf 8191246162823429537812) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440961))) (node (node (node (lf 221195) (lf 100064886702087) (lf 221195) (lf 221195)) (node (lf 33538124898317) (lf 7896071249239915102252) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724082829) (lf 8486529217773582450784) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986469458690218) (lf 7231916403891613597738) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812111379) (lf 1008906381418037302) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 8412634131997808754742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134419) (lf 7305604282303086018568) (lf 14430134419) (lf 14430134419)) (lf 1859763)) (node (node (lf 120409073885339) (lf 981896878281670732) (lf 120409073885339) (lf 120409073885339)) (node (lf 1441187619047702576) (lf 7527172407557188288576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122610245066907) (lf 5682272791614206427148) (lf 122610245066907) (lf 122610245066907)) (lf 3162383)) (node (node (lf 2886000675) (lf 1117021359509012586) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 8634085142770878251080) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859683) (lf 828750302701420570) (lf 1859683) (lf 1859683)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 9150449837458353291292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416009) (lf 9150566957436944203852) (lf 5436416009) (lf 5436416009)) (node (lf 107598678076771388835266596) (lf 936849887898239002) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 6346382602072256233604) (lf 1008892087766876188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 8633995055385167888428) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 855775196920397862) (lf 7449731147) (lf 7449731147)) (lf 15906480301)) (node (node (lf 14295408787) (lf 1035930178205564986) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 9150566945342316298294) (lf 1531963) (lf 1531963)) (node (lf 12618104422856248672326) (lf 6272640657369000624136) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16577781943)) (node (node (lf 121506572230797) (lf 1035944471856726100) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 8412670166292385923136) (lf 13624729795) (lf 13624729795)) (node (lf 14832853205) (lf 8191102043237306908684) (lf 14832853205) (lf 14832853205)) (lf 3375389))) (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (node (lf 319497) (lf 8412670146501176623132) (lf 319497) (lf 319497)) (node (lf 120410282221763) (lf 8634058127770183745620) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071983720075411622) (lf 7453232293481722200100) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302663) (lf 918828891312324652) (lf 1302663) (lf 1302663)) (node (lf 4362477613) (lf 8634085127377715462188) (lf 4362477613) (lf 4362477613)) (node (lf 53331750363153) (lf 7453115184498247565320) (lf 53331750363153) (lf 53331750363153)) (lf 16040943823)) (node (node (lf 7896026205551422750854) (lf 1053947874981527616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 102816283967642) (lf 7822320309438543102010) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101255881) (lf 7231916385199915925512) (lf 15101255881) (lf 15101255881)) (lf 1941725)) (node (node (lf 10671579287) (lf 1026940571136852058) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 9150611986836148224064) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025195735) (lf 6125039689778361270292) (lf 123710025195735) (lf 123710025195735)) (lf 3424567))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 8043600165833586163756) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 8634103164865969160278) (lf 42336231399437) (lf 42336231399437)) (node (lf 59930565173291) (lf 936849888703545382) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 9731940489) (lf 864791193073483830) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 7527172402059630149686) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 6124994647185017716744) (lf 1728595) (lf 1728595)) (lf 974899)) (node (node (lf 1269787) (lf 1026930675263766600) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 8412697184591615311930) (lf 106115691372703) (lf 106115691372703)) (node (lf 1794139) (lf 7674728314962298044424) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 10805813393) (lf 1035953265466703883) (lf 10805813393) (lf 10805813393)) (node (lf 8412670170696942895236) (lf 9150539933640156676168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348640) (lf 828750302432985110) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3178821))) (node (node (node (lf 1269899) (lf 126452897726475) (lf 1269899) (lf 1269899)) (node (lf 90673421238059478307651620) (lf 9150449846254446313516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301381) (lf 9150639026026098540640) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 891813893100847152) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 1053942377423388726) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 7896161326730020814902) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 6272613635771236352008) (lf 1744981) (lf 1744981)) (lf 958565)) (node (node (lf 6862900449933387776138) (lf 1026932874555457612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389105) (lf 8265042170506912530496) (lf 106115691389105) (lf 106115691389105)) (node (lf 999920078253867162) (lf 828747003226963980) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293455)) (node (node (lf 15235063971) (lf 7379472334386467536924) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 9150611991234194735176) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913024035) (lf 6272640667264605274138) (lf 6913024035) (lf 6913024035)) (lf 3424597)))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 1138823) (lf 1138823)) (node (lf 30239724199971) (lf 8043681221830785957916) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027399365) (lf 9150593979034708475980) (lf 14027399365) (lf 14027399365)) (node (lf 125909249589412) (lf 828753601639006240) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7527046286980775231620) (lf 1035913683047514123) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 8265096202707324796972) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 101166479220778) (lf 14027448519) (lf 14027448519)) (lf 1648378493627121710)) (node (node (lf 1745045) (lf 900825487650652224) (lf 1745045) (lf 1745045)) (node (lf 94905178124558541550665770) (lf 8634103147273783115830) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967038103) (lf 7231871349203642138632) (lf 14967038103) (lf 14967038103)) (lf 16712130745)) (node (node (lf 990879889489084556) (lf 1117009265149542484) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235375299) (lf 8412679173491640680512) (lf 15235375299) (lf 15235375299)) (node (lf 15101305037) (lf 7453250294686092181516) (lf 15101305037) (lf 15101305037)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 8412697168098940895260) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 8634085149367948017748) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121016421) (lf 828755800930730020) (lf 8121016421) (lf 8121016421))) (node (node (lf 1695903) (lf 981879285827190828) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 9150611975841031946284) (lf 12953460911) (lf 12953460911)) (node (lf 14027448525) (lf 5682263782215928414216) (lf 14027448525) (lf 14027448525)) (lf 16040730801)) (node (node (lf 1237141) (lf 918844284206678088) (lf 1237141) (lf 1237141)) (node (lf 4362575917) (lf 8412616119798322495546) (lf 4362575917) (lf 4362575917)) (node (lf 1761481) (lf 8191147077034557440008) (lf 1761481) (lf 1761481)) (lf 16577716415)) (node (node (lf 14966841503) (lf 1053962168901124186) (lf 14966841503) (lf 14966841503)) (node (lf 117111747322053) (lf 8043699260418551283784) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321423) (lf 7305631310497920057364) (lf 15101321423) (lf 15101321423)) (lf 3391803))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (node (lf 8633913990596238000266) (lf 9150404810258172526636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 8412724223781565628506) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288176133265261609002) (lf 7453340380972290916390) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10805715081) (lf 918834388602028086) (lf 10805715081) (lf 10805715081)) (node (lf 12013838485) (lf 8265042165009354391606) (lf 12013838485) (lf 12013838485)) (node (lf 5839151171) (lf 7231799291609604079624) (lf 5839151171) (lf 5839151171)) (lf 811091)) (node (node (lf 85231410240267290920763402) (lf 1035937874786959432) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325111) (lf 8634085135074296856634) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 7674737322161552801800) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3383707)) (node (node (lf 123705863938193) (lf 1117018060974129252) (lf 123705863938193) (lf 123705863938193)) (node (lf 47833655337027) (lf 9150548940839411433544) (lf 47833655337027) (lf 47833655337027)) (node (lf 123710025212113) (lf 7305658333195195957270) (lf 123710025212113) (lf 123710025212113)) (lf 3260743))) (node (node (node (lf 42334217707533) (lf 819740903416971292) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292645) (lf 8043681230626878980140) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 9150639029324633423974) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 891817192172601406) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161240211) (lf 864793392365174842) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 8486457137089800208438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308434414017740820) (lf 7231844327605877866504) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8121147479)) (node (node (lf 8043618172539877081226) (lf 1053954472051294284) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115624272048) (lf 9150485886046581620800) (lf 106115624272048) (lf 106115624272048)) (node (lf 1810525) (lf 7453178237092054122508) (lf 1810525) (lf 1810525)) (lf 3227925)) (node (node (lf 12013887651) (lf 7379517370382741323804) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 8043735291414593568844) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369789635) (lf 7305658335394219212826) (lf 15369789635) (lf 15369789635)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3506533) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 8633977032190565351452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829174317131) (lf 8634112166567665778764) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449927751) (lf 8191102054232423186464) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187979) (lf 1116978478823964700) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 8043744281021662281772) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 5534653800828964536328) (lf 14966972619) (lf 14966972619)) (lf 16040943823)) (node (node (lf 14295408773) (lf 954868683179196480) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124557991190806554) (lf 9150639002936354357302) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122609976631447) (lf 8191102041038283653128) (lf 122609976631447) (lf 122609976631447)) (lf 1007675)) (node (node (lf 6375612447) (lf 1026938372113596502) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 8412697187890150195264) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 909828289194442764) (lf 14832738461) (lf 14832738461)) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3473779) (lf 13221601413) (lf 13221601413)) (node (lf 58827831861283) (lf 8486529180390187106332) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478226456714) (lf 9150611997831264501844) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 991335) (lf 7305676356389798494246) (lf 991335) (lf 991335))) (node (node (lf 1140957193) (lf 1035922479140667403) (lf 1140957193) (lf 1140957193)) (node (lf 12953460881) (lf 7379535399074901999670) (lf 12953460881) (lf 12953460881)) (node (lf 14027432137) (lf 828743704423596040) (lf 14027432137) (lf 14027432137)) (lf 130857723101360)) (node (node (lf 1319061) (lf 963880280480464968) (lf 1319061) (lf 1319061)) (node (lf 35738356244535) (lf 8265060181606887161914) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843413) (lf 936849886690279432) (lf 1843413) (lf 1843413)) (lf 16510599358)) (node (node (lf 53330676293663) (lf 1026943869671735392) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907571875973) (lf 8633995070778330677320) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967070927) (lf 7453232284685629177876) (lf 14967070927) (lf 14967070927)) (lf 3522875))) (node (node (node (lf 13490069641) (lf 3473789) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131661) (lf 8412553061706957799468) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 8634103167064992415834) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407411962059) (lf 7453376409769309945894) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14027071633) (lf 963870384875814966) (lf 14027071633) (lf 14027071633)) (node (lf 11946721428) (lf 9150485880549023481910) (lf 11946721428) (lf 11946721428)) (node (lf 14295916739) (lf 6125012661583527231496) (lf 14295916739) (lf 14295916739)) (lf 2023651)) (node (node (lf 102815008792731) (lf 954875280248963148) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292319) (lf 9150611983537613340730) (lf 12819292319) (lf 12819292319)) (node (lf 122610379350219) (lf 6124985642184786214924) (lf 122610379350219) (lf 122610379350219)) (lf 3260681)) (node (node (lf 15101075617) (lf 1053968765970890854) (lf 15101075617) (lf 15101075617)) (node (lf 98530627489893313900199942) (lf 8634058121173113978952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101305041) (lf 909828289865531414) (lf 15101305041) (lf 15101305041)) (lf 3391821))) (node (node (node (lf 81000833945388945089052676) (lf 900805696709787676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 8633977040986658373676) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 891787501265010696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726117) (lf 999906881764573252) (lf 15906726117) (lf 15906726117))) (node (node (lf 46731190509573) (lf 954865384644313146) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653868811560468630) (lf 8265105215404137693238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804037) (lf 8191075019440519381000) (lf 14832804037) (lf 14832804037)) (lf 7986667575)) (node (node (lf 15944730714125) (lf 1117004867103031372) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 8265060184905422045248) (lf 1597507) (lf 1597507)) (node (lf 6241869853) (lf 7010483400919983849484) (lf 6241869853) (lf 6241869853)) (lf 3211543)) (node (node (lf 6778363941) (lf 7379535384781250838556) (lf 6778363941) (lf 6778363941)) (node (lf 4899528773) (lf 8634031101774372962380) (lf 4899528773) (lf 4899528773)) (node (lf 15504007331) (lf 6494019610548032061466) (lf 15504007331) (lf 15504007331)) (lf 3473755))))) (node (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 7527136358968959959068) (lf 15369347237) (lf 15369347237)) (node (lf 5436416069) (lf 8265123241897275113548) (lf 5436416069) (lf 5436416069)) (node (lf 7315693667) (lf 882806692369694746) (lf 7315693667) (lf 7315693667))) (node (node (lf 112711552868493) (lf 963856091224653852) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 8265060173910305767468) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376005711) (lf 999883787524096026) (lf 6376005711) (lf 6376005711)) (lf 1941677)) (node (node (lf 1220755) (lf 1008908580441292858) (lf 1220755) (lf 1220755)) (node (lf 1581241) (lf 8265123229802647207990) (lf 1581241) (lf 1581241)) (node (lf 52232641470487) (lf 7453223270889304653832) (lf 52232641470487) (lf 52232641470487)) (lf 2023639)) (node (node (lf 88521223397525) (lf 1026937272333533268) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 7896161332227578953792) (lf 13624713411) (lf 13624713411)) (node (lf 6241820701) (lf 7010510422517748121612) (lf 6241820701) (lf 6241820701)) (lf 3195163))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 319525) (lf 9150503880653881835548) (lf 319525) (lf 319525)) (node (lf 99740291179273090748661770) (lf 9150548947436481200212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941383) (lf 6494001601647080685604) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 900814492534374444) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 8634058105779951190060) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 7010393326728413020168) (lf 1712209) (lf 1712209)) (lf 1958095)) (node (node (lf 12282159251) (lf 1035933476472012864) (lf 12282159251) (lf 12282159251)) (node (lf 104466155454634) (lf 8633941019886220738618) (lf 104466155454634) (lf 104466155454634)) (node (lf 14430150857) (lf 7453250292487068925960) (lf 14430150857) (lf 14430150857)) (lf 892989)) (node (node (lf 6375596055) (lf 1008926172358901850) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 9150593972437638709312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690001999) (lf 828747003763834900) (lf 53332690001999) (lf 53332690001999)) (lf 3522861))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 7379517379178834346028) (lf 129204227498147) (lf 129204227498147)) (node (lf 59928820162635) (lf 9150566962934502342742) (lf 59928820162635) (lf 59928820162635)) (node (lf 991305) (lf 882806693175001126) (lf 991305) (lf 991305))) (node (node (lf 5435957257) (lf 1116987274916986924) (lf 5435957257) (lf 5435957257)) (node (lf 1532083) (lf 8265006136212335362102) (lf 1532083) (lf 1532083)) (node (lf 14027399313) (lf 8191020976244990836744) (lf 14027399313) (lf 14027399313)) (lf 1007735)) (node (node (lf 1515681) (lf 1008916276754251848) (lf 1515681) (lf 1515681)) (node (lf 106115691405471) (lf 9150539925943575281722) (lf 106115691405471) (lf 106115691405471)) (node (lf 2040033) (lf 7453340364479616499720) (lf 2040033) (lf 2040033)) (lf 3227907)) (node (node (lf 106113677910173) (lf 1117015861950873696) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172896167502018) (lf 8412670170690432434248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 5903651740395191353366) (lf 1843297) (lf 1843297)) (lf 3506497))) (node (node (node (lf 352267) (lf 100064618266635) (lf 352267) (lf 352267)) (node (lf 59926403964941) (lf 8412580083304722071596) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793849541) (lf 8634103170363527299168) (lf 121509793849541) (lf 121509793849541)) (node (lf 1071986469458493610) (lf 7453277332776530870314) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1812127763) (lf 1026920779927552054) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 8486421108292781178934) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569923) (lf 7453178234893030866952) (lf 14698569923) (lf 14698569923)) (lf 1728691)) (node (node (lf 120407194820755) (lf 1008918475777507404) (lf 120407194820755) (lf 120407194820755)) (node (lf 1441187619047702560) (lf 7822320312737077985344) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 122610245001371) (lf 828744804203675660) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 11208532131) (lf 1117021359777448042) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 9150593976835685220424) (lf 127007486189767) (lf 127007486189767)) (node (lf 6913040483) (lf 7010483408616565243930) (lf 6913040483) (lf 6913040483)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 3691307043) (lf 7527172387765978988572) (lf 3691307043) (lf 3691307043)) (node (lf 114912455614661) (lf 8412724216084984234060) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307497681061) (lf 1071957876719599642) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7526974222789667537028) (lf 1026906486007955484) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 891803993939427366) (lf 6375989319) (lf 6375989319)) (lf 1957999)) (node (node (lf 1286293) (lf 1053944576715079738) (lf 1286293) (lf 1286293)) (node (lf 34638576115755) (lf 8412724203990356328502) (lf 34638576115755) (lf 34638576115755)) (node (lf 12618104422856248672278) (lf 6494001586253917896712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16577650871)) (node (node (lf 88521223348365) (lf 1053958870097805396) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 8634031095177303195712) (lf 14161600707) (lf 14161600707)) (node (lf 14832853197) (lf 6494019602851450667020) (lf 14832853197) (lf 14832853197)) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 401445) (lf 9150539909450900865052) (lf 401445) (lf 401445)) (node (lf 129206375243971) (lf 9150566961834990714964) (lf 129206375243971) (lf 129206375243971)) (node (lf 1108012517094375590) (lf 7674593222366639472676) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433735) (lf 954857688062918700) (lf 1433735) (lf 1433735)) (node (lf 3288702993) (lf 9150593961442522431532) (lf 3288702993) (lf 3288702993)) (node (lf 12396576851988690042896) (lf 7674476113383164837896) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16040943791)) (node (node (lf 10805764245) (lf 1053947875249963072) (lf 10805764245) (lf 10805764245)) (node (lf 4362575931) (lf 7896107285733515526202) (lf 4362575931) (lf 4362575931)) (node (lf 16711950551) (lf 7305703361494888349704) (lf 16711950551) (lf 16711950551)) (lf 1933532)) (node (node (lf 12819095707) (lf 1035947767908483083) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 9150620994035402981440) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321435) (lf 6272613642368306118676) (lf 15101321435) (lf 15101321435)) (lf 3506487))) (node (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 8264961094718503436332) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928551710733) (lf 9150611998930776129622) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930564976683) (lf 999900283486847014) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10805715085) (lf 864791193341919286) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 7822320307239519846454) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 6493929528659879837704) (lf 5839167571) (lf 5839167571)) (lf 1007715)) (node (node (lf 32437673631771) (lf 1026930672914726923) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575607) (lf 8634058113476532584506) (lf 12953575607) (lf 12953575607)) (node (lf 52232909840411) (lf 8191237149027105013768) (lf 52232909840411) (lf 52232909840411)) (lf 3449251)) (node (node (lf 12953329821) (lf 1035953267949748324) (lf 12953329821) (lf 12953329821)) (node (lf 8412670172895966150788) (lf 8412679177889687191624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457250336) (lf 6494001593950499291158) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162439))) (node (node (node (lf 1400971) (lf 136348770959367) (lf 1400971) (lf 1400971)) (node (lf 90673421238059478307651596) (lf 7527172396562072010796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 8634112179761805312100) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742821) (lf 909828291610361904) (lf 7315742821) (lf 7315742821))) (node (node (lf 10403111059) (lf 1053942377691824182) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 8043735279319965663286) (lf 105015642841239) (lf 105015642841239)) (node (lf 46734814781461) (lf 6493974564656153624584) (lf 46734814781461) (lf 46734814781461)) (lf 958549)) (node (node (lf 8043492070650799079562) (lf 1035940071326973963) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389089) (lf 8412616123096857378880) (lf 106115691389089) (lf 106115691389089)) (node (lf 999920078253801626) (lf 7010456379322219577356) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326223)) (node (node (lf 11476983971) (lf 8412490002516081475612) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 8634112164368642523208) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 106993846205060452603936802) (lf 6494001596149522546714) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 8265042150715703230492) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399305) (lf 8486529206778466173004) (lf 14027399305) (lf 14027399305)) (node (lf 1062975421309026468) (lf 7305658338692754096160) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 647185) (lf 1035913685531148316) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 8412670155297269645356) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 909820591069544490) (lf 14966989007) (lf 14966989007)) (lf 1648378493358686254)) (node (node (lf 10537312389) (lf 900825487919087680) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 9150611981338590085174) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577650887) (lf 7305658325498614562824) (lf 16577650887) (lf 16577650887)) (lf 16712122552)) (node (node (lf 990878240020267148) (lf 981902375571374166) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 8634040102376557953088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304989) (lf 7453277316283856453644) (lf 15101304989) (lf 15101304989)) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (node (lf 32438613270563) (lf 9150566931048665137180) (lf 32438613270563) (lf 32438613270563)) (node (lf 129207314768067) (lf 9150593983432754987092) (lf 129207314768067) (lf 129207314768067)) (node (lf 6913040457) (lf 882806693040783396) (lf 6913040457) (lf 6913040457))) (node (node (lf 1695919) (lf 981879286095626284) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 8634112148975479734316) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448521) (lf 5903624711100845686792) (lf 14027448521) (lf 14027448521)) (lf 15906513073)) (node (node (lf 10805764233) (lf 918844284475113544) (lf 10805764233) (lf 10805764233)) (node (lf 4362575901) (lf 8486403096093294919738) (lf 4362575901) (lf 4362575901)) (node (lf 2040023) (lf 882806691161735176) (lf 2040023) (lf 2040023)) (lf 16040845503)) (node (node (lf 8191210140627843104918) (lf 1117012563415990362) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 8265060189303468556360) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321375) (lf 6272640663966070390804) (lf 15101321375) (lf 15101321375)) (lf 3440955))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 7084387488397454164012) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344827939109294114947140) (lf 8634085152666482901082) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133265261412394) (lf 7305793449980110340134) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11879456905) (lf 918834388870463542) (lf 11879456905) (lf 11879456905)) (node (lf 12416491669) (lf 8412616117599299239990) (lf 12416491669) (lf 12416491669)) (node (lf 5839151123) (lf 7305586267904576503816) (lf 5839151123) (lf 5839151123)) (lf 811059)) (node (node (lf 85232590831888008332066826) (lf 1053952273296474184) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325103) (lf 9150593969139103825978) (lf 12819325103) (lf 12819325103)) (node (lf 104576584816600607743361050) (lf 8191246156226359771144) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178761)) (node (node (lf 123708011454621) (lf 1117018061242564708) (lf 123708011454621) (lf 123708011454621)) (node (lf 47834058006599) (lf 8265123239698251857992) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101321425) (lf 7453232285785140805654) (lf 15101321425) (lf 15101321425)) (lf 3342663))) (node (node (node (lf 42333143932933) (lf 837755301926486044) (lf 42333143932933) (lf 42333143932933)) (node (lf 95119232770189) (lf 8265042159511796252716) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 747672312786239496) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 909831590682116158) (lf 7315693613) (lf 7315693613))) (node (node (lf 7748434236364146507923) (lf 900822189115768890) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 8634031089679745056822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726246480931749908) (lf 7305631303900850290696) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8121147447)) (node (node (lf 1286173) (lf 1053954470104891403) (lf 1286173) (lf 1286173)) (node (lf 106115624272032) (lf 7822338327135587500096) (lf 106115624272032) (lf 106115624272032)) (node (lf 6510321755) (lf 6125039685380314759180) (lf 6510321755) (lf 6510321755)) (lf 3277077)) (node (node (lf 15235113123) (lf 8412535038512355262492) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 8265096220299510841420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789603) (lf 7453232287984164061210) (lf 15369789603) (lf 15369789603)) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3539301) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 9150485866255372320796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50032947060803) (lf 9150621000632472748108) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449927719) (lf 6494019613846566944800) (lf 7449927719) (lf 7449927719))) (node (node (lf 1187975) (lf 819749699241558060) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 8412679162496524402732) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 5682227753418909384712) (lf 16040714443) (lf 16040714443)) (lf 16040943791)) (node (node (lf 1237015) (lf 981890280943468608) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 7379562422871689527354) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804653068487) (lf 8781397851398063046664) (lf 135804653068487) (lf 135804653068487)) (lf 1007725)) (node (node (lf 2080595991) (lf 1035945571099918422) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 8634058116775067467840) (lf 55530505183301) (lf 55530505183301)) (node (lf 8265136760400524181660) (lf 7305793435686459179020) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3375405))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 8634103132980131954716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 9150621005030519259220) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 843849) (lf 8781415882289246978086) (lf 843849) (lf 843849))) (node (node (lf 2214731789) (lf 1035922481624170540) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 8412553067204515938358) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206733) (lf 7231790284410349322248) (lf 15101206733) (lf 15101206733)) (lf 15973613744)) (node (node (lf 12416360585) (lf 981894675969933319) (lf 12416360585) (lf 12416360585)) (node (lf 35738356211759) (lf 8412634134196832010298) (lf 35738356211759) (lf 35738356211759)) (node (lf 1745097) (lf 999900281473581064) (lf 1745097) (lf 1745097)) (lf 15973728446)) (node (node (lf 53330676293661) (lf 1035951068658057312) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377247941) (lf 9150503904843137646664) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070879) (lf 6494019607249497178132) (lf 14967070879) (lf 14967070879)) (lf 3350935))) (node (node (node (lf 900799099506311300) (lf 3506557) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416811) (lf 8486340038001930223660) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724082885) (lf 9150612001129799385178) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962027) (lf 7674737338654227218470) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027202705) (lf 963870385144250422) (lf 14027202705) (lf 14027202705)) (node (lf 12349374612) (lf 7822338321638029361206) (lf 12349374612) (lf 12349374612)) (node (lf 14295916691) (lf 6493947543058389352456) (lf 14295916691) (lf 14295916691)) (lf 2023635)) (node (node (lf 120407194837147) (lf 954875280517398604) (lf 120407194837147) (lf 120407194837147)) (node (lf 7084410014100092207262) (lf 8634112156672061128762) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610379350171) (lf 6272559594774731063308) (lf 122610379350171) (lf 122610379350171)) (lf 3178765)) (node (node (lf 123708011454609) (lf 1117019160485757030) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 9150566955237920948296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101304993) (lf 7674728322658879438870) (lf 15101304993) (lf 15101304993)) (lf 3457357))) (node (node (node (lf 81000834017446539126980612) (lf 918820094950866972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 9150485875051465343020) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 747674511809495052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726093) (lf 909835988728627270) (lf 15906726093) (lf 15906726093))) (node (node (lf 1243008891726479364) (lf 954865384912748602) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953526455) (lf 8412679167994082541622) (lf 12953526455) (lf 12953526455)) (node (lf 14295802005) (lf 8781370829800298774536) (lf 14295802005) (lf 14295802005)) (lf 2040055)) (node (node (lf 18143888187405) (lf 963886877550231636) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 8412634137495366893632) (lf 4765294659) (lf 4765294659)) (node (lf 6510321749) (lf 7305631306099873546252) (lf 6510321749) (lf 6510321749)) (lf 3227927)) (node (node (lf 11611185315) (lf 8264979100320919928860) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 9150539935839179931724) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442819) (lf 828755800259641370) (lf 15772442819) (lf 15772442819)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p27914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc27c44f78dde13da279c6ef09e50c5638e83148aaf1c6c2ab45538e36154a413c71b1d290c7638e831c86371c7418d43198e3a0c6218bc71d062d13c637784f09033212c41d47ad90961eb2408c84b10311f7642c88548f9721643ee47a190b21e823c7c8590f1d1d1e42187468eeb210c3ba476590a21d923a1c8510e851f263e587c88f7b1f2c3de47a78f961e9a3cbc7cb0f2d203e408880e8fff20443ff47f590221fd23f8c8110fe11f8640887e08f2b20443ca4821906a209a3efc8350fbd206e41a881a8e97218c3a5480790c620823dfc7bf10651f9e3df87e68bdf201c2f74831900e20c23a2c8530e891cae430872a90af217c395485590ae1caa420c8550e5520fe42e872a907b216c39546db90821b6a41bc83f0db5204e41e86da8e9720dc36d45ef902617ba004c74b00111d263a480088e8f1d1c00447458e8a00223a1c74300113d3e0298f4e9eab1c6c7aa4ef180de3bc2776c06f1dd93bbe0378eee9d6f015475b443980e210e204ac06b012902460358090843b014c10e443b80e210ea21fc071087d089602982248443014c110421f80a6087a111c0530445093e037824e84a301bc128425380de094a752c06f1d490956037825487e301541f8412d80a204b2047c06b011d0236035808c812701ac049405f809e017a748c06d1d2105be036816e82db01b40b6417380da05ca1f9c05507e50fd602a83f487df01541f74ec1806e3b02744c0531d113dde1548f449eeb1a243974ec98bfe00a23d2c8350f49176e2ed8ec89b7b0b5c6de43f780aa0fda7b9c69b0e7d377672582e31bb91f6e3df87da9ee312f423c478590a21e127b7c0e302453a9e0f3820c905f01bc753476b809e00dc02f409b8ed6026a3e7c0df092e02e23bbc82f0eed1d5e3e787568ecf026c3b387d990a61f627b6c06f052e02e221ec07108793dae15d80b89e77026c79d8124888301c42204f698c0a083203fc02b00fd1f8e3f184ae9ecf034c143476f8ede026a3f2c04702491d6e3ad87e49ecb0ec430b47658eca026a7b1c11b0a0520e642c88390db53d863bf87889e6f002404d8f370e89095e03782568faf1efc3eb4f5f8ece026a79cc31101363ce40aa4f5d853a1ae27adcf5106d53d661d68eb29eaf1d6c3b14f558aee134c2d185529dcf014c773423f80ce08fa7a9c335055a0daa3dac8590f693d0603580d104f63d027a8c8490f891d363a687e69e9f0a6410e4f2b8e56211c42c88568e271bac26885790e251d463a887f09dcf0a6479547f99dce17323e0c8590ff11ece3d988630f81212642588488edb1db404d47eb90b21faa7a6c10f05b52d6e31a8b5a9e970d943aac7550f653d260eb8378831f0dec067818e9e8f008c007820d05b91dce3b988530eb13d1624c80b89e7f033479f475b90861d6a7a1c8630f651d8642987609d531b6c3958ea9106d3d0601d808c8f3b214c3ce4f3f80d600d4046474d81361d343b747698ed2026a3e9c8430fa53cf61c1850b07c53cbe797809a8eff210c3bf4f3b8efe210c3b44f2f8ed61e04091418f80d6063c797477b90a21dea175c05305d608723c5c82f0f151e1e429878684af07a412b47cf90a21f3a79cc7871e6f214c3b3417180da05c279ac0a1057d3cce42987729e6301bc7984ecf80e23b3a411c85910453cc615082529e5f00e40464f2d80a60a94795c1e704393ca6181871682eb01b40ba47b18d421cea3a9c7530f6107ce0f881f30dd11c4e27987f10e261d463a8884c8f831f041b34f2782560be277fceff0f653c9615583649e4703740f04f218df20f642864f1f858a0b6a78eced100511d563aa87c09e3707a401d820c9e2b043c78a4f1986ce0b9c78bc7c10f53218c3d44f15858e0c2c16d4f138b961fac42c880a9e1f0c1c7874f11858e3c3e08a82da9e1b1bac3894f0b8b1e1cba41dc83b0db53c2626186bc8f231e443f6c84b0fd93c1e37f873a9e0b1ffc40887ba9e071fa43fbc8630fed3c063fb8eff90c6211277ec0db057d1d3e3a787ad05cd3bee2a98ef98db61fec425883a9def14343f487f390c61fca77ac32906560b441284ef39de61ba215ac2bd056a02e2779c023004a180a778c1f705460942777c2a1049d3bb614f82509dd7166434483bf08f13ba62e58ee79092212c4064ee58dde133c2784ee3801e00941e441eb83d607a41964ee186520cb476fc06f03d20a841284edd86920ca275ec38d1d793b6e038849b071a110276ccbff0c862fe23c0c82f0f013b5e16382d89dab02ac05880289da71cac40c884b10b53b460f581ed0dd13b3e24e84409d9b03b42754ecb8b2a11fa764c4971d8f06ac2e24ec58b2a120a761c09f015a0782760c04f01ae017a75fc10703fe00a275ec071093610e275dc5d50e5d3ae624a8055081e0e141f84413809e125420983f09d6f125420983ee9d6b1cac1b2885710b21f0a759c20b040600a2758c68d1d5f16743974ead8af61c6c21186711d57154439587f71d53218c42a4ea78546094a752c1ef049d3a8e38d86710846195a40bc859102d3a8638d857b0cf23a7e1368e9d8e561e9441a885c9d371a3474cc5950e5d3a5e38d857b0846155a74ac5770aa53a4e37586f50e253a4607a816e9d1f1bac746c6f70e25137e26e84df00513a2e38e82c3067a0cbc18a4e8983de0a7c1124e878aee1c6c2d184d30aa1) (q (ReplayFast.packedGroup 6 0x1940c181b91bba24a47f089cd1aea0d244858657117a0ae4183837a90470194034859b0b2238022afcfe1139a3ffc18e872711d2208c03280670abe22542ce896f0ce219e44ed88bd0be61a6c39d8665067609247f84e01935e3f2c4c5455f863a1c942af89291bba1e543e3878d0fee06fc3938d7506760d9a6bacfff063a1c94411806500d21cf439d85a10d3615544ed89af0ce23faa2afcfff063a1c94393882310da0194034806300ce3fe439e873b0b4212947f1878d0fee15544d7858f0abe15742df896f1c0235d433c82a31f9222f47f4c2b906f13f8e392872700ca018c0c181b9060e0dda7f0cfff063a1c94393882300ca01a433a866f12de276c2c7859d0b321a6c4d7889513161cec7e588010f2e1ef46ee8ff91251195e18e87250e4e23a4411806500d2019c33c867312de276c2f9869b0cc61ce432b873a8f27092433246578b420cec2188319135e1eec3ff8554863b23a418e831f8aea1cba18ec8e90e5e3fa4474882300ca01a4033831f105620a43de87e10ffe195c4d785550aae3f2c2d086d913161cf42cd833b112a0c7419b8fe28caf01a403185910b1e22544b783370672116449488bd094e156e15c86c0863f3fa43c989db11d2208c032806900ce195c32c8fe10d1e179436b89cd0e721cec2d0833b063e26bc2aa88010f7a0c74485834912520cd445e82070c250c7e032806900ce16442ad855f0aba22543748e0106660c7c4854fe98f26276c38c882300ca01a40338fff1fd24004395885710821e5c3ff88070cae196434786d50e76155c7fc89af125216447fd500180ca01a403386ef0d861b144c586590b1a20a44d787ff0aad3ffe474872e9ffb1cac3638f0c9ff7377444a479391d21e4c3974ff980ca019c19d83190692242a7f8c31912151e4e474806500d2018c3c988950b3616442ce898b135e25bc7e5869b0ffa1f7c22c84a70d711e4e7f8892900ca01a419b8ddd0f261e343cb87df0fee3fe44d7871b0aae1b143954ff991d201a4031858f12de1164253869b0d713fc64118ff112163fde1a48fec9feb0b1c1934ff191d2019403480631fe20cc419988bd112a166c2c8859d131626bc4b78fcb0ffa1f7c22c84a70d363fce15c86bc9fe31c74411806500ce3fa418c8fef86763fb634d873a9fd7163c4b74fe980ca01a43dd87bd0ffe1cac37786c51316155c2c689ae91d3208c03480630cda23a47e786850d0619ec3438829100e25bc4e689db0fc2116c37687190746262c42088bd06620cd419c890b12522254163834902361cec19382dd1fcf0a8c7f2c1e904a13f8e485834912513f8603480671f9923a62c0868512dd208e474866d0dfe27843788f0d108e208c7e74fdf8e6a0ca26eec06500c63f72474c70713421bfc4f0870911d2019403480631bba24a474788470f1e1f0474389af0e5e15d42c888951fbb0cdc7ebc1bf0305377638389a10dfe278438486f10dc201947eb8ddd135e3f6e7aa8fd59fa61fea6eec8e900d23f544858edd064e1cbc2b0816902d63a2409683071bb93f663f684f107320e8c30889cc9fab0b0c397806500ce164444a83331faa0c6a7ebc6ff13c21c2447486f100ca019c19d834912160b0c18e8fd58f6e3f4e4248f0c9fa3125c26480b89f9f01a403386830cf627344ed8fcd8bd219627e5c4d10aad3f2603580cf01713f1e2c785709d8b10f422083871d8901ee0bf807a9f8b17e43314fc38b2e06621efc02f07fe0f7c3abc75700b13f0603685b50b5e02e400b816e9f7f06b4077816c8acb159474845ad89c2162c2d6856a9f0f083416482da82e319f47c340f582da05c407a856a9d9318047644fbd8c4a189c37446038c061ba27ddc06b032d3ee62cd872e9e731c2439c438f87220e3c3744e7780ce0a3c79c4ddd9bba39da7dbc84307913ed640c87fb0aa13ece35387389f630a6c06d8371057d3ebe16282d89f5b1c1c2d9873c9f5700ac204845300b23d5c03e4fa98cfe19a27d3cf1706c93e9633f8eae9f471ab439c4fa18be618427cfc67b1f3b1a6c3334f9b8d6e1cba7ccc1b506bd3e5e2cc872e9f2b1a143974855859a0cb23c4c15510aa1e227c9c34701713e4637282da9f1f0a6c0da87ce9f1b1a147574f8b8bf219a27c4c69d01713dde0d980511eed1e660e1807d0ec21e627c3c5f30cd11dd63ba87629f0b19ec3344f7b82463dec07f4f83892a0fba3a4c7810e913e0624a84ca84ff09fc3974f7f9e8621027bec68908f13dee3bd87708fc71d943f14f798f7a1b6a7b0c1251ec2055a75fcebf06bd3dbe163832c86270c4c7544f3d86be1c1c75fc2a90e713a56383873890c71f243954861898a1b0242fc4bd0d81217633f872e90b71a24757450d8a1a1fd63fa883690b31d8c42ac77501fd214e3a986da90a31cac425c7c906cd210e1c583890dd120ee38385b30e710bee22b87e110ad0bce17986e105f520d60898ebe8917122c79e483383363dba3f2c19b0fc901fe031807e80b3011c02c46578e32195a32cc7190cb1195638c86548ca71c6432945598e3615622aac71b0aa9154638d85508c1b1bb4306415580ca05520abc06502ad0566032815887bf01341ef407b80c601ea213c069084d0f7602683dc87c701341f143e1809a0f82092c0490249048e0248122884b01a4212407d80c601f2040c063010113d637784f489f3) (ReplayFast.packedGroup 6 0x36c4465871d023e01ac03782c30dee16b443c832f05ce1eac3d687b50fba1f1474583650556097c14188708b5b029c054835f1b62232c00e812d013a01c403585ef0e9e16b40f08d6f026636640368e049adf01ac0368d619ac235ba3a7cd7b1e3117be19986f70586146608f874e82730074053812d0a2a04ec28c81351b62047c83081391b6621d209cc8cb026a04ec7ab81391bc900262f780089eaf0074053812d0a3214547ab88cb023e238c1618db39afa0cec39e4d7d8dee41b26b0cd611b6605f46be4f19919636c4444833311c61bdc161811f0152029c035835f12420cf478c82e71ac20c5c6f3c7b50f5535be6b78de69bcb054c6d3c06b00da37946b6817f1b4d41b61738f0d0ea6213a835cec106f51d3e0a983170e9e1eda834c7bd062d419e4268e8ea0cb01c403786730cee41944774d7b825e007405381331b6204b447188891af624827abc07100da13842b8407f80b23d5c03f500f839e403a832c17111cd3c661978f18a0c701ac036859703a2065278cc6f705860cf478c500f821e0642465c8cb10ee36c6035806d026a04e40c848cb91960074053812d023e04ec6d8853712261bdc09a81391e1a21143d49061201e0b9a830c2c105b5417e2688929925220f26d4d00309e135be6d4817f1add35860bc817b1ac136c647a88cb003a029c09680a906be36c46bd4e2189c216e42b94db182ee029c00e812d01520d7c04e8fad03c135ee035905f1b320cf46bd4d999b3205ec7104d7ba0be01ac7d68907037e35ec0be81351b61417e0368de51c0a06fc19e8fad120d036e06d905d03ce3d3c3868299057e0dc416282db025e0bda82ec29920a9416e01e8090a0b319cc11c88411e860c520fac1f503ee1ba282bc6e903ee0cb282ac1e7043d414e0738f3aa0a3163c808504f81820324650504d835e0c8c0b6504b835202e20d5c0db035602e2824c4a307e9411e14b8275208b07a412750438af23ad2820c33506cd268627089a0a07f17a4306503da06202e4036832c92d740f449a83a112d540f61d1839d129940ee37590399d1e0cd479547578eae0f723b9c0ff0ee60162312c4a30e710e4628883910e7218941f84155833e039c0aa503785360afa3adc0590eb612ba81ac4d11d5940ce4078856a06301bc15080b8a05f16440cb4f3b80923cea816c043005140ae2fd90298e1a1ba2813c1ad01de04b2812c511204712841fa500b8936402a810c1af06460a841af501f86463bba80ec57f0b96202c3f583fd09f1406e19d8235064d1496292852d079140660688090a02f16740458198a02b133c27950138b261cba808c4e10ad9403e19d8376a01b19ec397500b871a0fc21e8c6830d810f1e1e3801307a140260698090a00f0e1c1e450058dca185a801c7f110ad40062bb85cc9fff136c2814ffb840e0b727fcc2071fe30b1c16e4feb860e0b7a7f1c12b0e1e148a7f0c70f05ed3f6619b87dc9f9720fc41086589f931b8c309861100860e241e44f6b877e185a6eec70f02560bda4edc249065927362f98662938316444d049af9016172a4d0c1650ad9262e2fb802892df1fc44268f0c92531fb4279490b876e120a474c8471e1922f608782dc912b202c40687eb10db212427986cb1e19208e08c85028d6317dc2fa80288abf160c6ee431d900e210218cc6df0ad507260e487fd104223a418e89c1063226bc2acc58b0e5d0c660e487fd10420c744e0855f0ab225bc2ca83188abf0c744e081c90ffa2084474855f1d3225ba2eac2b31ed5157e2af8319063a27042da85b703921ff441088e90f4a1fec424886d00c2018c03385970baa225435e82ab056a24a419b88230e760a6c05c82bb117a19e4137455f83921ff441088e90ff60c744e083190aea16542c9896f131613442ac87390dba3f622acc0670d1e1a6c75189da863307244d087fc83930c744e0886d00c20194034855f0ab20c6426686df0e721aa4353869b13b61ac44d785571d2e15f44b78895097e07242f146b1863a27042ac83190dbe1ce434d86a70d521cf42af886d00c201a4031806709ce1ac42b7843b097e178c415c1a903b602e2358c4e90dbe1ce435386a90e7a15a40d78fcf017205b426483230bc63f246ca4319863a27042ac855f10da018403280690d62262c41588950cae26bc2b6831902be3f3c39f46578af23f2a18cc33b1056225418e89c10ab2157c03280670ada05944858657139a0c627e7c6a90d4e02e40e484c90bc5380635480b890570c744e0855f0ab2195c415831d1382157c39746b1863a27042ac855f0cae1ac47004f518dea3c346bacf5106cd1ac618e89c10ab2195c6ba87390d4e1aa42af886d00c207242f181d58d621cba0e4c1d5039202e232bc31d138215642af87290e5e195c34389af117a15b419883391216059444a4d758dc20c744e085590abe35d4700c8950e5e20ae032806900c619b434288e912de20ac41485890f2e1f8422c8183094e06e42f14d7580c6019c397866d0d0e23a445e882b0f4e09c40fc89e182360b724e6c31d1382157c3dc89a190421cbc474c66d1f9d156603280690b4216bc2d989af1342134c2ac48238de21bfc78689e08f2b19b43974657863a270403280691f96155c4c584d30a4a26822afc06500d215d42c585931c010c7618e87251ffe157c3dd87ff1046225439380630f2a))) (q (q (ReplayFast.packedGroup 6 0x114c807844d0e9e35ec336858720d112ee038806f02e201ac010800d09751d3e446874f110912ee33f84ba8e9f1d3c2bc8d7911111d3e3a790698dee0cc48434e698cf635ea226c3070c96114c807807100de41cc2c58595089a08e483488891cd22202834c2c30dd608e4339857506621c746f2872b19060cec3d3906920d911363258453060e403c83985950b161cb484189791b661132841c30700e20034037801f02e219a4372820d05b135c61d18d70a0e715d439682c30dee0cc4375871d00e201bc446898520e6163c4d484d102a636bc4e281710cd226f42f286771d5136be16183310ce636ba839c307111a25a403c898500e201ac010800d00de01b46c88d6d047241cc0b889bd21030f3c1d18d9aa0e308e4734c4231cd13cae41b87f109e138362c2906e9b8f1fc441b48eb8d061cba229c64b11d60c1c6e38e0d08a53a362118e868e9f01c4037874e9c1b232c19886eb0e3a01c40379079111215dc74688470fba1d3e3398677113205c44484453a01e0c1c6e388850afe38343f8880f0e9e114c0dc82c306621bac38e807100de0ddc19d8de5113205c4795889088a715fc038806b00da17442e684a70b4215bc44484d109e20e6423d845311011d3e442857f1c1a203c3f882c30dee0cc4375871d0e9e163c83888808e9f1cb4442857f0b8e01c403588890b3e1344278839908fa129c2e881b906ee0cec3a7500f80d601b480748798cf221e26e3c3310dd61c74832887520f2236c2bf88570fe2203c2bf806b00da42040dc8195032216446e350818afe01c403585d10b9a1684840859d0b22235c47184d108a613c2840c57f00e201ac03681970ade371e07c8dc69e5719dc795506986ea01e4155826e91d7160c32583310dd61c7418388eb20d21bdc78688470fba19b433986771af6274a834c5830dd6419447387dd108e3c3437a864111be14d446948eb80e201bc0b8858302ee0cc4375871d00d601b44758e8f108e1f7433686730e5e41cc6ff82671ad923ae038806f02e20cc4375871d20ca23bc39582390f4e191c31e88d311d61a0c2f886130c2207e41db827100f2235a706c3310dd61c7442688571d1e4192325c307114241a43254e078b4215ca325c8b1210221c42c3833305861bdc38e864a889b01c40358021001a01b46b68e0b089a11247038e0d098a0f22325c6eb00e201bc78688470fba19b483f88ad210620e42f286691186192c3268e68a10701c403684cd09a23f1c45b50818dee20c445c908109a2420c2c888b6a10315fc038806b00da3c34423884d0fd6203c84084f309e206e407c85d1032e1674456845388a611146ce506991420c1c09980a900d6007c03688cb116e423410e906921162284038806f00da054c6ff8e0b1be2084c45f86a11c1e1944461867b0ccd41a646588b705861bac38e806d0b36166443888ad0666054c83f8dc91be21cac1719068a11b15f42bb8871106222e2845d06110e142262c386f7210f1c74842c6eb20dd420e038806d099a13442b888b69b4b1a146d244bb890211fc25d83cca0ff01c4037907ea10301ac03681950322164407c8db1116d41fe33a8671117605c4461507d8dd63caa6b7c5890afa25922d6c06b00de1a2c2d645199abe35bc1888518a0f701ac03782b91ead41e6035806d20ef166c830c11b032d20c6035806d20c11db62c58d78891b123434b88310ed941d631e8643139d1466035806d0a3235ba839c57506621c7437588ef1b661bdc2c7897920e319e4837cfd3107936fe035806f1b1e05f46df506d9102054c4b24daf8472320a6d2c07100d612fc23f4d7980e201b42d7856e9abf01bc6d28d5f02f605f46d74d5f9b4a01ac0378d5f02f235e26d9cdb3113141862cb81d7032921b62bf886ca0b31bdc389486d8dd6215c41e87f110d93cae7958e8c90f301c403786730cee21e2710c4230aa1371e27984d111c5232e038806d0b1a232a6d8c4d109e536862f4823908461962465c4db0ae114667bf82e31b42371c0bf8d648267029c4658db10266388400e812d1b321c1c29b889d11e626e419982c30afa054c18b87bb0ffe146436586fb0aa6278c2d086a10e7114664658e211b6204cc053801d025a14dc44e833311e60b0c6cc851913713e762d085529eff01ac0368de11b4605fc6b44e21867600740538e210259320e38e806f00da0c6c6418f7e9eaf1a1c1414de38ce608e418d865510421ee26d2c06b00de01b46b58de302fe369278cc8210ca904ce053801d025a04cc19d8e218e0e145439e4e058dca18ba2d6c20705090c762f58673047204e618e8654826704e46d888cb026616b443a82c30dd61d3e2ba872d0e9e21c46f28d7b11311d3e396806b00de1d3a6f2c71d066241622d6c1350b5921e64bc817112d916b64658139026621e42d64db382a626d22d6c01d014e36cc0968d990aea047c19986eb0e3a1f7439587ab0f7a0c5c0a985ad11c536ce18390609b3301c40368e2090f304e4465813310f2047c1618d7c9af701c40378f9c919f1b9416e48798e5a01ac037906511421d3e15c82828bdf04bc1bb45ad8dee0b9a12fc71d20b104ce09c8db1119602a4053835f04be21d446783330aea1bac38e806b00da16b43ee87c306ce06e46b781331b3238122d6c72d00d601bc83288a1050a081c32188e684bf04e42ba872d0dd6) (ReplayFast.packedGroup 6 0xf7e1bf83dea11f262410988d8a11b267c10988dca11702c404f84cb1e164226058809f0d0a132a843c59102ca064a841c05500a61a84318508180aa014c202822d1cbd41de83b8ceb045633ba83bc22d0466384a839c275057d41c62c8872e997732ec1168db8a0db014c0288355059a0bf2789cf1309e138be029804f20da3426717822d1a1141b6029804f044e08c468d50698d16081c80282d8a0cb014c02882c505f1418637f905f86161c5a807c05500a63c862f8862e9cdb01540278d39045239b23fac6f90fea3c82805c05300a20d3c17940038eba1f5420183dd00060162803cf1706cd0fc676a83f09f230e1c21c4f8b8e121cea7b0c1f304390dbe1b783269df7138c1ca86e89ccb067c07381791ec139463f687c49c6f127c32e83950875380e41f88210ca537ae41087fc9b6715f438d82c302a63bea6d7c6a11b4f1c1439c4da58e1e1ba26d0c5970bc5364e1808f1e9b231c241a7873c9af713842b5900b0a4513be36a84ef0c19359619c8d649af317c43084d718fc220726b6c6130c22010c8034d658cf201e422ec83f0fbe11721dec2cb021a0b721d6c3ad077a00a2643c677066a07f41568272990701c40378f8a92f338e472586511ca1236e83d818291af1c0438b41838306099c48980a9003e087431e8643121a242435087050be218aa3dcc7191cd2243a3a7c6a10d7109a62bf857711fe232c482418583ba0dda0c1c1850a8e06144188183060e231c44e889900d601b44be80790eda1ee44dc41858306099c1838185058609a43a788cb1372231c035806d11ae41dc44e48d792fa01ac03680790f73054c6b6474f939216643a7885d13cd1d3e46589b90aee231c33982390b32232c4dc833100d601b4641815320c22272325c6fb0bd63aa2134c18304ce265413489c90afe231c0c2830700e201ac342864b08fe163c2ce89b9113a054c6d788da8c971a144ca864b0afe231c19882c300e201bc25e87b902e2279c11c88d70fd21d3c7a185eb062a278c46fc33b0f631c143d848d789e213cc1cc80f91f2218423a7c2390dde0cc4161871d0fde1fa44108f430e961d3c18a86f106761cea3dcc95b132a231c010800d003e275c1e6820d0742235a3a7c68f047219cc46f86548c9701c403684cd09a23f1c4dc42698306099c46381850c9639a44f3823910f225f44e489950afe1bbc19882c30e3a0c1c134874f0f720aac74f47b98d761a0c1ba89d706760e8c2f483150c1a20443db474f84720cc438e83070d1e1ad44bc827100f222741ba833b0e6e0c543a787b9137220847514269830609a446dce6913cd09a60c1897d132a231c183806b00420034037823911b61a0c35b89d7079e0e8c73282691b25236e0fc88db0c261b9416c499184d23642325c3070306099c4638879132a0cc44e4871d00e201bc32588db02e21a0c4f386c104720aac4bc826d044e38e24bcc57f0dde3a7246fc5eb0d42278a46dc97d132a231c010800d003e275c1e7820d0746235e0fe8e3691a70cec6f248a18ce23682432c5e70dda3aa23a7c07100da16442b7474987063cda325c0a908a7007c10e4267860e08de37f8716830b060c38e830700e201b447988a1066241940c288e5046e238c46588db0dde15fc42b87f11b32237c13390150b4203e42b9844d8dce0b6a133c71d20ca0cc42bf86ef10ae1fc4035806d099e107c0dc84f301f2064443a81791b4d08de035806d046e21d483b8266883f40cc2e64267846e21d4472857711424194198871d00d601b446d86ef04ce237c20f819701f2400c80a441f91ca237c2d188db09a21bbc396859d11ae1c5c038806f0dba19a475688ee84cf236c47280ab013a0084006853311a6099c2ce88d709960f24255839d1cf5099e377857720ca0cc438e806b00da065c07c905e846f054c29b88e50aee1534450906506621c7405580a700da171446f8f550b461ffc6438856830b060c4798307030a14ec418887502a62284038806b00420034037806d11b608dc2ca88d700f235ac11c88ef02e2239c1e78d70846f20c443a8153089a22820c1c3070266192c229900f04ce21d4472874f030606163b688e28307236c2c3906510ca0cc4375871d00d60184037806d02a61cac42087970fee195c44c88d700f2107c6b58d65030a060c11b80fd01f61d2441948998b2a36923a7c8cb0b26238c0a9844d80d601bc0368dff1ada08e403c88ef10ba235a133c133060e192c229900f089a232c3a7889904ce404c4d442678dd602a4035806f003e01b42be815305860cc438e8dff1ada3724133872b0f7a0c5c171821d1be12266325845302660c1c807844d0e9e0b0c19886eb0e3a01ac036866d113215f40a9872b190635b46e487bd04ba098c18b8e031bd60cec171837701b637c244cc453089a232c29e89a88e9f232c44688890b260c1c038806f1b4a2204321889102e241c444c444d8c96114c807844d0e9e25e44c889851af615f46bc4d7b847219cc16183311af6320a4c8c3310ce642224bcc64b08a60c1c807844d0e9e25e44e2899110ba25a24c8c98500e201bc4e28171137a01ac010800d088601e484049798c96114c183900f089a1d3c035806d12f2264425d895f00f235b46bdc1531af335e44c049798c96114c183900f089a1d3c035806d1af636944bc80791ada35e46d94d7b8c96)) (q (ReplayFast.packedGroup 6 0xc403180e3033621ac05f87630ebe1dfc3a38765042a048a292c3f90162027c26585e1009e014424580f9029511be85580b1013e11bc26587150e5d1356202840c88eb006c005847519a9103631880550d2e051c206440b88161492206c631081a135267bc473099513560298055045a385a206c40d09a9085e2e3821689ab13548408630881b10343184cd589fa0f22662c58f08fd222e10b888a89ab18c4662822d0162027c1fc84cb0c620154245805309aa3624237840b1cad1356028805500a6375407180b1013e132c22180c5005a21ac26a876309da1dfc3f2850520c2152a42cc17f10b221aa662ccc508e717742394cc5891603e47e18cc50a8e191c44d4cc5815a05dc00b8055091618c466284ad02de162c0bf83f90e5e42ac2058d9e998b05dc04f800b011e165423942178b92085a435c17f10d5079603381e50e893306018886b817e01f238ac01b0016164c43546318c6214f431887151982330e2ca8f948f3305fc3cc4cc187f2006c00583c90f7d32fe05f84d48c6318c438ac04f00aa34e41858714997b18443b4c6e30a051c5602a804f00a6345c323863f0456277c69786b50c5918c602780551a72051c67b83f90036002c6aa86310b921da438a85410f7e0f3480790988ed3013c02a8d551a72051c67b86310b921da2434c6ab0c6518c683082170ed1122e02a804f091618c44348cbd02863302434c6310916015402788688f7f015402784078f7e35242038d5490d3266469c44738e5e11cc4344cbd809e050c1fe8cbe92d71a0c4b54cb380a2013c66a83fb19b11efe20087be92d70fe44b5477580a2013c3a6c3fd19a914ee2ee872e8a4b1034742448d8d0635e2245c48d197a122c202804f07f2006c00583c909fe02c404f8051196642842858cc50996149429d86471345122e3ba81430e9a123465e8775080a013c221848f015a014c0288045002e33146598cb908da117c2378cc30706188424587d10fb210942a6854f196a05bc6a6c14703311d362008cbc89631d342584cbd80aa013c65e8d4d1b8610346604d4d82861dd2670c2391d15332602a80510dc61b742914cbd87f232f42ee8ce0997b0fe4058809f099611b4670477580aa013c3ba8cc9197a101402780531a2234de7cd822b1a513386855872e9993013c6648ce1080a34f2670c4011993013c02a8d39081a3a0265ec3f9091a015400d800b0e5a13f41e4859508da163c23390a9197a10146e08e811cfe38242a7813d134e17247114cbd809e1cb400d800b09fa0f242c790a908ce11b42ca8d3d197a34ec670854f027a269c2e48cf099371b9c370852290d716541e4486980164024254c6870e5d1236254848d009e326c43485d7028634fa434c48d193621a4435496b92d625741cf898690d3013c2008868998f1c248364cb78af236c264dc40b095212341fc80551936175c2e981430a7a144c8498e7a9937015420281431d05144e00d800b079a3dd41e444a990d6144c246840520c2013c254814313330ff469b44a9938e0fe427f854b0c7612a2435c48d00aa013c0a187758eea34e2246c055009e1234660886b081a370a435c48d0a2601546e285d720c21da64e3863b210626fa246c40520c2123402780531972144c29889c70c4212a632089bf095226ea246c04f197a12340a38cb6891b013c663848d0bae1da2246c04f198e144c1fc80b1015a418443589990b8a152c1ec84db0b1a26fc281848d0ed34284662448d80a2013c659819b00a632e4058809f008a132c350845f08de33246618c9b052602fc246451387f202c4056809f009e171c10b863120c235cc6628cc70996144c2a585c50b32136c28183bf1afd144e02780531972331c02a8cc107f2006c005852b0a260ff43108cbf079a403c6a640058faa1f4c3c08769000a04926bfc04f00a632e402a8cc1210632ae3108cab13bd35ce2e3863100aa013c6b981431a7135461fe8d509ae7050c1fc804f0c62085c0298d1120c2006c00583fd0c4234dc27f854b079a12a46a6d01d1311335e2f88612995718ec32089ca98fb226c0df893090d3050c69e47bf87fa3532318c63102861efa318c40500aa014c1168dba8c5b18c436e862c8f7f10143bac0550d2f014c1168e48842f01540278401042e1a562068d38842f103410b44d582fe1dd2256c4ad1bd205f46bf44ad82fe05e46b944a98e16403a148c4310cc5085e2558401009e01546ab886918f6014c68b8c7d00a2335c25484ad07f2418405880ad008a006c0a18147198233dc071819b215e14142a585c50a9a136c2c6850305223cbc3b48f5f0ede0b8417187d90f7e351439b8d590d2a1a5c32485eb042e1fd426a8747084a00c46a98cab08d610ea148c05300aa013c1488d16a15f013c02a805119ae066c07180531a2e3cec148c2930522356439b8d4490d3013c02a806900ca21a46a98ce50d0a159c85450ad8d1a022c24150ab8036002c34286830795420e38290829ec7166c7b146238c461a5a829c19f20a542a605680171d5e05ba853c58d0e5d42961718f2e993f327c650817d19b5327e0bf8179193d1dd603e87750201428e02a804f080234e2850c055009e1004660509f8afe173284ec05500a2013c2008cd6a1370154027840119ed426631f89bea12f1a0c308509585720dea849c403081239e2848c68b0e5d) (ReplayFast.packedGroup 6 0xe420d0c1a11ced000e063800290bf0cc46f1485983623f02237c66f08dd0406340810090671a1442f482d81863eaa3a2c58d0e891f462ce90ac8977165425d47bf8cde40fa3dcc57f20291e662c889a08f0f19f44e6477d8cf241fa3bdc10f1b251dd638e87b88acb06c42b2465f8cbe3bc23b2c29f1d491d8e21e843b09b60e1c281475f8daa155a3a8c6e1064d1d363a88e928e8f075c6d0474582ca103238acfd51d0d1b2636486588d2f0d3c7c546238532088a292c7070e75144e0f3822089ab17cc33e861289171b9c17c4475858e0ca2237c3a3207d11b638685f10c51119661f83a3183d117e0f4820c881b136c2b643d78dd2210c1e4c5fd00510a4e0f78eec85173ce41af42158cfe17fc217866283cb1a1c15f41e38b2e12a2080c249050102fe01e808c81330194073819f1e6d018e028804f00c614942068099080a051c6654099881a10140dc80bf00c6103424580f907f202c404f8051009e006c0058101193a05fc0f184cb013233641e4888b09fa06620f1c48b00c601440278101193a05fc0dc80bf081a03e41fc81a511163364844872f08da1d320d2c59d03310406027806300a21034080840119b10406027805107f211bc3a640bf881a101405f8063081a14ec1fc90ab0ee902fe028804f00c6135484e8cd88133014465983ff0806377a04bc5990a0501f63448e9880f715e426884f080c71034245852509aa01ec04b840107f2051c027801b0016018c1e683cb09fa150403e8099195e11dc397409987f2051c031801b00160f3429e85410a5601f404c83cb0886038c05880ad009e01142378cad194201a4244838308be066c65280c905161f1c1eb850b0fb232c423284248133014c0278d1b08de328a03ec00b07f2006c1e58443079a13b40718053009e00c403e8cbf19d501f6018807300160fe400d83cb0886038c0278045013233ec67c8489070602fc0808cef209e11d40d3819f034a33f466d8cf300fa1cdc416862319fd040602a80530d6a18b465540bf85160a4c67786b519fd018e0a380e307f2014c02780450036002c0f18063006207946ad8d1b19f612241c1819b02fe02fc04c8443079213b429e854102021a5c3b8877b0e86085441941e583c60fe40a38715088611b41df8f9b03c90f5681985d083cb00c40718053009e079442c8cea83cb00c403980e307f2013c022809919de33e4827828b09120e0c23a81a7033e069467e8cdb19e6175c830854b0a0a01f43e883d480fb013c02280170ec2079403e8ced02ee413223ac045013200c4039806301c6013c00b8f2f07ae0b8c3b081e519e601f46768177209a327a04cc03100c6038c0cd80bf013221aa0f1c14701c60fe405880ad00a6013c02281e308de1c546568ca11946110c03484890706066c22f8ca501920a2c3e383d70a0a142c3ec8cb1084a175c232c54d0b89117e1fc8715042f11b47cd41e387f2051c0718053009e356c68d8cfb195e12241c1819b03c634cc10b81250f061f5c1eac62107c5085e04f800b0a0a085c830854b077e024413d8e2e842f11d410b41e387f211d40278d5b091201a40298d1b01c60a2c3e3850503c6085e29e851283c711d404f800b20c2152c1df90910121025e04b800b07f201ec00d83cb016210ec1e4867d09fa1cba091c6990c59025e1fc807b012e135429281470916038c2068053009e0114221846b08be078c10b8d1b19f6066c0bf80bf198202663b187610efe0f5c092809907aa048a10bc48b0062135429281470186426c0cd82170f31078e26a840d009e078a22fc04f00c6078e2008cae812f117c38a407b89aa14940a3848b01c610341fc80b1013e014c02780450e8e1d7c3b2807b03c6066c04b84cb088611941fe8d151a5a32a414580c902fe33043b083d688e7148c2a54097828e1d940f180e30b8e175c29e847306fe00cc04b896b0a75025e0cd804f088611943a28097091e1e64658474580a6013c02287451a1e048c65247458336038c029804f01921e64651877d196111ce0cd8053009e34546968d4f05160324285848f1e75078e02783fd19e901ee20684d50ebe1d943a38525028e122c0718053009e011403d81e309120ff468a8cf51a5a350c145819b019242920f1c04f0f7d01ee20684d50ebe1d943a38525028e122c07180af00a6013c022801908e633e468c8d4b1a62066c1bf803301920a2c1eb87870ec21d140f281e31a4e341c03d901f049e339c186817902a901ee12c827700f632b23e3c19b01923cea239c40d0706122429284d50ebe1d1c0a3848b07f202c404f84730f8e266426547c7828e177429e872f070612243e3899988860ff4029804f008a345467a812319511f1e029804f12d634541158d2c8efb069c28580c905163cea239c3f908e602c404f84cb211211c439747658eca01a4027877d08ca1efe1fe8d4a8efb0fe4058809f19ed1d96031804f07fa32a21ebc77d07ae3d7a3afc4d50f7d1a5e0718f3b0eca14143b8869687af0f5c092474789aa1494206848b0f7e051c1fc80b1013e0154029804f0d6e1ad43168d511f36177484584cb215216742388c9f0c3a224a38ac0b1013e006c00584cb0a7a0f2234bc10109da152a318c36b0ba2178640787c68a4b013c26a8525214634f2292c40d009e149426a89988a4b013c26a80531a2214942368d368247)))) (q (q (q (ReplayFast.packedGroup 6 0x26bc2a84f59860e3d32778cef10e550b4616390d92222434434182d1212e184c0b08f58a233053423a4cfb883633ea88bcc2f17122a4c37590390ef62bba88ac7f70aa5444e19a8eaca223045c10582dca21f23ac341818b1f920b7437485f51d652a765c98335153944363fd87ed00f5442e19d888aa213106c22c509986924262883c49d08753ce61ce8ee485a31a0c8728f3905a20b4c1d647cd8d4e12dc35c474383d243021d3c7430f9a0e9a364c4231d2e1fec3fe8fd310421b22882d0ad05fa42a428ec15d0a393d6e2f58ced0e9608d47ad51038b421cf266bc68319ad44062d08738980f1a0c30c4bf5980e2fd287fc707217543f62688423073a12ac87e84f0a1d313445238a53073a12ac21190e921fb115c3ef87ee92df1bdc4b750fb8b4236ba4b7c96f00f539ee3418e7a9dd33ba478650f9a1f219e43388a98a1f32ff43398a80a1ef134441340cf8326065c0678090a1eb108c66a50f389a23a5a876c7eb0fba1c6c368871921da13c232fc71b0e32315a28ec70906aa0b346b98f8b0d4e197c2e2851d0dd12fd687985810aee2fd2879cbf70af630a2872d0e51dc2184a814c5f1205143c65d98581178942c685886710ce62a12877d0ef0ce219cc54350ef982619e455650d18bee17d486850ed98160e745ee47998b721e62875c335107943a603d84f10afe2c1a873c71b0e3230b257ac6f70de62bd2872c6e50bee424a871c57f0af23162870c2ad06c9437e62c84d1186d43762678da899ab15e466a50b7804613ac85b50db8aee30ba86cc06d003e424a86bcf550b4626ba73fc43d093a127c73f50d58b3623aa195c329065601bc86650d380da01bc19550d1a19a00a4867c1612125433616882d300513eee0368fbaa1973c34864c6f70dea2b0a84cc32b065201bc37090989aeb35d485d50c786920dda862c71b0e32318a861c71b0e322c2a7fec84f1ff9353e6a78480a1830a5c128509986923bd419582a30e752bf637a86f715f90bf616683550e12426417e50bf816e171285ec3270cbe1ba285dc3490e7942e642087f71d2d42de16885f70dd142d685a86710ce62a3a85acabb0cf23082859c1d306f142c65538679181529ae535867917053ce63088f390c31128e25183ee99e71a2467947a38f461f141b2836b067606e41938199046a01cc13750af86761cfa856c2cd06aa0ca2855c23521530b341aa83269eeb1c6c7ba50a58fba1f0c1b550a3870e10fa0c0c583030127c651f867713e10a6614c86baa14342842bd85771829428662c8581181942762fe86e8a137426c62c857d1475426e2bb8583146d42661498326a1270cb419482a104a142463fc8f0ca11701e47eb50898e161ba2840cdaf17c541fe337867313dd41b68368a270b0228ea836c5890b063052827d04f0b02160c512504f981e162451c504d8b1a136c021803f0a0540fe1568eb4a06719c43378bf89fe72bbc2bb8af094571a1c7f94a29945215dc2be8a2a945330a42c18a2883cb1ae40f286bea03f19dc3ee501d89a2403e2678c469467161c5195003843a18ca701ce0308793f5619d90409f9b18247544cc1998220027e5c6751f830e8c6d44a338af215fc5194fab843a18ba7cdc14d046a0cb27bac4d11b513d7619a8856980f15e42c2857f180d3d6e160832c9053131435f445b846a33f2135c3a30b0a209441488110fc211bc135845a93171afc31685fd1e9d0f0e30c86130786262a792c33b1e493cee7ae86c09e731b947704ef18f923d4a2b4c5690dd136a63778da89ddb034435f4ea5897e178a742c4bf0d713a0e25e86b89cff1bfc39c4d7188b635c4306409580760252131c3a30ce21bbc42b883d10d61f84408845b04c611ba73dc1f919ad38263378e089c0702dc0528e029cef131435c4e5180f209c2717c81108dd306615584a70d812a3660c86770cea2a3260ccab30cf23062704c6730ce22a22701c2bf1b6137a674e8270944701e442b87e108b528865118de9144216045154de98b0616245fb4a238b0a15fc2c38a229bc700ec0474ddf945e16245ff4dd5837e21426e2c2ab0501370e3cb87c9037e0cdc1968327029a0cec7eb836900e60aac1414dc18ce219bc60d4db18926127c35e4d9f89d205ac2b64d7f9e1a211c40b87eb09de13c26bac6e11db935ce1aa87090e7933b63388cec9acb400c27c4d5b871a126c21d47518ea21cf26aac7190bd219bc70147918f221ee26a8c7070dd1353e22084930905352e7808556904716641e088229a8706fc19e8caa9a6f018c4ac4d3380c62452696cf050635349e37a906e935f1f044d74d0789c600a267fcf5b1e1933f63378fcc99f7053432b4cf9838a02e23afc3550e121d02361c75f0d861b1432c8cf79bd6155a3afc841193a1fdc3af4cf58e0a18ca679c3b71af106b61cc861081df06b4077816e99df3bec2204ced8bd63272673c7010c51336e27286e899ab134466a865699b3190c5054cd59e0613c2660c7c906c91f8e06587e290131fdc404486390c60da265fc5eb1ef132ce4b787b8996320644128658995f39443dc4cad837e32ae6ba8e8e99530f0c1048616994312f41db8418993b1c647e549cd837e0f524d0c2a30d7d21ee031887a9273018c49c4181837e06024ccc6f51fa525ae208862c91171bfc39e486b8e3219bc2f48fca8a2f16246b243918a2e) (ReplayFast.packedGroup 6 0x13bc16e8ee1029a43bc8378335155a0df454341a5834a2e9238acc6d18b22abc5d388b5182913be5519039160d109e393825d0cbe0b1c3768c35152a308c614866f09a63e345fa886b17ed097639382c70dda3c540c58f8d119a2fd412e877b021e0b740fc8ee1029a13bc38a90c5084e21b245ac33504c5109e21386ed0b463d5448f87ff0746215c19a8a8e90db318c45a8c0c89df2fd41638a9d2196292c42386f7102e1fac43684ef09e20e8c5bd82d116f11c5654290c3149a0b44581845b15c1109e602845b18a509763938f8d17ea062c46682c70dda3c54873877b021e0b74770814d0e2a25dc12e8a9320723a3c2138a90952740e4549425d985e2a6c620825d17fd1c565c88b8717122e3c5bb86f508461c52542c6ed0dee21b407c82dd03f235fc1d18a850e360b4481c8a82950b2a14605871920712a765d08bb108b62e12526cafb149a0cd46934a4b958a0b44561486d8afe3c3442387eb0f7213cc36884d1153a21b24bbcb8315de2bb457b89771495304e0b28475058e2a9c39a89c098031aa415a90b301712ff61d183a1176d195e211865684c71c64131426584ca35c2435c84108461fdc4354b9b8046433a435c5571f3621aa5c5c335207d2df644589750b8906965cd845b16f9022604481a4952b2a5419a8b8a951b19b47578a8c973f1bf440c42638846098a381c7031e5126be26984230b4626ba5c1c57f1fe52b1e2f48654954f415c8494a6b8f4e207a527c57f0aee30aa4d9c57f0aee2f0a4d3c71b0e3231724c1c83f0bd23c624bbcf550ffe1b0a4bacf07094a222a215c5bd085615ba4b9c49d0b89259e5ce83351549195e32b892d9bd6194a48fd10d21ed2476717883c923319145da445b88460e8c03d8cd50fde0534410845b065924561d190dc919b382454648c1a1260cb4011802709d607d245ac7190dde0e8c237881d10361fc441f84f1099e2a723f0c027216d1d9e1538f608d930594364418b83161c9e0b282c70d933b8445e46c38e3219cc7ae418b90b6062a213cf011ea90b4637a8fda835b02d4265418b91d643545fa82c71b2e05740c582dd03f2080c12d81ad0cbe43bc1688c57186a2ab46098ba50dde1f82168d0d5058e365c0ae88eb03160b74101825b035a43bc32f814d17ea0b444c18a9518522fdc5c588b508460cd41568c370d861bac11a8eb506763fd2168d0d5058e365c0ae88eb03160b74101825b035a43bc32f8161222243645fa86ef05a22a8c4d38b9b21a23acc45a833518b2349c88d8c4285a343bc16388eb1b2e062c16e8161029a41841688a87155e0df687987fb10921b2474782352152293a168c6ef21de0b1c88890d905a230544b38b7d21a23acc19a8d2722363002168c6ef21e61fec3ff884910ae0cd45d386c91d1e08d48548ac684b70d247fa912104a106b616388eb21aa365c0c582dd03f22fd40d6825b21ce30b487c8b8f15322ff478a8335055a31043758ea084b706b486a8bf50dde096c85889b3154e2e7c45a8915066a318c3638f0d108e0b44876425b835a0b1c4758d9703160b740b0814d21b23c54460825b0e4e19e453590b512ea25dc4b98eb3055a44141be8ae90dee3f4c3e287fb1ea60d9487b8657037a070419f85a50ece109a460cabb11820b443238a7c84b743545fa81ad0e360b1c6cb814d119a096c5c148cd835a3c544668bb1125a0b443238b72919b1c6c37782c711d643546cb818b05ba07e45fa87e1866a0ab475041ada1aa2fd438c81ad21f23c5488b8f150fc243544578a9b05a2191c53847e18e323c5486a90f9058e23ac6cb818b05ba07e43f08bff16ee1bac19a82ad0e563ad43d3833b223e09b23f0d0d521f20b1c6cb814d04ba0b1c86c9111123a43446cb814d0d060b445b38fc90956354486b8b8684bb108c38c83350d8608d47fa833b04ba1b1474b82ad1981097619a87dd1082215c75a87c30fee1f8412e90410aaa172422c41ada1aa06b43388673115622d466490b4916b1bfc46641ad8e3206b478a891921aa2fd448a8aa9116a0b443238a74923306b478a891f17420b443238b6a922b0cd43778915136e331c81c88e0922b1bbc3ee8847058e23ac6cb818b05ba058488890d90d06434475982d10c223f241cc88431aa236a437884cf1e1a311a0d6c719058e43546cb814d17ea06b448a891904b62a3c664c8ab05a2191c5374919970a2464168864716c9096e19a82c722224364341825a922b0b1c6cb814d2222436434186ff04b6233448c8335115523361638d9702c24364168910e84b71bbc4208f750fee0e6487b8f550c2216848688cc912c106b616390d51b2e05345fa81ad058e43546cb814d20c243cc3fd884917ea096c16888c5198e3a3c44f425ba1e61fec42490fd14fe3a3c36490ab21d106b638c86ef21e61ffc42b87fb109243f421182c722224364341825b066a06b41688cc7119a3a3c49841ad922a43440d68cd49b2f1a0c872425b88461bbc38c82c72222436434188eb1cfe43940a6818d19aa43cc1cc87fd0ffe184441088570bca434432c809f015e096c13282bf1b2d449e2718eb28e2703e43895121816e0a8c89046c989a21b22892c51b0c5d448629285c50e7d3a8675a91211d41448e3e08e96a2430cec88fc2351fe944763e18f52a237138c6a85119866a210475a87f70676446487949af8aee)) (q (ReplayFast.packedGroup 6 0x3e3446686c908d610ac8628c2f188e2454606446b8a8e02121b7c3a117690bf63228bc28527165c7e7873884c713442698c2684b71bfc131418b898212cc05c4085858e021417e836f0316096c32f8c550af60a4a1ebcdeb1d2d096e16380850cbe0bf40c5836f18ce1c6455586731e2a31a4375811b05ba3b840ae825b174640e43bd8b0e86df0bf40c5847706de15dc2bf8c5d08d630ea1b7c2fd031611dc042846b18ba269c2cd8f1518e61bac55989d313a20b1c08d8b9b05ba3b840a682d1189a13641b785031756010c19a83d718de1bcc546906e88d7166c26d81650e8a15c424e811b08d511de163851d010a197c3d1436f82360b6c16e859b09b2149c2818823041a07a41b7819908ee3aba28ec2c70a3920060a6891c8caf1bac693451d8ef625dc042859b10021bac38c82fd0316046c16e81f91dc2053429589670a3a15dc1688b95153e19cc3ee883f0f861e941568f5304e606e403981988a3b046c295859b173a2a9428e86730cae3c324b3c96705a22e5419a8a9e92ef021426d8c1290030bf478a818b156a19cc17e8f1503160b1c042811b05ba3b840b28c5f02ba05340fc8ab504b62eb415683350a56313c7aa87fd10021e943e4826d20360d9217ec2c705f9247e15a837a8aab194c6f5855488d7166c281819708d61d8a48ec7190af642e2436c70b0dd20f262fd83c890d71a141da8f708f47046c16e8ee102ba096a393c3af0a050bf632182fc8a4f136428185270e2b010c1e58713804e083217ec2fd1e2a0214322853f17cd0f5e38583d68cbf059419484db0e8a1cd455342fd810a190c17e4657855a1e8a28ec6f50dee2bea17ec11b05ba3b840b2815d05fa096e12d834903d20c9a17ecf1502360b747708165218a09740a686ed05fa318c5d88abb0aee0cd442087f71eaa14ac62942fd9e2a046c16e8ee102ca0bf42bb858104c510ae5d0833515510bf678a811b05ba3b840b2814d05fa097421586450a7e29fa215c52b218a1bb431c864508560cd436182ad0ffe3ad47aa833b0f623142215c53f16e90bf678a811b05ba3b840b286450a7e2f7a130c4e30bf6422212ec6770cde2aea0d2cdeb19f902160c581a504c20974618818b058e021484c834902ca05747fa8c5504b607a476b82dd05fe03e482c8b0e810b062c5558c670e3219cc0428c550af22e8c37582ad22320a4e7c68c0e810b2e8c19a82c713761bac0b28591215a11d41968b0f06760d6481c8cab0b0a06e4607819508560214818425d84c206940c5825d213205940ae8a4f05fa0d241638ff504b60a4c0f481f71dae0b7417f80f90a3a1fc44268f0d0de21bd437986f721761cec85e8b13224a2bfa28ec4f30f7213342688d5118890bf60c581a504ba42640b28c2b149e05740a6834904c20b1c7fa825b03d207dc76b82ff15e61bdc7478fdb108e30943e087071aa242ec2668f9c84bb09840d2818b0cae14740c582fd058e2acc2bf8a511d1e211c3f587c104ba2a9426884f301f20b74770814d1d2e3e34544425d858e05943cc8ee104ba2a7a28ec2610316069432b857f0dd6062c28e8bab151a197c4d390390ef62c5232fc1650cbe42b43f890671629197e16381650f323b8412e8c4c8a3b15fc0c5851d0ef61bac38c8673066a1b0c3ff87f1107a40e4163865f1612134427980f905ba3b840a690f31f1a2b9232fc79913322bfa28ec18b0cbe0bf685682fd2152059428e465f858e2b2437b865f173a3f4c3fd87131dc205348798f8d16fd1c4e163871305b9197e16381650f323b845ca82dd01f232ca32bc6570b023e345fc4657952e30ec33986eb171a0cd438c82ad0c7a3ad446f8c3884c3069478a818b187a0b1c7ac818b1e2a2ad463986730e3231a42bf86ef175a1b0c3f887ff04c2317c32b8475029a43cc7c68c1a8caf0cd419d903e84c30b1c0b287991dc2313c12ec2dd01f21ee20d2c643034a1e6412e865f0e0e3c546368c3718b2437c871866f04c221ac78a8c6d0bd219bc55786ed174e11d47fa814d046a0cd436188410ffe201c2a987270ca9098612e8f15186e06943cc8f150692438c7c6871484bb0694130825c84cb1a846d786bb1f1e1ae2130c7990e0e0b1c86c886d0c861e643838f1504ca11d40a6826115762aa433785e91f1a1cec32b8a8e84c309947fa823508ea053478a8799218a15fc38386ed0cee09845d88c63066a134442b873d0ffe3e72130c6770afe1e6438386ed04c20cd44208807158e1a3c39d46578d1e195a132c2c70f323c541328abb15523e3445ac45b151d09ae2e0873884cb3c5433b833b0f3243142bf86ed04ca2e2c5d842658cee0cec3cc90c50afe1bb45c5826084c73e3460642618bd219dc5d08f8d170a108c1d1826304d61964130826490db42641a490bb02ba1cec2e0825b003230023d1c8490f450976321825c8e4f1684347874084bb069478a8799185e15dc62090e704ba1c1c393886b858e42641a490bb029a1cec7fa85a10d1e42f411a84cd158e37ac2a94727858e15dc54d825d0dda1c9c266886b067642f439d486b97162e42393c57717221c9c3768a9b18821b0c3ff82c71dc2053474b8f8d17fd1c9e16388bc89df08d43478654834b0694213c2c71eb10df637687191239097633b866f15310696393825d0cbe0b1c3768f15084e3e348778bf50e2a06943bd810f15fa) (ReplayFast.packedGroup 6 0x17bc17b4f258dc615b42b88395220d3c6624e84389e0b17e43154db19b623c0634e866286e7072c1a68372886f10dc2b54ed585fe3c7a5bfc3330fb92a6617f8fae8f1b0b0c2c183331fae0cf43c68f43062d260e0218b7e82570c0409547db8b722a622a9cf050aa51e763ee841f0f86168488583668edf1bb44c1476198e608fe33a8c208103092c120808480d30e0c244804d00d2067c3b78f5f0fb61e743b08425047e054c0404ec583e60882129c48907060f720fbc253049e07dc3314ea18be6199274fcf250d7939fe34d86ba9c871a6c332440d8b1a1032720c33b220517362d085cc93831b8436f81651fbe270271ac8dd0a6a234226bc0e309ae143a717c063127938360a98f5481d303a407184f29c130b0c1724e018776425a6d2c57f21213686383805500a213842dc8522938f01540298e490a16393a4a3c05300a21b9436e82f8922b24544e380630a92251a48ad0831229000628580009b2f0b0c19e82e49aff1a1c15c86ba9a4f1c348324ca98e0a18ba62ec55d0cc51e4e34087929863129c20c4b1985fe402a583c683077635e2519c30105b5060619b8180945319ec61847458b221d12435c59910d522d65198a288fcb1a3465447578d123daa325c591116911f63458c5c88f71c64325419b80923cba002c049000900be23e872d08f5001e0cd8b068007102401780588003000c20187810fca001c000875680cb01948294b0b806e3c72581c6ed203d2bde2bd883c91df162c69348ed8bf60fba1d0c547163a0e842628adb11de23b4320863b162a2c64574c68311d309943d845df8b0a3ce21d0c5df15d220ec5818d7f0bc616bc29e85470a8a2c2c57b8b1d15b6134c37a83a111d135fe2a28adb0a8e174c6cb4ae99afe151456d86a10c762c621d0c5df0fd61f046d085e30b4216bc585857900f615441cc839d0742106c5748f7d162936862ba859509e20e745744d97963a18ec6d78b189aff151c58e482b81ba3d122efc5d90bbe23bc47687390e7a3ecc154882a9ae3077c69445df8dfe2c743828b190bbe23ac31a8b149a9b1a9c7004d2f86ea0a7614e81aa9a530d4c1a880b89a4f16bc2f14cfd837e160c2e64cf98cca1d94319448180d601c42404cdb80da01c42b84127824e0be24bbd0cd005204140b084e512ed0336066809099ab17d41d9861096ef2ddc5bd8585171133262bc858512c9331e2bc8f74998317ac5d74bb7a1e215fc2c28bb699671c343174a4d878a2932633c5810cad31762fb82010c25315e2118cec989b17dc6114c2d89c60e5a4bbc12901ed1a56105869483cf079c4bb4195833206540848c2c98870b148154c358d3e300435e426d847209b25bbc5790af62dda26ec3b309ba140a618c6990cc930b60368028985730ac61b858117fd30ae2bf85851829264673189911c692dfe0388b7e985306d41944c238d06184a609c57f0ba1303e04e80a9057d302e04f80af057d22d60b188b4973702dc5cd4c01852e0a743324bf79ada1e1a5dac297049d06b605081ac974b02cc79a4b9b814a0afa5c9c1e904a92e3e16382da971b08e474f4b8b89961af25c1c1af02e92dfe1c3802896f310fc2fa83870c2d2c1e071812495fb0ae41434afb872610e2387caed0e1e449a579c33521c12bbe25f9008825704ac4bb8fe1054a087a576c2c51b492b8611c8270958f1bac33c9038958b164427481631232441c2b849198b2224642b6843b02c63b52561c263201e30ba559c15f0ad92ab66d8843c952b1b0454a86ba8d2b3acc54e810905b5100620086948e1f1c3c66d4aa78cd21a7c1274aa58c261b942fa85f705ba2a8e0848028953b0b241658028949b0ecc5264a9989c2246254ac49909952a4e24b84ca9523390c2858dce951b34bc2858cce950b0a9c10f4a4f8d9613c2526c11b13a1292e2c084ab0ba127461de82dd059200a24dfc67121f926ee19e832f1955269e08d82de838b057c0e2819282b7056c08281c5032125de3878f2692cf2d447458b0c924f166c6a6490b8b3a242a0e6c1cd19f1208e4118e41045a34a248cc5910ad5245631e89be918318f449348b589d215b2411c22b04663442400c6eb1c190d161a28f9288533b2c76284291d9d1e8e268857908ed1d160b285708d930e141f9465f8972132481e452786920c9a0ebc1d70a7a021228ec3550f61075e32181d689b313442678b9283af0b1c0eb442b874610aa260c5b31b5d12ce2d789c083af075c298808488ef4454420446b810a0bf62cb872e83af1b240eb8f8d05fa11ac2bc857b17fd11ae617858518190bf636480850a860bf42bc857b0c8a2eca17ec0850a860bf42c2891885fb02142a182fc82bb0d640ae832888b707446d0442b87422efa1b7c3a306dd096e1ab86a90e75075e04290d90b2e096c0eb909906920de40ae8327052e094400c872f0d660ad42da873e84b73e3446686c908d61bfc12d826309821b2437f90c50e0a1bc437684b30856116c31c8c1e88572e445ff8c3f066a108c48e8841029a3d6a12dc6ff218a096c2158c2f122a311a235cf8d08d63c5423b84c1953622d455d447788d63e3478a82630e36233423b84b398822ec461083351f8111de2358f8d1e2a098c46686c9010a436437684b308b62e144bd86c311821ffc0a6815d08ed12ce1318b9117fe0cd440088c088ef154c2d0829288d7))) (q (q (ReplayFast.packedGroup 6 0x239c05480a711b60d7a02fc04d0bee01c4035806100de01b41fe805f02b221bc47989e71266434c0998913082e0cf46718d23194e351c6958cd3047608e411e80c109120e0c0cf80e700d2026c79b84230f1601dc0ab41a191ce244a0acc04d00be0ff4054801f034209a4112892b11ce23d420b862102b2344a134c0a9003e17c43808faa8343013402f80a9003e068437f82690be23eaa134c88b0b4202a400f82250d061b0425385d70a52153c2d586830bee01ac03790d3121e09a42e5880f0d860a0c45145ab98f6188463b454fa1a6241a294c8e7121910962c189cc8343013402f81a0882f01bc0368d251a8a33920d0c0ab0152029c00a809d00d601b437f823708a63c8434186c1082e1b8c3088415028e050c0c881a0882f222c053809d0d061b042eb807100da152429b8a931f8e2df20d0c1a11abe358464f83111969068644b863f10f9017e0d083fd00be24ca1fec06b00de434c0c1868b0505017e47988e712260cf44798015014e02ac04e80a908a617dc4f3806f00be278c1098e3b060708e42d688c680bf027400a80a7015602a422985f119510136026805f06050f7605480a707b90c0e0d089d70c720c0a1eec18306bd0c0e4f180ab0152029c00a809d08a61a8431642eb8dc2381202fc05f00990a3e7f9899484a7083454c405f8342275c02f86390f62278a02fc1a12012278c1a7809d001a017c3508417015202740f241a1829208da0bdc68f0edd030e037806d10a9013602682eb01861c0c804415980de01b4686831119b9030e38189e2809b0bac18180a9003e0894038806f009a030c68c8d491a3e18747cf89dc809b0134061c621139e278c3108fda809b3f7c054801f044a013466688e702650136054801f044a01c468c848900d6328c0368cdd00de343402680ab014e0184073819f07ba347439b8d13051e0c44129850502f617142a681590f16026c06080c31a1e1ad468d417b8bae176468d8ceb018605ec0d0425380da33740cf80e700e234641fe83f904a61f543c0812487fb01bc686806d19ba344c1888021001a109431b83fd13ae267468a8529079910960378ff511f10f760368cdd033e01c468c838309120084006850b0a9e16ac40288030fa61f641ee842507f20ff422183cb1a29352668686511a3d13fe27f83cc9907003454c907b1d4d0bae3d8832b05d608dc4f3807100de348469d86a10ca23502473c06f00da3dba175c6a10152007c175862c86571c142fc8f74860701c4037806d1aa63494672830320c2275c6a4872d19060cac4f386511ab21cdc6ab89b91196163c47389949a933f843828d490e6e0caa6a2c3111a893f860368ce500e23f82195c06d19ca01bc6928015004200346a2832b0622244a6a4c06f1a4a01c46a98d590c5219442fc89e691cf25f48008d4886073f7c8048639046e02a400f821f1a2e084c18188e6a01318e44eb5001804200344be83cf08463fce46589b89eb7008400684c511323d6c20c4d49874635227f0c56f1aae26e27efc9e3139e3f6e322854912a90f0e34483c28ed31a2430847578b320efc3b487569faf1c6433885890fb93f3e382909c893700942738fc7093615aa7e4ca2f0afe28ea7e0c5830afe28b22fbc06f00e205c2080c24902020a14068808e840317dc10087569d2b16e474a4f9d8672160c3ee4a6b8cee09cc535860c9f3707742a54003818e000a7c9c5c11f653c1e06986c09d471ea44204d2f898e1b0267bc55508463a8c36a8cf68aab19c4211857b0aa9188e124824d0419088e11186230d7525d6184834912ea222c6978f06864b0c942b290bc9a5f34bc8634dc5865e0cf47458365046a37127c8c1b50b893df619e8f618e3a0cbc75a41f1854a3cb410e81f105b10bb61528f6084db0cc413641f38dd218cc0f982ec9eeb1aac31442ed854a0bb410e4ef787463bda7b8c68b0c250a76252829c9ed71c1c2e1873c9ebf129424e8fc4985306c46144f5d8e0a1aac3154e09842638227adc3cf0a720f2a066c58b0b2e05ba01ac03501993d2e01d90089def3b942678ef69c43134c71045698ad20cb2514c5f914513d1634486189e73166c2814f358d323f12797c17f02f235a26cbc6fb0426365a6dace8b067a3d2a6d5cd290e79368e37785870fb9358e6d58d629abb368c6ae4dab9b6a05ec6d54da39b4605ec6d6445388a602e2794c2d706f507d60fa824e9aaf355c2a78d529e4f12747c8438b87160f2a750c1f51ddd2a26343868514fe01e45df4a8782da0a7e007829e95070b0c18b449b836205b214fc025079507be0f7829f04390e3624d838d07ed292675388ad858a0bfc01f82da91570e1c883474f8cfa3a82025c04900960ba2387c4311f8d0a9e2c585af0ad9088e15382228bdf168c80044af8d4218a2242c485095d0eee2c1841e863f2a74014810705b50bde45588ad063e0bdc547864315d22a2217bc237063e0bdc1858a8f0c86191c5448a6f091a1a0c1dd839915022a3c52485ef150e15fc74788470fd63b9429a8a828bdf13143a7431f951618f48308a8e85ef0bdc3818a8e85ef18f4545870d05ee2a0c7948a8f0c86191c5448a6f091a1a0c1cc83bb15020c7c3a68ee485ef1c3417b8f29151d0bde16288ab115a18f43218a8b151217c43878cd683cf0c0438482f682570c0416281e702550bde1628ed5069e) (ReplayFast.packedGroup 6 0x1dc83d825283cf079c03b4021802a00841fe44178dea2002209c6750ce2274a207c06b00da40ba205c5d1027f2664406402180da01c42c7856f0b423f1c27084cd11960054035802111321a1466284bd1f06103c205863b127604fc4a4440f8dc61b7c257440b931a04fc4e143fd87fa26b40cf864712890ff63218014834b1a240d243f19d1e3bfc745438391962214188c2c511ce1dd400a86430c8e18f4448887d112e1a0c2d690291af233cc2668399013636a2186c8e711ea0c342fb85ad125e08e4452430d91ce23d40378069061a0c445148239125d01a600a907b00d10c4600a864311750a3e11c828e861b0054492863512550c0e3419012851f01c4035806f00da01e46ca8d6b0846054c487419f897a067a134c8e7066e0ce419988f520f6228a10ec21d00e2222411d857b10d6220211dc23b0b0e16242c1895f047b22644c2423b910a16142bf888111322232112c57b0aee24dc44c8948843b160c2be8d6f113226a210bc01500de27142fb8a29137a18d44e141a58b320efc240414f829e25a42bb8964829f15ec2c089a881cf0054321863d1176335c45f40bd802a190c4b640aba0ea005204dc8790efa0bda034c643124901961978862803b33244c0857b12bd005600e801501560084032853f0039019629583ee803b005403280ab00420074006801f1b5e0fc429a83f680cb039c03489e70e32026c4e489950afe1bbc00a80ab0042007c2d0814f07ee278c28f851b1b3214842f589b909a2069410b897d084619c40d085510c36187c34886930ff61ff440c87df05820194341860280cb02ac01083f70a0a01c403686b90d76129c2098eb908ae11641d189d70c3241746fb8d191bae02f403242178136039c4e489950afe053c00a80ab00420fdc6cc89b909a20694006801f003a05441f841a581ce0054055802107ee36644dc806913ce278c2f5800d003e00741f885a10d1e06844be84bd033e40220d0c4230ce224b42a8419f80e201ac1db802e829f026c00a814f0d42055e04e848d0d061ae435d840f042e3e020a7c5a101ce01a44f38719132a026c4e4801513ae19bc2f486a10a2206842bf86ef07a602ac01083ef134a133c0a788f30d2e24cc1978da9074625f40a8c6851d05053e37e82c30a1901a60738068827f15fc038806b08fe120425383991e25039e00a80ab00420074006801f01ce0fc429983f681cf1c0c05488e7014e039c1af85490156008400a83ef0a22222a09bc0a9014e04ce1af87b0826308b41198db881cf0c2446b409b802a02ac010809b0a5e150c1f7409b802a026c07388c70266239c44c897d026201bc51489e7122608e43b689b9084636bc061883b0b421a0c4d28e21034a275a099c6a1013504c62c2857b051d039e04d80150d0e030e05580210d4220ec35c84c507dd03063768d5481370054055802107ee003400f801d0a5a0fc2030c23919d9017e37086e50c51015e7a18e8a809b01ac0378f56808f10142054015a0c20052015c22d046608c4713401580d2015c02f8831002a244c83d8084802b017c83d804d045a01a44f3805f002a015c41889c9046208cc03788c70ce608e419882ff1daa325408d89950afe030200ac30d008e02ac05480a7002a0274038806b00de01b42298133060e392c6c28df11c9238e46e880bd005612241c1823d0476026202fc06913ce01341168047015602a40538015013a01c4035806100de01b4499805f08a623cc473891302660d7c19e8e3b1be6361c72a8dd31ca608f411d80bd0056067c07384890e91017e3bd80578342227403489e7009a08c4119822d015201bc00f833300be087c10e805708da1a3c0618131026e231c339823904da1e7c7a188070caa1b5c54c82ff062a398c19d809a826f1a2c39785d31b2104c62d680a9013a01bc03682bf118e08e47198e631bfa0b5c6df40c3913a01a44f380a9014e027403789c9018624cc0f081bf0b5a0afc46382391c3d030e2c1833300d2279c06180c10ce641ec46340c380da1bbc4ca88cb05fe26e40a98c84818301a44f3871d20f62e3446340578152007c10e806913ce0134119805713ae1bb4322866f12b63d6c4e4807f190624ca03fc58306661c740df90a480d301bc2fb89d70c7228a44f1405f913a013402f807f018201a4035806f00da37b46c08e2502fa0b5c6db40c180e201ac0368e2d1b1637dc0be8dbc80ff01ac0368d891bea38ac0be82d71b7501a6327804d00be01ac036840500d2360c6b48c7f0622054c6c389b906da232c49989950b0e3d82034c3830912194411e82390476011c030806d017a00ac0348dfb1bde01fc03684490d6a37e2034c14f02a23cda02fc04700e201ac030806f00da392c6c28df11c9238e405e802b029e05442448383047608f479b404d815201bc00f804d0bee017c060821f01861c0c4f389e31226055c03485ad058a3d34463889d047204c409f82f30e660be2098c131026e357a0abc04d00be030438189e30bee030c48989e7003e02a410f806f0606055a0a2c905047226d209fc13f0c3e187471e413f9cd6188471f406980d601b40a2813f0322227403486211efe35740bc815982fa35da060c04d00be1a84236409b81b60dda02fc05f0182026a0abcd250c423432060c5ad0099026e054809d057e01de47388da80d312b46b1405f80be)) (q (ReplayFast.packedGroup 6 0x38223fcc6831a5d1f7e0dc87d98ff23a4a070c5bd1f65017602e808301c11f5e37789288fab15f40a984768fa71264154475f8e9a40523a0c5951d4900f61e383cd007a3b2a335c301063e044c78f456f8b7e19ac2b7856b035e1b7c3a040f5817216f435680f50cd71cb418640f58ade15ac07a86df0dc642ec3af8741204219aa2ddc5bb04391e8e19c80790b123a74139478b8d563f1433586810ec91e0e37686ef178d1e061db909689ff010427f471785b21b8438b477d88460f5c329477589a6111c22885511e063b9201ac0350295036e1a780da8edf0a7439e47559e2e0b92095c12b1f5d0e0e33e83828e931c7416188388e03179c37c86da8daf34a47b58d4c8d870edc7a2429d86ee0dd414e873a8d3f1a7c4f5832f13d11a7e19a833113f51a4e19c833314c11a463778d6482e705b40b981b10ad519561c783ee8c9f0a947cc4109822e04241e4463b8e3a2dfa31bca4f1e1918c6241858f088200ba310c69b0d2d187e18382d887c7123c28583e28c3b3afc39e4493892610e20cbc03f0076065a053c1a903c2028c1af409d813a029c0f040ed81da341a30dc6b1040e122230ac0eb02dd12be103872d095e401416e45d989d2139c75945d78d3614921b4c33d1d161d541b445b18b620872148c67f05211726013824f04aa0a8c10a45ab88623e7a2adc023001e08322a7c71d06664212142c6b10c2908c6340824905090336066872e844f082c7f8409b8cde1dba03bc0770136089c2e48d08844f38c41168d0a80ef01dc11882271a3a172468d451f822e147a2a6c6870ab5150e34f8f888a672a7416e43c1919e185204bc3c1012d14b64568a988a530b141808ddc8a430c047d743ed8bf60fb431440db858a2a6417f837506ee036c17a451f840a3fc2286c1b112e5140615c8374871719ec3c3838b0cc512be1d983c50a022742256c3390cf2288a24bc3390cf201e42c48de889131a2c30b44858cfa09341d68fa088b31b74370824908b233ec1964481882a3ce2236c4cf074616142784465801e042406744598d020924334445380521804126845288af04748268ff088a710c47d44449840a047416e44259f92161c2c18c368827438c86d8c3687c31bbc3d142a98552412a1eac29720e50e0e2f98616862317e47ae430d8e721b7433142698e1a0864315425f865e36d2129c7830fae0f8211ec1b30259035e02780d7017108ee1c78eb68467210c816422b892e1af210bc719042d089619882c304bd08762c88ab2842f1c6c38e8b4e83cf1194638419f8b6a3eca0abc043079d053e2228484828b190c6284133866e160c318413182d211d2079c3370849039e34c8f048187030c11682271a09030e71482311a2100067268e151c9e37447248d11090e000205ec32d035e0c9a055c0ab194a08ac65140ab845a08cc6c140a980ee026e708822d19d101de118822719d501a60348cba80d703cc0b64069826208ac65c402b80d600ac034806b0056340a035c22f0462089c687406984563402026c67b18021a7c35d4021866e0cbc4fe401d8cea29ba00ac335066e27b2006c06b002a14a4026800c802b079c006806b002a01344954015813a02a40f3806904b20afc00a800d00d617dc01086eb0c8e0ab400e8077009a277203bc3310e3601c4037867304721cac73387a7084609b473d8955033e25c2034c00d00ee0136034804c80ef01ac00685ad117d01b6338891c80d718f400a40698d0617c43508705018618a2026c5f10d421c140ab8628803b1534038806b00da15e42bb8225043a00744358111029e07440c8401d847a0072006c0150c86008405480a711ce02ac006813300de28a44e988e7121201c403683010ef622440a98e0b1bfe1a843288e0e801b003400f80768043008446580150c86191c31e89ad128a2c1c4d8402191ce01ac0378021013616b43438069009a0a1405e80ab055607e451482170826039c134832f120a21dc2c88144842f15d411d8145821e3eea073c06f015628a400a87750dd620f4408814501ce3d820a2c8ff121e11bc48440e791be02aa04dc09d0152079c00a802111ce1dd404d814504a60afc07341458dd6043c3bd9063081e238c0a788b720722482073c1e701ce085c18681450eda2222186c76d116d085e3b68920828b039c010809b0eda00844b2807911ce24143ba823b002a1bac41f87a510823d0c035806f1cd20514745827111c607e41ea40e78042026c473877504760054375883d1092039c4428e8f062221d2073c38303f208ec010809b11ce1dd400a86eb03ce21047a1806b00de039c1868923042e241c11c8e8b11ca0f561808990861b00840f3823b11ce026c00a838303f2039c734806b00de0f540df891b061a01e41178d8e87ab1dd41ea84a707a21b0435f872d0d1e115c4da81450ede26b21c1c0210476079c73488e70eea026c00a86eb0fba202c1c188c311620bdc452887111720df40df85d11176129c1e84383804208ec0f38e6911ce1dd404d80150dd620fc3d28453070611241ea84a707a21b043968457130225944d6837d1369115e375807100da15bc2d0841e87ab1bac1ea438391ce008404d877504760054375883d10922224747838310e9114e4b48217120e223403c8ae0889306fc48d830d1ca10ff619782c3067a097a129c8e704d221dc198887080ef) (ReplayFast.packedGroup 6 0x36842a5893d03a23b942c3887a8a1336844a044f589fe13d408a893889eb13fc07c82371a6e018c46886f71e1a211c3f5807b09ea25042678da1127913fe028804f02950b8603188d1046e34dc27e8051009e006c30282e109fe14243b3c1b9029514260318b8f137623da276c0af015a2e3c1af42e18c0a13b449c806305c214ac49e42e1846e34dc03188d10dee014c72380511bb60b8c7398f0d108a0b8402a8e7919321bac28585091cfa1d2c31a87370e6a1794319895289db08dc69b806311a21bdc00d800b09da0f340288ddb00aa39e42768d3700c63c3442387eb00f625046d0854b127a16bc2858e7c8e4f3d8c0f0464180a2014c08c80550b663f8a28bc70920c913f669984fd0a9224c227ed0831181048e02a8053024512ae37a86f711b90fce198833313e5010e694876e806f0adc2558f0f05961b9c49281151fd60c1c01b8503008600a426e8f86806f0adc255852b0a7e0454787853d0dca0c1c78f89251fd63c44396859909fa1844106801307e6017c01b41a9835231c43228bf0835318fc31c8bec806f0c1c78f8feb0a261b9430880370dc21dbc07881a90296076454a41a99d8206a40a542b79afe0c1c28b82b70c5f07641bd4517822a0c1c78f8feb1e1e14fc255852b0ed6145c078814b0bda153228bc6e10edd017e37286e10dce18bc3b3805e895704541838f1f1e22236a1d5c0431f0d0e7e198833313d907d65f58de514f1033e3318669054607d201ac53d1e1e1b9c08a80350a061cb437286110a7e15041838f110a2e191c1cf4035860e3c4408a8f1f11b63c3c2a08feb059624940218035040e12ac1d580cf0a2f2d743228b3a819f0c1c78881151fd6249478f8f0f0596236c021803509560eac10380cf073f190c59a40cf873e0c1c78881151fd6249478f8f0f0dce0b2c46d8043006a12ac3938207019e1bdc786884d101e190459f8a4b03724252067c641157d00d608a8feb00860e7c1838f111e3e236c78782cb124a033c01a84ab8052018c4934035822a3fac02183991e1e150416586e7060e3c441d58727070e0ecc59f803514ba2cd45ae84ab14021bac28b871b169a13f40b94927805214fc47b40cf822a3fac49280431ed100d608a83071e3e166c29580cf039e06648138034873f24941cf81151fd60c1c7888f0f0596245478f88db008600a41d98b530a7e2ccc2a0864116ad0e7e1838f110a822d5c29f8b33073e41a43208b52873f0c1c7888915022a3fac78786e71e3e236c29f8b33073e2424165872d00523da466a8b52873f025c1058205008600ec59e8b5314b63ce41cf89ff00f2366a492c2c91e1d248e34483bf0b3232f248ec709123924861ae8f6a8f9f1c1c12d85250d721aec39c83590f9d1b5e36b8d290a49247604283551fd9246e0da8da6921f19447374563832202140ba42538ac6127457d412584a60492486c6ed0dde30f2485c68710c1242626f8502920f134c5c441c38666070a482c6e909cf13a4273802887270e4c62144fb89f63b32277c66d06aa42a4277873a91ff02d421c48f589921af2123c6810c02091c332432182d613a407b406b835e0c8403541b786ea0dec0ec82a8823f168c2698f550bde143c0a681b9023e06da472c5890b0a2842471cbb90b122862082c1050321237e36f86dd0ada1cb433248d79bbe161c2c28a26806f00dc7c34435886a03d20d4c1a906e20a6c1af82c50e120be223fc191033216445c14405880a3a0214ecd91069e0bfc14e40bf8b2a12fc360847f01a202fa104c68b041211f41d648098dc21b9431540bf88fe02fc23c47f58fea306c33c8ab48feb19dc33a8a8e84bb097455a867318e51df626981530ef91f1e26985a30fe91d563aa83668f6706fc3cdc15303391dfe0a986908b4b0cf48038d9685631a44144cde71b2d070e268871d1251067619e87b30d2105e687b880919f9035606a876a8267031c1588132819318f450d406780e62242003c33d05863a3c6558d7d108e213c0ce80e3000e1ed43e4877f1d162a0c1b2879b00ce0a240bc8e6501921f1c2d281c28413184435882090c31233e2c3815309a2154e2a98a82918716cc79e48bf8b063752348c33d150511766d1880b0dde0e7425586910ba205fc22e48bb80d63bcc0b648b9837e0eea45bc4bf0d810a7e14f81728a2b35ec28a8fbf202122c634d8e948c4b170431240f181e208f20b9c1730ae122b62cc8f94914b12ac4d743f38a5614fc1f784a107e6128c6d347d3a1a63bd23c5c5f90f1517b606e87d289373e942f6442d885a126a136c67304d9228e2bd8e209133239c4ba40238cf636c2007c023001d225e344890a83af18140eb426584ca1ec242ac0b310a922462c18fdc8e171a3478543ed8e160fb2446c2771e351c9e2cc8726911319ec7214373860a0dca442c68715f9220633e8fa090f31c1c7c948778cf63cd243ac04f161521c63778f2a90df19ec553437d8cea0df2431c6eb1ff9026619a908a8093012404c400f801e2b12088c111124d0996841826490ab0d44890483b8cf630d20e2c591038914362bc89be8917159c28643e3807e3c72002c50b000a084c1f140058422001208cc6df0915042e08c810b079120c66d7864f0f61204631a8bee900b190c61d43178db20c5a099c1bf0265200e3438fb88bdb3ac404243a78bce17b41d348018df6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c0a3809103321b042c884151102158a07fc0ff040e190c31e9083139503fe016804502320dfc2a289150afe13f41558053009e043c1569077045e00ac4628363040e1a1c80b89d512f60df473f89e4805b046402280cb021e03fc0a7837f0a8a24540bb806309fa02bc04f805300a2013c84189df042605540e0817d057e373c6878db9024200b20bec9150a0a02c4056805300361a1c80b84a912f616442e289b70872168c730842313ca1a6c18641558a0a02c4056805500a601447098dcb1c2e302c28584a91c3a16442e2414f8196011409980ff8006051c37b84fd021e151429a8f0d109e1f240a78365067a03fc841863d133d053e37b84fd1e1a211c3f58335065e03fc4598901202e421c1638961132e3fec03d83a3133503fe37b8f0d108e1fac48a857f099e3b943dc80ff1816405c0a785a302aa11b40be833f8b2212a20bec9031ff226aa0aac8fb210e258a0a7c3991e1a2134407891500aa013c61885ca81ff00cc27e8f0d109a203c42287f3122a05dc031804f02fa1f642e584d70a1e070407f87710ef21ddc3c287e70eba05540a7805919be34c42458d3482fb01540298051009e2a441168a8c805b00b43b941338a9214d44d14045823204cc23980cb02fa04cc37b84fd09ea0cdc022413382fa032c23a81330df6145c022c4fd0b0e018c02285451d1e2454423884d109e06fc6d2878f101e1f241b3836b0abe17441a0833f090e1f8a099c475023205f4065897b097a084c001806309fa0154029804f0a8a14d40a18147122a268c0df8dad19d6385c70d80fd02660f6c3ad44758232226c02a804f02fa21fc65084748acf07e47f84517800613f402a804f066e21fc1858ca1113611d631a888e82fb000c27e817d066e0c2c44d90830c7a224a0bec545122a1bbc065817d0a9211cc23a84f5a106224a23ac4fd1d1e21344078847037e3f5c67e8cab0b420cec8418f7313b111ce84189de889f36947208caa82fb161437780cb00060c2c2a285350286051c31e817c85c31684146c33b1ee505f648a800b013e110c04780b1015a01540298051134631f444d82131b96322470b8d771b5a142c20f817d1c3a113c6f085c50ace38620dec74d0335032e2a280ca8337161c77241198616000a065c00309fa24541bf84730a0a152429f814311e2236474986f50afe133c1708847108a21343f587f3101e3b9401980cb0232143c67e84d7037a3dea065c9150afe3a4c42787c9109a203c42486f50dd613f42d385a30b5223840658873210e1644464871d065e1e5441e40cb8afe13f4433805300a2013c19b81bf01f633fc2e8836701960a340cd8ccb0452372a170c473122a000c3dc87f1109a3a4c170447380c638d21bfc14700050b8618588f083133f346d44005865e1a42001c00309fa11cc170891508ea00144bf86f51d262134407837f110606fc0c48cfc86ff014402780e312fe3a4c42787c9037204f43bd8b8f11b20dfc47e40058a6a001223ac53f000911ce0018005046e060629f8992800700142a284fd046e000c0c08005015e02b402a8051009e2454239877b021e052c5c781b90a6a24441af89a3065e376473a83670a1613d2239c237122a13f40018181000a0144027889b1d8631f419b853502960d9c4d180f9195d0606056805300a20cec17988f1067a24445c78ed708ea3fd407c810f029a185444d8da1134611cc48a8791030111ce05780ad013e005c066885904f21cfc32d8fe48007000c48a82e18a8a0012001c5170005062602a8ec31c4601446e6850b05c1000e2e384fd000a000c0c4853509562374786884f0f920b840878b8f12020dfe197833d06cd0b8627e8053009e3b0c4438e1519e20cdc1148cfe8313000c27e8005037206fc29a8051009e221c071c10f0295000e2bf8051009e3a4c26788470fd613cc07c8767099e15fc74988470fd613cc772803301f2213440785050b8e02b404f8051009e04642e880c700061d64799814b03c205dc41680ff01c603946b381891b9104662558da4818f0154028804f19a2142c69c4005846e13f4170811909fe045427f80f91a6e018c02a805300a2013c49c85e1122a15fc44a810f10f606fc67e8dcd1c46385467884730ba2123c0d3837f11a2031c00245e1927213b469b4509996e1422276c4ff01f2018c087853110f624f42c3875e889b046c2268f3888e7018c029805105e6251c19d8473066a229c6938faf040e254c31a894c88e7018c02a805306ce1f144248cb31e1a1bcc4a94119815a027c08c84ed00a2014c08c82f3067606e427e82371a6e018c0e8864110f624f419b8f508233046449c81b9046e34dc03184fd11a211cc0e8887b066e161c0318e8f1956211c19d833d0fd623dc7d68b8f127a03e480a4473846e34dc37b8119127206e4056809f00aa014448a81e11b4a16847a686e70dc211ca08cc1b905c20e6411b8d3700c60464468853d0a563a3c48a893d0bc2213426d880f0bde250208cc2e10732014c02881190a7a1786056809f0e4d13d62f0909e85c3145c17044ed8ef60782170c06305c2253411b8d3711a21bdc056809f0036002c00c8f0d109a203c27a81b9027a181429e852b122a078449e85ef0b3613b44a084db0a060efc49a85810fb216847b989188c0b13d411b8d3700c6234437b8f0d108e1fac49c807b1282) (q (ReplayFast.packedGroup 6 0x3fb4474833b06aa0d645ed8ad30172084c47a82e505563e9a054c5ff1e31027e03187190e360d2404f80a90b5e2f747f68001013e02a42d7871b0e322f742da85b700c60d2486986e10a4e092c05c81df056a0de2054c71b01521c645ee809f00c602c437086dd0e0e1cc476e848b0cf6198a058c71b01521c645ee8ff700c502a603180a9015f000444c40a98002027c2df85bd00c60d24869871901522fcc15a80ac8153000404f85bf0b7a16e42d080630692434c15a8379037202a4056c67b1cfd02a6390871917ca1f645e9409f80c60d2404f80a78e321c6c7b98bdc813f018c6ba81690002018c1a4873f21a6353415e81d906f101d66d78b3680c71c740318b1f0e322ce438d8b3111f2418459d80750e0a18f459b4075800219ec03a408f8cfe3c2a03acfed01c20d4c15a8e7e80c71c7438c8b390e362cc402c871d00c62cec38c8b390e362cc439086d10d8e1c7c4fe8075166616bc78688470f961fac04781b911de129c29e8b2d09e605fc3a0869b0cf62cac884830c811f1c8c390871d00c62cec38f871b166201d459988630f9216bc38c8b39051a0d9a03ac71d13fa06fc03a8abd0e3a018c59d871916721c8436387231e1a32ac426833b101e17347b9407586021c74162870913fa06fc0318b3b0e421c8c03a836706761cf46ee85a10fb22cba03ac71d00c62cec390871f0e461f2443140638e3a0c2c2a38b3300c627f40df8c8b027a3c7c38e830b0a8e2ccc03189fd037e322c37f83610e322ce40538fec80c71c7438c8b390e362cc402cc5912019014e7588a5880a30584082404f8d56369a01ac3370afa11da00cc71b1d55000e00081171545000600180010612006200dc3ff1cb5006611b8000802f133c3eb400b860e0612000c0011a6e005c00580010006077449c84ed060e000a00bc00b0002005c282854a802f0004717800b0002000c0318017122a000c1838e8f108e1fac37b893900c6142449c80f909fe06e46d285a1029e0b6a005c001001614ac717400b8a7a002a00bcb1911a1002e48a80011d26211c3e080630dea000c1838075006a21ec2c1854f1c1a19b485389408003016400180c5015214d400183070a7e01d400c8545122a02c4056801b002e05b400088fd1192240474788470fd61ee407c82db015e1b9c37085a10b46240c2c785730e721a6c21d4001815a005c001830700ea05b429a80a9095614fc00c85750a8a24541fc80b100a2013c000897f11ba221c747854f108e1fac0058da51dd206e40a5805301f2171427c858f08a22582005c8dd1d1e213440788450f52211c3f582c30956000c183857500a2013c2d0800b02960b6c0dc86e10ba21cf4243833b06e20b946be8e091cda069c0748124801723742558575000602c400d80f9027a13cc65b8377099a265c19d85730b1e0b9421d81232119000638e8003060e01d429a80a909561bac29f80190aea151448a800b00a63c340638847108a1ed43f587a9011e03e409e87b906ee000446c88830196423c19d82c305ce0ccc0918507062a263c3268838811f3c34426880f108a1ea42d18003060e01d42ba8051009e052c16d81b905821b842e8873d06760dc404782e705ca142c736408f9e1a211c3f5857511b221cc470819b0a9e163c22888d480a7000c1838053009e393c1168d3e801714d405484ab00060c1c29f8075003215d42a28915016202b404f800b0b4217142c7855d011e02bc07c813d1dd2040c74788470fd61ee4065895d08aa111c6ce41038e3a000c46c887311aa133c19990950fae19e444f40af8152000c18380190aea151448a8051009e1f7c0a540a98a6a000c183853f00ea00642ba872d0a8a245405880ad00a2013c4788993113604cc37780c512221c7419980af01f202a40a585a10b8a06e420f858f12f619e433888c513ca0ae473f40af899e1bf43dc87e90fee02bc706897b0b1e26da057c5750e3a0ccc3eb8003015e0cec33c837505722312062c307171e04f486340af9e861bbc38e82c306661d2c18a87d70bca08d4326888913c902a6001830700a6014402780f902960b6c370810280ab046c4f086e71e7100060298e15018a015472480511ba2013c00089c71c9e10544d1848f1c8e18f41ef401980060c1c05781550006002c00c872f060e0dec13e80a882ab000c029804f027a051c7f58155104505f62d1812082ab002c397827d11d63e1a0a7c05500a2326a090c3330fa9046619988ce82071cf41b8882281ff403404240e3858608441a182e48197220c2a788fc815f014c02780c2815323ac10640758006014402781cf01c5016658c8002808b16347ff402da0ee05fc055400380060c040018063005a01141858958808b018c016863d2106254a018c71b15ed00b600180cb005a011407f80a90dd60b5c103809f015e0afc03184fd00aa014c028804f00163284341853f12ba024443088af0cf202ac48a8069066a0ab4018807500f2160408187770eba01646678c791a1e0b8c75a40a9805a000c29f80a881ff00b4001830b030200b429f8643130d02a61858992808b13f4022802d0a7e220c029804f0a8a245476181bf0151011629f8119005a01540298993021e0b7431e82eb131100b6022802d0556014c027802a808b1514022810f000600b415580ad013e015402780170016006407f820d1942) (ReplayFast.packedGroup 6 0x19c5ef8b6b17ae062c5ee81bf0cde08be20f85a10c6a36bc5ed40678f061a14757803d0cde2f9450e8bf316e6054c0bc85a11b5e204201ec4d103b61a14757802300ce2dd450f8be702a603cc66388410e56129c1cc87f70f2e155c01e889080cf076c3428eaf0046019c502815307c206062d08daf0301019e26886851d5e008c66388570732203c31a8067094e08bc3ea80f30b424202117ca17143643ec2e5406780461cac3cb87c910821fdc3428eaf045e054c3ea85570b42106c6d7802f00ce2f8a117ca1b0d423a7c3d8422d895204ae34d86850266118435c407397b22fb45b78be100e61a147578a1902a606fc0bc85a10b4636bc5e787070e7a0cec6558ad7060204aa108ccc300d901d633b866f14f9014e2fc8cf8803301b43428783166a2cec58f805314b20cd433b801916663abc4fe81bf00e9006659a878300da014c52c8b310af2134425f859500322cc42bc8023066a19dc2688685207636a431a8abd07322cdc23c8daf07263b3a00ccb350cee0cd4598806d0f06008c34d801920762af2029ce9b1666000447c86851d5e014c4fe81bf00ea19bc59c869b048e08543358abd0dee32ac1708da480eb008c1dd85a10c6a01d20fac5a315a107ce19e88be83bf2dbc50c8be102a614dc0bc85a3179d076e19780c706663ac4502405380420cd402941c186620ccc5388eb11421036e38480da831729d47588a1480e70cc41998a791d62286201ec073083600ba00cc001042a1c2433f859509763e2c39c835b06ba16840c58019083600f423c41ab858611ea094c2a103ee04a475041858aa237ac450406da0c201b2054cf9f01522222036c06d030905a60b48bbe830b2ee40b6c643177d05a631a8bba80db1e0c0b4806d02da06ac38286a11b5e1ec434b833b06a2066c0c28bdd17862b4c2c282c31afe379453a418580021ec41a88353067636bc2d086a10d2e008c2bd8185179624ec5e68acf084617a416186f71f6a134c5e088790dae0ad46f28a710d0e28ac069888504ae0a0a0c2c57b1b5e168435084d10c862fcc21185510ffa35fc410818483770b0c37b8818833719ec2fc88771ebe3af40cd8438835706840b641a78c6a2f220d0c643035105b63c18bd9178e15ec0b68beb03422fa435087b10d2e0cec56b82c31afe07d20d0c4230ce213445f680230bd61bcc0d0868f0d2e2b5c16188131042196411c8d7f14f1068621186710af6008c0d086530b4220946c8881905862b5a0b6c69b0c4205b438285f91b5e21dc3d88f191d7a0d440cdc027200505b65f6814f8c7a2fa2036c1690f06008c0368bd917862f7c1b78b6b0cea1614197883d10921fb431b406d82d21e0c2bd806d0cea05b40a78bcb12762f345b384230bd20cbc64e823914e218d434382651791053e2bd84d1029e36bc2d0819b16e6245c21185510ffa099441086871142298a0cdc3a30cea0cbc6634185914229fa0a7c1850cea008c0a7416d80da19d42bd81690f06008c0b68bcd16ce0cbc39587bd0c6a2f246d788770f6228a42d0841b067608d400c86d9062905b634d816d0e0a17e443b87b11d7a04a40f9416d80da05b40c2cb75030318d45b8416d874619ec34d86750af605a43c18023065e1ae4253813308360bea099c0010cf61a6c35c80ad1cd20c343318f8f0dba3fb2036c57b02d21e0c0118bc717da2dbc268832f02662fac338842300da3ab42d08daf17d21bcc2f5831319d904ce5f6863d02662fa20b4cb35165a2cc459d8585074613440b4816d1672108c31a8b371b5e168403d8f030aa105b6596862112de2af20b4cb31165a0e8c33a8cc7163e23e419a8a590d0e18d41328b3682ab0004384829c829f13441d18585065e36a2099c32b06223af43c541298dbe2bec1298fa2824b18e45e440c786620cbc531406385a604a41904023a0c21c640638063004604945f787050d42029c74a854a824b1c64063863d17e5048e5e6842b17d9031e0318023018e22c42a541038002139c21b80288197162c2d786e30dba15ac32e80a6818f008c2c5900c80c7008c26d858d022a140c4658063018e032c081812300020f2c387816b08a5048e01184db0b1a045428180c702060ebc1c3869b0715041631a8a7a8207008c22b80628197018c01181150002232c26d858d0a060f1426e90cd1e223fc409d83211d65031e011852b0a82163438c8bf317a63a4c475871917d6008c26d858d022a140c1cc80630e3e1b3c42388170ace183205dc0011d9102c60ed88ee814f16bc39c409f9fda175c7b986e10dba0ca4245866280471c6c38c8bdd0cf6029c0118bd7013e2dac39086c70e3e1c8c73f86b920c20aac2538bdf10c63ba43e485a1215e0d92053c71b0e321a6c5ee40238162008c3988733014d008e05886e10e361c645ee806300460d5c125832680470004011871b128a031c39f85b7017202ec05887050e0e0fd438c8bdd00c61b743c98a7517b61c2456985c7013e2dac4a1893f0cf60bf44448fd111ea285474481ab01a2084c6498c8f191232346408c91092206ec14a80790961031e00080230e361c645ee8063128a0d6405c84c90cf61ae2011c71b0e322f7403180b10dba1e4c04f80a5057e008a058c71b0e322f7403180c7016216d47d140c786ae1abc39d40b180021c6c04f8b6b0e322f744a280630da61b1c391869b0cf6))) (q (q (ReplayFast.packedGroup 6 0x125c07c81f91fd501b61258687057241ec0ea815503a62efc5f9806d0fde206c237854d152a07e47b341d384a641ec34381d282ab008c1998a1f141e284c50e8155099e11b437a85e913ea1fa4161874a83ab008c5f68bb914322f3c5f583330ce2105a0ddc00100a600642d7876d0b1606ec26484b91a52075439f4169820a014c00c8e69116209f40b4854a83a7008c41e86350fda099412b4169800239a42d78f730376132469441058002014c00c8591020a138438385b91b3221e46d7821d1b5635ec0e9813b123d041600c805300b202c45db80730f0604140fa81690343036c01181a117aa2fcc0368add099e17a43f882c30dfa20da0d0c253004620f43f681dd0c6a08dc12382570586234c3d8416980460cc453f8a6f14fa29cc06d83a30bd2133c37a8a47058621c2082c05900462fb45dc8bcf17d61bd4338833f14f203ce1989084816300042c885af0eda1d1c39786b7099212e46948f4880a701cc00c878302d202c40798053020a16e46d781a0852b356c2b9410584a6092c011828b0fba202c41e87ed00da18d412b8daf0b420704082828d87462ff467e8a0e85170cbc1998a0480a71e0c00c807302d202c4079824b1cd209f40294105804620f46d487ed0d9642140364053916219ec34d8023020a031c00e8053107909f600080b7014a02d421a401d8cee0072029c7ed00a601b65df846d17a9014e3f688491d1e18d4123870900da014c12bcbbb08da2f42099c69b1ee61ce436f86dd0e1215b48108888820b19ec34d84a9020a3dcc18687390ac2237c121828b035a1ae2082c133095103ce125802317da2ee45b78be1143206fc12b8bcf0e0e16e4458873d1b5e2fac19d81050ce201943968c1901e5095e37a825714f219e42a742578dea06fc19784a904ae2fac338854e84af0844099c55d0265084634d8f730e720cec3848cab15ad02c60b4824b00e600643c185af0b16032c6d7810509522334058821084a719d43378bbc820b1c1c28a40b1800216bc6d780cb0eda041438480e1014e1cf4354835d01721324058424b8b0e16145074211919a031c2c585af0046238c5f58be914f217ac11c8139193a1a3c20d8319014d05a600c816909c21c1c2dc8e950fb6087471b8aed0c3905a60b4854a83eb0cfc00c4169842200642d78daf03ea164403987830ef612a44668253020a16140b44105818e0414011883d10821fb47a1824b0381094e2708fad0b62230a125c23704723a2c123cacd08da2b4211bcbbd08da2f4a082c10514fd08460fa80730f06008c5dc8b6f17d61614197867110823d0c00c859100e61dec2548ad719c229e20fac0590031032e34d85af014e032c7b986df0e12222481082a683bf06fc3ce41dd804629f45398a470bd2133c1618b9e83b7161c2bf8a1683832d942368b6883130624303860b10e1030634780c08377077447740c1883603020d3ce8f15ad01ce830807281f71a147854073966a190c59d406d858a195200cc01904ce01b40398bc700021a1449d88e90249026e2d1817880e701cc108801900da1a143c1809b03b61c0c09b80fb16d628545eb8bdb15a606fc2d2412184261d5207dc1df01f618e45b840fb81f6048209bc001026e23a2090cbe315b21ecc50d40fb89a2008c2f380fb02a6048456a853703ea05e2090c2c30df63de434840fb804627d416186fb10a6365a04dc0010d0a23e459a88e90c722cda00cc00100da1a143c180230032069c07d8bc3165a24ec5e38a71038219dc6618bc51366215c3ff8eaf142238345e088790dae130c15e86bd0d1e1a6c5e58239013503ee0d3801900da1e0c011823700e60e7c10888b501f62f645ef8a750cee20f4424863517b61a8434b8e8f15a503ee0398211116a1e0c0368019034e08dc268839f0046036c07d8bed14fe287c5f38add02a60b0c0908bf30bd208e442f831b0d1e1edc3dd88190ffe1bc488088268243000418380db03061a6c10a81c30c3e0b6c0898107063e02ec0f4888881f7036c1cf80fb03761a14090872e83871b8437282c91fda3bbc444412189a204840958074824304ac09041bb89a20e7c01189ed10fa19dc0aa883d198e27d430481ba81f71a14397839f14f2286407d867302562faa07dc95102aa2b5c37b82c3129e252c26886850886008c0e18cc71d5203f407d8381074e09945f44237804623e459a8b31167629642bc86771f1a27f419c815520fa2af20d3c06d034e0062090c023107a04842d086351b5e2b645f785e9037508be31a82651435069e183800120f60ae43428501212a0d4c0ec8d291a9a12d435e418b8bd6371a00cc06d0d0a1e0c011801917862cb45e38bcd16ce07040c58a710cee3abc50881a70afa21047a181531b5e1ec42d0833b062e00d20c5c06d00322cb45b38eb114222f0c2be8bcd03822f1c3c18e9b178a06fc033866f030308b45e540678046107c2d0803d8c6a36bc5e4401980da0064108806700e622d40638783004600f45ec8bdf16d629d45eb8a150cee06fc117403d818e1e0c01184d1031600f45ba8a63140a19dc0c087d4807b00f433b807513da29dc34d815302f216842d187390e0e29ca0c5c0c700462dbc53c8be11432054c0bc85a10b4636bc5e78be90e0e1ce4347869b063a2faa039cf8d00d9019e108801900da01cc12c8783004612a40ed8575045a) (ReplayFast.packedGroup 6 0x12ba142c00105090b860008532856b00042ec42a98002186a076c00101d90a7600083c88213000408442938002150a148c0010dad08ce0008232851b00044c1428780020aa213ec0010d6109660008ae884af00046944247800235c211bc001105508d6000831e845f00046a6421d800225da0e6c001039908460008aa4832b00040ca41f780021a520fac001068907760008a9c83ab000452641d38002197a0d3c001123d066e00083c2832300041d6417b80023db20bcc0010ba905b60008fd0820b000415a40b9800220d2058c0011d65026600080b88053000401440838002137a03ac69b049207d200ac08300321a14397858f0336126c0ed80b10e0e1e0c0118099002a2f9c50f8337037e01d453f86771f3a0eec3e185a11faa1cf203ac1bf066e1a1400c82c70f06008c1168bf30cde1cac1dd8dc30b4208d40bd8738802b00640cd80b10e0e020c24d86850e5e163c04c81db0f06041400a81230cee01d44f68a771fda06fc19d83551956291a091c023107a1f74424880b1d1e18d40ea85a1024633f44fa851d1435048e56a851d17c5041600c870709361a14397858f0132076c4738783004609641168105066e048c3f587dd0cde05b45ee81bf196e03e45c7830115b61bdc227412380021a14383825b10f2202c4238e8f0c6a07542d085c319fa02e42ea8be309861a8435e41058d0a126c473822e81332fb45f08a1917b20cdc0df81050b4233f40bc880d029a212485681a68107066c5db80b100321e0c01180830322074c00e8015107a1cac3ee884110921fb43cb880b100e077453f8be7177e048c50f84ad01323f2c6638cfd083605342668e0717bd07765db87070c6a3a3c0ea85a10b720a342cf8cc709e21cbc8068bdd15a61b5427741d59b5e35cc56c41d38002239c163870704b621e434384a90b3e16e42708e950e7a35441ac903d1c6e17542b983231e0e0a0a0c8cbb700321c1c3c1802317da2f8450c8337037e04142d085b9083e167c3ca41059b5e35cc5f48ad70de6113a041c01901621e640e98083177e048c5ef8675198e0cd453f86870439020e00081d30336006447380b100a2021434d867b0f9d014600088790032239c383825b058e057405c8799078e1a1c254851f0baa020c0828aad050e0a0c0ff81cd021e25dc0c88051071e30b4271814d064621b431a85e50e7a1cec5dd8bdb17de1684347855483a7066c5db801900462fb45dc81d3123a29e45638ad683a7000405880190f322f642688bb917da21e4473870704b60b1c0ae80b903362edc2548083020a2fac21181cd0ef6043c0c88ad7029a352c74740c18d361e4c12486e50dba3e7c196848b0e7102c606080b10d0a066c00c87831d5e076c0e98bd514260cdc0ea86770cde29cc1168bd283a702c400c86850e5e163c0cd8eaf03b60b1c06087830046074c5f38a1f17be06fc19b85a3083e05e433b866f029a29fc4ed8bf283a7190c060416d94ee08b45f240c181621a140cd8eaf0e5e163c06040b18162066c0b6864317a905b600c88e7176e05b426780230cea0e8c2368da90fe20cd44268e9314fe06a40e0c68704c902c60cd8bb717da2f845e78bb90f06008c4cc880d0162286419b81bf19fa20f42d0867104222faa058c9990ff61bd426780b10ef6164456b8bd912de168c2a884451dd106863508ce70e06262a0cdc547003206845b78b7519862d942988b69038218d43f48b710fee1c143508daf0f62096c05385a106aa2dac451819b16e506860e981a10032239c2988cc30496190c50f812317aa133c0ee84f701f23fc40fc82370e5a07da11bc33709521cbc8068a7f15122fcc15685e914d507763f781dd0e5a087647381f784ca06a20fac0a90e7107763d284a90e5e29fc5448c868197094c00e869b019609243c980a90dba1ce20eac0230fba20f442389990c6a3a3c5e8851d15a1074e0d080190377165c0f1900d03ad06860d08a19066e161c0008bed12a200643c18023058e330c5dc8531179e26643fd883d0cda19e4338872f14f22fac2c5869b04922f6435d80a9017a11647d985d483432fb40d0801881631e0c011900d095226647c688cd01610686000859712a2008c163900d09523e340ae88cd14f22ee419a8585082e42145e786f10b660a4a0b4c2c706b230a444541558bfe446a09fc3550a510416000851f058e276c0c68161046202ec0ff911b12ed03d62d187d881832fb45b78bcf17c228645ec81bf027e17ba00ac015140a0ce453140b1a1d629e2039c675117d00f6156826c8033418400c80fb007901b600086850d3639a421885ab04fa019c2b782430baa3c2407a40678d0a1a6c21885ab052207dc36e805385423fb201ec07300321e0c0298bc717662f3433a80671422239419981050b7200f2033c067176619d42c880b100b22edc5e5806d018204165e680230cae2f02036c3310e5e1a1c5384067976619d45e68b67065e041450888e500da2f140df8066820b2f345b3832f176619d40118059179601b45db883d10920414060ce9501821f6a082cbcd1d262f02036c5af0079014e000801900a604140b4806d09c21c1c2dc8d9910f23a5439e8dab1b5e0d4c15e88bb0ae6356c291813b036d01b60dd8169020a092c02980730f0601b41cf81a1119a0e7c125878300462ee450c8bcf17d629e426782391252)) (q (ReplayFast.packedGroup 6 0x1f6409f82f4815f02bc0638545029d02be0978219018e053c34d86a70c86086c31e8ba916b231bc197871d015e08dc3388c670a6a0bd2057c12f018e18f45d48709001a20cc155834f0e4a19cc5588eb102f228f41ae8921037e1cf40578c4a869f2d64375807f0ef628f2032c32f0e3a107c720806486971a1c0bc86c08433031c0a7812f0dd608642628e770d7e19b433d82ab0e121ce47c585af0676085c29c86430c7a2ea45ac8c5b18720cbc8214219818e053c09786eb04321afc15581511f161ae419d866d0c86086c11b85810c7a2ea47b08b588433031c0a7800d04323e2a1a2c63d17510d0e34f834306660ce452b4305804e004c10642ff989631943dc8c38825f0d3c17f812e85eb18f4625412f8a0204ba179c63d156108de31e8c16825f0bfc54c8ed506ee292409782f2828b1c4431a8144843718f463241e589c216ea0a7c6430c8e053a063c21b03ca0c1400680c709321ad43528373046e069a063c1e51afe0c1410d82f506960d34063862d14922a62063c00d092a031c04c42f583ca35fc38682f484370794182834506960d341b886a30a9a14b454c8ea704350dc600681050c5e02621b7c045150e10321a2c70d03ca153417ac2c505fe2a6452482f4861705cc075857081cf28a434c80e71afe1d9210cc35d06b60d02085c6e3021612020f2c1e50d42086c18582190e1a0dbc314430b84320f941854341896e131c04c41cd810a01760e6809902f201720f2c2c503ca0454519430b801a0c2a10dc2c50e1a0034316862b071e17f418541e58e2207941a0854a83cb1a8416283410e1a0d1410d81e506e21954314428b823a0a2a1b8c21906df00342fd830a86c7044c10641e5814a12e40f243618c5a18ac25088ec868b18b4404862b0bf619547c180b7014a07921a1c3370d3d0d0635082c51b5e1c3400683ed06823f3c18543418dc6146c31441bb8d0a06ec0688428867f1cb42ee86b886571a147424329a0662012192c72d0d750c7e18a850285a31a8c1f3862c859f0cdc45c42cd8e3242120c4c587099e0622148c6790f450a2e0868028824f0b3c09341db8e3222fa04dc153013503d60df80f4817302e416c41b183b606c4508424b849623945d9422d94360ce453d41bb8d0a22da0d8c1db0b062f1200ec239003906862d18db283030b340d8832882531a6c33d81291fd902a66d781a10f61005615080a88017002c2a08014813f1a6c33d809e81ff168c2698db281bb3fa434d85d71ee6176c51540c781ba069a03ac239196100860a984d3051500560638014803b108c26981531a5a155a00ac015003a00540108bed0dda2dd400580230a7a01d45f38a1f066e22fc19d87b1035100560dd802117da002c00a86770cde19d453f8bf3045a2efa00acb7517ce1bb407f8a1f0b062cec00a802310823d0c0c08a7f143e1bb459d8be70b0618ec3e18b7504a706fc7a94181822a1a1c6c990a715ba1dfc5ef40ff9676166c401877b201a29fc56e81810e5e2fcc16186851bca16045df402180420c7a03ac80301fd00860108291003b19b400590131f2e429c168801d00ea094a168c00b0cda429c7cb9013177219e43388a7917d601d6060870700e90a4632181bb00422f84375800b00460a4453c80ff143206fc7ce911c81ff166c07f42918dd6002c01184a9100615d450c81bf066e214419d863d0f622fa2057c5a10fb1014634282648043002c0288b6f0522002c00a8021037601445b68583004614ac32b8b6880a3190c0058021037600545f08b35037e02bc53c8b3517c2002c16886790ce62ee45f580670a562f640a9805085a3160c37580230cae22fc5e7833b067a14a456b40af8016045434390a717b2054c6c9819d15ad008632180ae802b00544018020815f06ec005802314322f84057859b0a561cbc5e7866d0d0a319c5dc42918cda19d47cb8b6485170f5c4504129825202a20efc1531d2d06ee29e800a834306d485f835e804300841458b1e83032cec5ba833d15b905d62e0809882d30d3c1ee8256824b2e0c0ba85b70e79031e01b800a815f2cd41978b6e803308e412f4015818e2c7c19a8a588017006400a80af003200541a490d3084e002c38388790bae43fc2928f6b019604142dc837901ba0d242a69099064a05bc16985268017152c00c80150692002a091c16f0c2a156c7f840cb90f20a42028cbe1179e0b445ec4015802a2d9c0658051178e24ec00c8783024a1a140914125978a008c5db8bb30cea3c54508833703bd048e13281248197014400a8bc701960062049c0d10125032e37f819f04b624ec16381690132132437f819f0c7214bc5e48655034101460658019002a2f1c5b38bcd0656211c3c1802300a21a1424d872f142215d419b8123160619bc0c08a7080a300540658bc500322f1c5b38bcd0656211c3e0878300462edc5d986750fba0cdc19a8a1114e21a1c02880c120e22f045e58e8d1785032e00c8015178e2f343c18b670656211c0118cc303762ecc0658a1111ca3f62195ce8f0c6a2b3c28e8bc8802b418400a8b75063f190c5b74015a0c20052000c0011211010e0008042863b000448243198002139a18bc0010f9d06de00081b6856f000415b4037800200da18ac00107c508260008208821700040854313800217b2185c0010cd50bee000876e85d7000424242e38002) (ReplayFast.packedGroup 6 0xd74101829885e73dac117852485a7008c03b868305a50a5e34184bd0d860edc3c088331e8217d43184077804615140288077010a07347c688cd0c8602bc10c812f01920cc417941e583ca16e430e4247825e0c2a0e6c71d0e322d6c1ef41a786b23daa03bc0230a8a01da0cfc2fb033e0d4c12381a680ef0144053832100ee23341a28219018a075c0e6886306161f2436386d10e323c3417b8805108e21340df8da50fd6203c1b385d10b4213cc19d84a70ea203e414b81e91fe10d1638e830b06660d1a185c0af0193421436586f70de62bd40648fcb162501de02880a7004602bc0068685097a054441987cd04463cec18582c7068a2e9477e872f01ae163c0918ee10fa61cdc03b430b804620cc1558051014e0c840578219068a0d0c0eb836d069e350c185436d83ae086438e80a7015e1bac842864300fe1bdc4fb43458d0a0b4e3e6830705a50c863218fc0863f1bcc18f42d3801a0dd41a8800d06e20d4c1ba422d8dca0b2416581918322425a10cc6430c7a2d620efc7110795075e321834483630b1c10582031dc205ac14c419985a60c820afc3db073d042e26881de814f190c10d4051804602bc1528051014e14e404240a7845a36bc3d881b50d421c14006883106be18ac14d810b0d7d01461528023015e0034028872904b21c1413286a10f6236bc342833b036a0664262815f0982029c35f8b7705560a6c1b2835f0f8a075c4248e93043106660578051001a099434281990dee36bc5fa87b1054a02142d081b506761a8438282590aea1ca4011822d06be20c414d88090c5a18ac35f83e50bfa3c94253800f0006053401482dd1e1a07e40938847109a06e440b87b5101e173c54183b483330664571858515e106662c0857f15bd0146011854500a1042616c82df022e0772079c00303ba0b6a028c36d00a20a940428023015e003412c870504ca1a843d88daf10622334396833b12360d7c2d088090c5618b414d85fb0bfa0fa435f80a9094e003c014810905ba049c0dc819901e60dcc86483311dd206c20ccc19907020dfa1dacb3d168a2d4c2378b5481e70cd419780f2854b0a942ba802307c22c1c1da853907ad0ed60068685097a0ed443584831e7e10641f28edb09b6011408e81dd011a3ef477643e1801a0964152871100a20f2e32183ca80a3003402843d78c86413a1e5c3cb1db2162451643cb8b0e161451242a5801a096415243af82a643d2185c30b14a219bc529430b8ce619dc58a42cd858e0f2c76b42a586da008c00682650cda151415282d119b21bdc0e682cd05ef190c51f42a59b5e1ec40da833b001a099439680230d420544382836d015e0bdc35f834106ae0a94404862d0c560fa46ad86e3015205cc1858f4685ef0ebc3368023015e0aac29a88630f920d94864864305ee2eaa0e6c64303990f2e7f28326875f0ce419b864314cd0dce3218b2286db02bc116802286ab190c51a434fa0fe27c21a3c3310c8627ba168c0af0c8627da116c00d03e31a843d8835306a20d0435f836d020a07c416841b18c862aaa079c64314b90326057864315c9008e1d780c9069e032432383af07c2021400588eb0aea06c41e483cb0c7a1bdc0118a7b01e62cda0d8c59d11d6002a03ac2c300e9032631e864707ae06c41d783cb01920dcc1f0822d0b121bdc17b41b1868e1a0c74c80af075e0f843238347021a18f40d8802315b20d54116907c87c300340a7820708fa3dc460386e50bea3fec020810700510f7e38e871916bd0c7e37a86f7160104362cc8685077e248c603810d063d0f6e33c8671156d0e7e60e839f15cd0f5e1d7863d17dd0e7e5458b81073e2d0217bc6eb1e1a0bdc423434f8b2e23ac0a74281869e0a021e5c0af0c7a2b62041c20301050f261e48a6f0ce229f21e4c6730cf22ef2035c5af00d61cf21e3c1151fe1011e0238406878710042028d3c877728d42bd8a2482db15f4604415f801a1c140cf86a10f6236bc1a98351020a05b435f4125824a057c2d7861c8763139405843af868e0eb60068258874f0b0c00e439f84720fc21c9c00d03810d1e323800a838f071c7f441f5860e0d1c0fa838b83b2069a1bac37506ee072c08241998dd621440cc423387621da20ccc6eb107a21240cc421f8e9e05c4356843883331bac7868e930d9a2e5c5908de514c9049e01d803f033102be38480af001a1a0c12c82c50a42080c105821f0466009409343819096218a1bfc71d0e322c9a1adc35b0d523e2a075c0eb1dc1049e180812701610de62f5877c86e718f45dd435597de19cc53d431f99aa003430886e30dba0c7a17bc7190fba3f5c33982f6852f094414b89a0853300340c8827d0c2104be14c863d025d0a661aa85850c7a304210fc21f150a0a621aec683001a1864626819086ab18f461941ad835a3c8a1a7cde3050508ce006827d0466425a189cd7f0a9a0c4c280434b898612d404c41e1814a02d40f04219984a15e462241cd866a0cdc4f741bb899e3f2a09fc5bf0e7904be2bf858117f5031e5348331164902be09780c70dd600340a780af027e13141aa87091ae63fb47d6825b033e16842db85af030202640dd8643068a0bd411b863d18de316c55884d322250606006834a827f02bc063814f025e00341aa87091ae63e2c7f6825b0b4212940c08341039a190c10d83450a7e3f0431e8a3d037e)))) (q (q (q (ReplayFast.packedGroup 6 0x3340838113060e014433d909506f60ddc0c0869d0d6a1a641fa806f02e20804440830a80df01bc0fa904682e33e140b8860104190606038806f08be02ec0c08bf68497117c03842358dde0a420b4c2a3049d01c6332866700e202ea082c3090e2d030e2f582c30f8d017e2519049070a1232028c30701aa0c1c0288a9905b20b2406181d9060e0b6416480cd02262a6476b88db046a1b9461186e120be1b9c0a7805f07d60dd417682871011030e061837a80a30144066c30705b61b8482f8f9b017f0c1c133837680a304f402840a5a0f60c4a028cf29057a0c1c1bb909505aa041c0528547020a092c34786b3019a3b841528051093e05a2028c547060e425405f872f0792162c0288b3b17e22fcc5ea8a1f177e0de45ef42a59e520c1c052824b020a41241a2424b9e5202941839095062a041401f833f0d72178c341902506420c2a082c107060e42547948377014a0bc42a382d5007e0c5419486a30d6603347708349068e330c397824b0b160b4c082834d054a2b7459d8bf317aa287c53f8bbf17be0ccc1d343498946189c1c743479e520c1c0528345862a0f0a194c62d067e1ae42f186830942083401383ee862b1adc29d42f185aa00fc773905d1d4e0bc4341848d040202fc7db42e1807e3b4437483150bea0832169c957126e23e4454887d051e2512066c30706ee152c0d780cc84530b8411482d285c3398c4878e708037006c17040c39e9e030a190c71307990c2e023800a84030a341c382030799035610080d520d50b8668d8d1507f6345a133c2db01e2052a00dc01b0812100c72b401b8036397a100c14105bd06963728396831708e454d41198b0e15e451b40d394822d7458b811918bd0296133854a811b1ee426786ef0dfa0b0c0c540018eae06941df85990d1213746a7803b0002080404680a501a61104775407b80f62dec2be8a0683cb282c0a98b9c81cb1e64072408389ba020a0d1c2070d1a0b740d186e51ec9068e10385ad05ba0b8437287e481cb1c1c0f2407b8b1215ec504403389a232dc03d90f30846154401980e503461e2202ec34100b9065608a819485ef054c00242f58b1e23aa179c2070b5a3fc4177c10703010bae7f3873e801f003c18c874513820c741ca802885c731542be8a3885a734ec6a086511a4104be26c812e83730efc0224195837216b410381951ff613741e281dc84670cb405e8614830308cc0588180810702c404142d18b1612a2145c03f08bd0426145844d20f20ecc08442b187660772154cf2d03de3fd2145c9a702360eac22642578b3212a20bac5c302e908462d6868b0c261b948888210832b0ef40ca84890dca11220d4c2570721025e373809682d30d240b4419b865e0ac20a7c14f03510606119819a81070604041406b8dc201aa041d079010509a62fe826884f70e2427d42578e0e1892123c58f0859003e012800e846717d411942258dd62432078c2ef01e104e638c8138841315ec3ba41f780de0baa0efc32f06d10756376870082031a0408041cd8af633da0e3c58506f906e62d682e2832b16b4154410983ee04220c0d07903a901ae373806b054d010602083ce82db02d41b741678aee160c51a415b8e6e42f204bc2c90516025c0ee412f920e2e1a079c0f314020cdc59140f3865e0ccc50540838236015479c820b0105031e13d901881170eec2c4816c80470cec112400d804614fc0064077858e0b42006c12f004601dc06384bd0fa20ee41d4808b0b3a00340ee88bd03fe03cc0a38194825f01dc0638023030204bc2a680a703ae056c10c81cd065e071c0f1824682b71a1c16387cd02cd04be03b80c70046131c25b815b004613140c0812f018e029c0eb81b904320734197830b038f190c11b86710c7a31ba0dcc023018e12dc2638077058e05740af41818726031a0b3c15d0301056e006815f04ae071a064c32f0191051637b86f3162501de063802300ee0284052811f898e0602057c13d171d029e006814480ef031c34380230f9a031c011815f00ee15140118167018d01de0ad80c702be008c0dc8545018e1a1c006826503ae01dc057831f0046029c786872f108e211442687c10fe6203c0ef8359058e04c4614859f023e20cc1aa82ab037e0cdc67f41df9e1a21344078321018e1a1c0118219039a0cbc84281df055620cc36086430652129c11b8c130ce206fc17b41df865e3c3442787c906ca33fc19e820883731a1c006826500ee0ae42a68257121620cc2538fe9014e077c0dc840a85a305e413a80bc841306fc16841b18c7a2c4a0b3c00d041223ac14b80250876059c2cf415f8d0e00340bc822f0d75056e29a8022828b0824103822d020e0b72068c20502263fc205cc2c701722e3a063c0510a7e008a03bc14505e90146011854500a2008c0ad84c700ee06c43fc80d1112e04bc341846b05a614d40af863d018e0cd41978a5e82bf02bc0af415b804601dc0d8885b05a60bcc34187cd001a043c11688eb05ba44442c8820301220a640ad8099045e171435d829b0e7d0bce341800d0e0e0bcc81b83d10d763ddc20a84110e6e425c37185228363008c03b86830f9a0a5c1a38683068a23ac7f881b10b3d059e27485bf02ce15ca1a3c2d300a20d0c01180770d061f3414b8a21015e14d40afc31f0c7a0f7c0af908482b3357479781591bc10d163418113020e) (ReplayFast.packedGroup 6 0xc1c1a1828905da003410b8093021a0a5c1818ba117222b2c5d78b9916522e9c5ba8bb10dde030a181c37d055a0c0c00c42978d061f3414b4019940627e400c8a4486070ab410b836d0dde09b433982f700fe3164588835918d50bde5a88b4b16ae168c45c426d85ee2d8a049c289060e0bb43418e030126167c4754093860e003403d837d0a7e0b740fc8513012628dc51d8a271462287c4528a448127003403d82ad01260bdc13682390f3e1fdc7a182851d16259c5888e8d16090bde17b8b1c85db1a0c08084d4851301f414442e385ee2d8a144c385060e0e0403d830306fa151408c82e2803b0a24289801c85131a0c6268b7904420072131c11d146e289c5188a03148627e4522826308461be4176401d86fa0ab41b68093067e0b0c17b8ce10512007219fcadd15d62c3458e830f873a0eba17bcc6306b231d2049cb6115822d445a18b630426108c03c8e450126362a171c07b216a0b8c156837e85c701ec08e90b5055a0d0c1b686ef203a20fc39588571d6a1e943de87f105ee0d2414282e30bd60cfc03c8ea916760c3c1374385860e003403e83818d361e1c3a785f30d0608c47b98f270c2e411475d883a86ff28bc50189f90dde3df21beca55157229844f98359155105f60a38149005904be08e8ba1172228345cc8b29174e04bc377817c85ef0bdc5b1436d985e2be461f8b4706b3054c0cd424b8ab6092a055ca41156a306c03c80aa86671fa45ae87f706d90bb62f5807485c7036c366801d0df21bec5824021955e31245ab8c5918da28ec0108c1482cf059c17142d3858621920c7c8552089040634d82030be61d3c0c7810105a5063e0c782ed111220ec822413186b204c217bc3a1148a0bdc63142f185e228341998b2886f306fc0ef42b185622d4a1bac2c310a507563a981d483030474209818086e70974112830d084a2d1c57c8b910316015a19bc11d044a2eb45ae8c71187a2c5c19b8c73203a1bec1618cbe868f0d1c5d6437198be313c16685a318d10dbe5218c5118c23834635436d9482317c6278e0d18d10da65178a310f7228ea1b2cc470f7231621aecc27185e383461b430b968e2d2c3dc8b56859b2eb41a380d280a70c2c02980ce827b2e3c163858b0b5e04f4166835703a50b3616686a90e7d084685a834311ae0c3442082111e860a140e3829e803b00745b0435596c2290c6288c611636307c1d38ab8819f1a6c0678fec869f314461f846d183d0d366278c3d0f7231a21a4cb61148631843bf8b1a868f2d7419e8b16868b2eb46398b5d162e0ff455a4293852631ca19fc3210bbe314c19f8b04866f0cdc58b416d8a7e136c2c6816d00890cfe5508ce116950ce660d8c7316ba290458b8c5f156a0e9c627401d948631446308c1f003a2ae219bcc7316ba338455a426798362d745208b1718d2317c55a807904cd0cd633486630d5e4112147c9e7113a244c463897d051e26e202bc2f100ae21020fac7070b72138430e873d0a4606bc0fa43318352148a194cac1162e295458688a116390c8657c8c41153633845a342a78b5e192c37386e1054d0c5630687bf0bce31d203dc1cb14da28345658b8517322ca403d8ba1074e2ec2189c5ad04f90c3638e871916c50c2e4178f310e750c2662f8a4116ba1e6c58b42f1866e0cbc50142a7824a0a9a009c0130dba0bc4184830d0cca08c439f43098026004435786ad049e10e433442319dde0a841af802711fd04062198f008073040401c8230819f3e6439c40b58dce1b84067838700d610e479380b50c390bc63988f190cc504f609e85e2831f19ec34d818f03ba1af436e8bb511110bb634d84bf096a0b4c44486dd1fda3e4439c42d3a08a3bbc05982bd8b8a3dca0c7c1dd0926063a027c6ab0e0a013c327873a85630cf4587426b96a6280467e8b2282531a6c38388b10251032638e80c883bb1a6c094c1290e71040e2d7858b03ba040a11fcdc1047d072e0e5826b14d90a9684982a30c2909ae0e5826a854702cc12880bc85230cbc3ee872b0f861ef46e2421191ae0a44108429f98822a6c5a38af919c22e42148cbb1066e29120b6c16d053d0a1e1488286852b0f14158429396ba08e455a416da14622ac0b68762850b0a145a1429186620cd4594428794c20cbc5364285970a2bac5478ce11841062e620818b168d069637381a484d70cdc4f94229845219d433b8a8084cf054c3c64229952e19e45fc4119823230bc2be8a2e831f1b740c74211988230840dd8c5282d319fc7d481690cc508062ba885d144107d6288829483bb162c6cf41cb86720cd450640e7858e07742e480e6831f19ec4378662830340743eb417f8e0e1ab41354171919e3162069c0d31879047638d871d16a1039e37280e703b904161d18c2081cf10bc7d440db87e61a4c50140af845225e2052c1350a45007e05782b901b602bc15e801f0572029406540af860e0dec057813d1da902be183837b03b2007c05788db019502be057837a81ab081c10840699aa2446c1d8402d805a01a205fc069015641dc0bf8a1f0c7e290a028c7b1029d007e028801f039e043c05f401f806e007a066c3c1023a0a12052c8e7030501be7a0818e803f007c028c30701a9007e0288307003e187c76b810509aa1b84073814e803f03340838113060e014433d806f03b2072c05281810526007c2fb820c80df)) (q (ReplayFast.packedGroup 6 0x79200bcc5b169a365c5ce401185622e8a000c0110dce0b0437082c90596000400c801f0306008400b8049006e010c112801d060e0bec19d804d00b601ae0358b050df22c6a035c6fb0dfa314202fcc530dfa2c7202dcac3042e038c2f488190ff618e41b78b60809b31a46278c5f0b46034a021c01f0b1e091c7858173005211a41c684630085012616486e502d22174073838d08c2119c021c05b0831005e00c818300221b8400b83070085005e010801d00021fd406d80190306004437386e11d8a0b2c164801704aa022c3768049060e0bec078824f03ce098c0fe881f0f4e013480e881d0fe241b408080f900be0414278405f860e0bec1a982df060a21d421f814b03b23ec411780ae809300dc00c404385f60d4c070838b0085008600c818300221b840cf83070031007600b800c8033000400886e70032005c006801d0042163c1238cdb012e089421282108043000400c8231003b330c00cc00100221b8400c8017001a41b400e80e104460b2c373858d02e604543b1401d8032000401040198002004403580c3002f070c00840018022000400f818304590006008801700320b54105807d003a03dc0dc8000803b17dc07340198d121b94309401780221b9c3708ec50596005c00c801d001a23ac024859f00be04b411e813e80bf0b542a5822d07ba23cc44e8913013a1462024c68305961b9437090a71c020a3c70180b1052a069402f90230e71007600c801105960b24372867d066a0a34308401980221b94611401780220b2c035801705aa0064006828f016200742c984dc8033005c105801105960b24372867d066a404c0c0401780220064035801700390066372867d016a0e0a00bc2cb002e003414782950199005e2fb82950705004600880f902da01ec00b801f05b207e401f806f003222b47ca80fb0aea063c0248225060a08340f68889042e003406d825d011a3b4c25e8685062a0e643e686308203205440e87f70fe20da4185835d196e0d92071cc53163a31b46208a4518ea2d8c63184cf03410236199834c80931a1408082968033005c0b6801105b200fc0c1807b01f209c4510801908be08340f68889119a003406d830d0091013654d818b1ca22ffa024c22510ae1fc41a68639069d006601f801f020e04ca00bc271002e004407c816d00f604bc00c8067084a089402680490689019e03f8bac809b19ec34d811304960b6200cc00d00ce075c510831f0032032410c401984523c3442387eb202a00643218a9e803319dc33c8c02802f09c4097807b002203e4026801905ea005a00cc00d061a2e9c5658baf17322ca45c8808d1761005e00690b5084a0d0c07c801901c60ab400b413384060642071c00d061a2a6c37780e2802f0c3409986ef002e3ad4582833d169504ce61b8b4715f2062c1bc412f80f609c40978133004104be138834300f6004407c8289001a0a641338673025d0a660068b1d17620b8c52242898d0604620c0c2991ad904be0c0826f025d09c608a801080f701ec129c545029d01ee03d8545003d01ee03e8011022a094c136801d801a235c85a834300f60df413786ef04c61a0c2a28e03003909be1b68a2e84cf0df45364253802205b416c82030be619f419a8107051a2202127c639157104ce0ee8132846b31a452081bf1759088e1128211868a012403f41e783fa079c18a41fb946e01e4606408b81b6022c19c41f38426108c03c8d8a83cf18e40f3416d8286004600882da80930034186825d003201240714133844a003413340458a7e1c5402240f7852e152a04dc09b1619024e52a8af915d60ab411a4011812603ec008407f8c722eba024c2ad04a601fc016c63916c10046016809305120c1c0248a21044a0044006825d061a0d1407181fd0421038e1a18a5514c227cc53681f3155d00461838093005a038c16e869b0cf6092c80680110ac215747b987391dde237a071c69b0cf63e7c33186dd00a501262c6853f02da04cc33d869b0b7a02b435c80df099500b604986831e160c1c127804d0606024c144824f057a01348368307068600b418690b5172229b45658baf17322ca45c28bb10dde08e416186fb042617ac267807900ea1b6c4388421083a1e9c3a987bd074a09c413780e305d20c6c0fd82af009100b60498289049e0af4026830d216a1a0c1838343028e152c0a4813b04460b74101820b012a00b41558c0f056a064407b814d05da06fc1b587c30f6a368c190419184fa0642181ca0d003327cc156801885db2c44635819b16ad097e156825e849f0034026c69b0be61d3c0269045189a093a15ec683214d0a26086826d098a053a136c58b11d504360a388ee81270c1c049810d004208c60ee800d046214fc112826786e20dcc80e8267174228345658baf17322ca45d386fb0343179c0d04267801a0d0c1814231801a0d0c00582310c7e2eba118c25d06fa0ab400c823104a601fc0df86ed0611094e635863918d108c631f8b6083bb1a1408cc69b015a1ae45cd8ba501be40dc15e4021868602cc006821704ba01ec84d826706fa1bb401082ad0e5600643e48252816719ec34d81dd0dba222433182311ee6127478c85c5004e02cc127410d99860c1c04980130187003412e834300f60df429e822502320cdc131826d0c720d52009c69b065619ec0ee86dd0026222422f82dc8127) (ReplayFast.packedGroup 6 0x338411c8b1b18ae2c3201ac68300023e3417e802b1c060eb400688eb0b3615d408781770dc20b740fc8b93006a00de3778c2f17fe31040c58423192d00d614390b5042e1f7441f88410f561e947a1829f050a005400c803d00672ae46cb8a548033085c42087f7107a1fb400c402b825202ca00ec5f90d020072011c10f0b2e07447e18193024a0b2c16e827f0ab5007638286ab009e3cd475e863280332d440198b62802b2d8c58e8d9718e9002e58b8d9718e100266e08760800b033c00a8738800300043838009000a16e4458873d0c3a06bc025400990f2236c065830701420e2a002c001008600340028daf0d420eb42d0852b059a00240a886450015002600283ad008600346d785a1000214c43d8852b059a0bc4112833b042e167c11f84a906e601b4004804100322b2c52a81fd01250066467802a80132c440b88b56800b00042988043001a426c1788217001214ac02486ef0532007414b80190cde001451b8a03148627e426881aa800b426c178802d00de19bc16186ef0c7621043d58f43004613440a9847b000a2eba011cba11b2e318200ec0430002002429585310e0e008c00e814e8047003402486ef006e426c17882170532099c0368673004600d456581bf055a019201ac6ef21360b0c03d82390ce6426c1788057198204e2011c6730dde2ca40df8ef0801300042988043001a00dc10b8707001201242cf84a9216a0a64036853504ce1bbc84d82f1009a01cc1618023006a01ee34788d30e75008e13385a100461cf2039caeb08ba2b72036c00d060500d602686ef006a0b3c5654035847200d40368ba1037e0ab40ef406d82a60732026cb4316a2143459d404b836641440fa404380021c1c06785d7053602b2020c2f11652280c45f8b568063365c3d68030805722fc5d040178082055c16e40098a56000600080091b5e1ec435084a9036a00ac1af88db002d00ae34380a305660a84140828308e21af200fcb91175a2e140dd8b988023004451b857b144d00462c4857d181900260008009003e060c0f8400980021c146d787b10d42014c1ee81b50c9e28a412c835f05360024054836102a20c9435f862b0c5a20246ad823b0dc600ac2ad817280131ec46d781b506be0a6c382864f0d4220a41b040018002002446d82b9002e1a9c0084017802e0c1c2804011860e06da004c0110012000400684a90aea01b40218af9160a2b0458889f91596012c385809a8097003457c8b05099e0c34178807315d63f2c58b404380020024008806d001a0c34178804b0e16012401b829900f60134337807d0586010a03ec6ef05e2280c17b8b2880f70004004801100da03dc025c00d05e201cc010804b067a01fc1a34073814e152a036c00d061a3a6c168804915860a64036801900de17a4377806b05e200d401682c300e620645d787b7069101b6006806b1586012414c8687061a081c6268b79014e08840368ac1067e27e2036c03500da01cc5218c61061e2fc2039c2c30dde17ac3a488190f561fec6cb8ba102162832036cb6116962d4459d821308460e741ec8e590d92397201acb43144e307c5c28359181900762d682ef0345004600082b7000212a42c68687202600440ca8035003301f45ae4011801a00260008681002200742ac84a91cd21a6c036801900f60cec00b800905e200840258b1700df18e458d404b80d60894161804b0e3a01ac161806f0c72290c0c48c5080df2ffc61b8a2f00e62e42025cc71046a04845d6400980021a0400e84a900f6004403680190ab20804324806f0012190c0d84017802e007a004c33b0c860c7c02d8e8f05861c743758847108a1fac3d482e510020b9c025820f039228f460b8c4b05fe03a426781bd01fa20e41cd800880f71a6c7f68f730dba317202dc63d1871013604689d706e2013407c830706760b6c37082fa803b00740088001095204ac2cf404984de2e42010cb610c722d7200ec001003a000402d8021000201240a7406f8042086202dc6e50dc2033c121888880931a6c34084c50d7a0acc06786dd111209d416e814305b100860008019840e1352008c0010d02004400f88db214e0062008c0010092008437082c10002065434090130022047403582f1006e01ec03e86ed00862c145868b1b13f2134c70685e71df1010e035909b008601bc03581530116016c5cc408b82a61bb426985a31b66154c2f3833d175d01f662f8a4118e22c5c1ac8bac80f70bc40358b611582280c5948213037e3fbc3aa4037806e2d5a010c001004201262c684a8804300040ca868120260044010801d006b1bb408e8001005a00dc0248b05161a2b2c4fc84d30b46054c01a867504ae2baa024c03705e201ac08e82c300860124037ca0d1462290c26981d51b2d012603582f1006e010c376815300b62ebc0248b9880b706fc0ce40498bce03fa021c2c318c228dc5d08213067a06fc3aa4037974e316451d815305d9008662f8b5d148231c458b81531e1e066c5d640118c8600040ca86812026004400ec01f11b6006606e869b002f0d441a983411455004618f80110032005c16182188033059c5648019161d005e079821b1e1a21143d482e504262ea46568a3c8023059c18f8011002e2b2400cc9f7161203d457f40179e1a21143d4801700322e5419e8b488033213440788470f82168c7aa826b067a))) (q (q (ReplayFast.packedGroup 6 0x53c6d786a10456171200cc6870682017435386bc802b000c000800500620212001c01100020b1c00288bd02ba239c2cb81e3201a0c1477080150236045c0018ecd030e117c76883270e6a0d5c0e985e2802b00041638005117a00440f183050ab6165c0e8853d1f86049c2758aef111a0834768845b0e6a0c9a008c001058e001445e820711d61a0c2cb811908d5001600088e7000a1a14132801b0002001400882c70466005400e8012802b0014000801b058e08cc0088023002a0062011c00111ce1a6c12682150043041c08980288037001400d8cc30d4222b40a8854a803700047f88005058e239c66186850022006c0608021065a0c9c05e835702de3a441a58025000e1ccc35c4021803600440008ff1000a007613a8833029d006e00280010022330c3428ff1001207a408c80188023000400288ad19860bcc0ee80f6800b00141c9800500020b1c00d823300220a2c00082c7046607bc38288e7078e041c089829d0dd23b34013838f10d20a92008c70500020b1c2f880110dd20f1c13d87e107060a9200dc00500023fc400082a9002200240f4831100330b1c00d9092802300041548705058e17c410186e90622424c1518e90800b00040028011022a12a42cf82530d0e041c06882070626184a008c001000a0b1c7fd84a90022167c29f814e8023000400282c71ff63fc40a7868711ce242c3e68076800b000400281150022167c01180128023001400082c704660044152801583d2004e0a18ed6802300041638005046619ec34d80ad174a2e6c00c817a800b00047f88513012a004c011872d003a380c00a859f002228345c28baf159629b400280790426362a00ac53d002900760008ff10046004c04a85130d360074010859f013e00441918a0d170a2ebc5658a6d17322e845d380790426168c0ac8d8d03c23b1a011c2c711d640340048ee103d2006e1518122802b004c0008ff1012a144c1638015174a2e6c00e8ee1087a048c0b782030a8a3b8c86083f51d820c9c1ab81d30036011c5df8add14fe2fc45ef81f317e5007600080151fe219ec34d801c8037287c4fc801b1485005616380ad002a0c9c05e800906ae074c1e840159fe20b1c77081e91dbe094415181230d52005447540118026072c00880011fe207e4163853d00460aac5d28033065a0c9c004814d02de0cec012821f216a43140158eb5005a1f0c3628a37144e448c522401b8426006a016d0c5216a00440158eb50f861b143d087c1005a09cc03c81fb180a3d5460a4033800214f40118ff103d24304018c67b0231008e000853d00263fc404a851300460024341853f07a206b454a80d9017d00b655d8aa91d2e2a3a015caf306ce27cc0df8aae8047000429e8ff1058e07a40568ee104a20a8c09180a3016e1aa4341853f1715004e0008ff1001a403433d869b0026167c056801d803a00863a78008803b0f5400cc4c90d7100562e9873e802719ec29e811880130b1c19680bd024500165c28bb108462e82000c0011f1a0012003ced10c0500160028001000e0024072400780020024002859109520014000810f038a00640098007002a00743d88daf0d42193c1af829b0a9625ac35f401d801a30ac1128345050e0c3485a80670042215c420806f0fe21ea46cb834e802b0004002859111d5001e0028001021e071400a840f0b2214fc0848111000e028c1af808300a10066000810f000a074415388ef1f863d2c45e40158b22058c232401380020164002c001000a3d6408781cf1fd600241648089202e216c106400b80d20b72003c09120b6001a004cf59021e073c1838feb05960dec1bb847f0076031a003c03b00a900160008f8d0032004c2548687100615d4002800d026e019c0048217044a008419780070016307c57587dd0f56365a005c32f001618e458d8c75052207e40e3400b865e2be46178031187d001e1978ea30015001600984a90aea000440181e300323e3400e8007000a019c0358ac3023a089401080150046307c57585e706ea365a011c32f00d62b0c08e8675004604747e5402395f20b4c61f4015865e08946348c5f183630f40058c4f0f561ebc2d187dd101e08242e540058d361c1c00285d6800f00040098f8d003a00640eb800100263e3400e8019100612a42ba8219019200047c68019002600740038643046d001e0008f8d0032004c0f18803095215d400e82190cea051402d81b10cea0cbc31e821b18b625bc2688f0d1fa6112c42387fb0aa23a1c3f58007196d004e00c80011f1a004c00680150e0a36bc3d880230b420cec85080a90a5608941a2802b17422ca45c28b9114da2ec42688423030900ae8508225050e42d410b87dd10821f0c7a1829f050a2bcc5549035157500560008f8d0026003401590a1050e006400a8baf17422ca45c28bad14da2ec42118034802b428400a86ed16ba2c5c149825f1569005614390b5042e0d143ee883f10821eac4108f43002a0a14194802d19c200ca01ac6ed00c100ae00c8252802700640008f8d021e00ac0e180128033000406a800111d6166c34182fd075a3e34015800d042e42d400c8baf17422ca45658b85172229b45d885eb09a2108c37d86ef00e9006634180011f1a0bf40158e03075a0034475859b0aea05dc01a8053006e0a1c85a82170fba21043d58f43002a0a7c14280190066) (ReplayFast.packedGroup 5 0x1c00280030e0e000416388e7048a090400480d1022a00840768efb071e210c052817502863b5c13b82790e5e167c261802e801300040038241049200140018707058e239c7f88ffb040a09dc0d38879095233bc00488430a6a14ac1e640098a56167c1a5802e800f000c3838001058e239c006832d001213840b5800702860b8476b400780020b1c001870700121384374800d065a05ac2dc800f1fe2002c1828daf000d002e473822704f90026000800f058e003405e832d000a000c38388e7046600240778e911fe2002c307852b11d60c5c2cf815b052e0cc2007c001001a000c45882c711ce08cc0078008801b0004001870704b600447f28ff102860032008c0010006239c34d867b062d003e2f9800a801b0b1c4738ed7171e00fc0f480ed08be1ba417085f301d5001629880038002031400082c711ce000c00288bd02ca16444e0832d03d6065c18e831909661d14330849b001d001600088e7000a07040028687002200040018131029e1f3408f815e800b000c07d8011002a000416388e7000a156c77080130e0a00345c782e10aca36ba006c0130e0a004400a800d000a006c00080030032235c1128131055209740e588e7002e0cec1ab801d1b5e1a842d083610c5a0d041e986bf0556008c38c82251d6a007a011c05f1842314c77b8c40803b0094634401785ae02547fa87430039004e0088015001a001400d800100060b1c00c8305002e04c415488e700462e3c01f845f064e0d5c0098b9b206e035c1fb80268027000400880050006005400682a90036004c011c019060a0b1c00b813111ce008c5cd83f70e860c9c1ab903701ae009e06f84190a95009612e81cb14822eb40ed8c7280470b5c04a801d91ae072c0a4817d015629145138a31145e1c640dd401982620b1c2d78019064e0d5c0e9810d0279006e00080030022001400e8f10802b00440018001058e006c4ed868102d6023c01182050029008e01c8ff0803719ec00d401d85ae011200dc0010006156434d809f06ae02b415f80df0d71005600082c711ce188c05d83270cd201c4399856880231a0c00a8001058e239c00180050416081c0088ee102d604cc853854a80333b7c175401584da000a009c82302822e3a008c001000a082c101800311ce040c33e82c7056a17cc37490a70026004408381f70a950046008854a80270c9c399874e80232e3c09d819903ed001600080131fe1000e00082c711ce00140ae88bd0022000c00a8019000a005434384a900020b1c45e801103fe147c154815d11ce0cb40b0818d00520a0c15d8077045e006c14e83eb19e9006e3e6814e80331a1c04082750032)) (q (ReplayFast.packedGroup 3 0xc0008709058a0c041ad905505f204d46c940038a42000600088e7058e000c002810f117a002428f8ffb03fe001a004c00111ce0b1c0018005021e3d342988085001222f429a81470276002c37188888017055419681610f321c1c37480bb0112049c396817f035210e4291815b0ccd0026001800500020b1c45e810f11ce07a4006851f1ff6001e10e82610a6a053a002c0030e0e000416388e7000e001427085b90012050c052838f017100260688ff103fe16e42708707058e239c5c7806300520e3c09d8522800b001c002800300020b1c4738009064e02f41ab887909521a1c0bc80990506021c295859e8013) (ReplayFast.packedGroup 0 0x1061000a0e4c002800100061a841d68301058a09a41b182da800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27914 : (runProg 6 (evenMask 217) (s27914,get4 s27914 0) p27914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27914 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z4973,Z897,Z897⟩,⟨(R u52 Z1824 52),Z5718,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2551 121),Z7337,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z271,Z4080,Z271,Z271⟩,⟨(R Z1124 u94 94),Z5258,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1975,Z6051,Z1975,Z1975⟩,⟨(R u126 Z2807 126),(R Z7749 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4386,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5476,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2180,Z6793,Z2180,Z2180⟩,(R u121 Z3046 121)⟩,⟨⟨Z675,Z4560,Z675,Z675⟩,⟨(R u1 Z1669 1),Z5603,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 Z2362 62),Z6959,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z5002,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1877,Z5748,Z1877,Z1877⟩,⟨(R u52 Z2623 52),(R Z7444 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z320 71),Z4196,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5283,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z6716,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u120 Z2856 120) 127)⟩,⟨⟨Z509,Z4440,Z509,Z509⟩,⟨Z1485,Z5512,Z1485,Z1485⟩,⟨Z2233,(R Z6819 u28 28),Z2233,Z2233⟩,(R u62 Z3182 62)⟩,⟨⟨(R u7 Z719 7),Z4603,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,Z5630,Z1726,Z1726⟩,⟨Z2401,Z7037,Z2401,Z2401⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,Z5045,Z1051,Z1051⟩,⟨Z1923,Z5784,Z1923,Z1923⟩,⟨(R u52 Z2680 52),(R Z7578 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4238,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z5429,Z1235,Z1235⟩,⟨Z2071,Z6741,Z2071,Z2071⟩,(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4482,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1559,Z5537,Z1559,Z1559⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6847 u28 28),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z778,Z4655,Z778,Z778⟩,⟨Z1756,Z5663,Z1756,Z1756⟩,⟨(R u127 Z2444 127),(R Z7130 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3614⟩⟩,⟨⟨⟨Z194,Z3879,Z194,Z194⟩,⟨Z1081,Z5233,Z1081,Z1081⟩,⟨Z1952,Z5830,Z1952,Z1952⟩,⟨Z2764,Z7620,Z2764,Z2764⟩⟩,⟨⟨Z386,Z4338,Z386,Z386⟩,⟨Z1355,Z5455,Z1355,Z1355⟩,⟨(R u121 Z2121 121),(R Z6769 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z631,Z4518,Z631,Z631⟩,⟨Z1606,Z5579,Z1606,Z1606⟩,⟨Z2330,Z6892,Z2330,Z2330⟩,Z3373⟩,⟨⟨Z808,Z4703,Z808,Z808⟩,⟨Z1790,Z5687,Z1790,Z1790⟩,⟨(R u108 Z2498 108),Z7294,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,Z4983,Z909,Z909⟩,⟨Z1831,Z5726,Z1831,Z1831⟩,⟨(R u52 Z2563 52),(R Z7355 u28 28),(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z291,Z4092,Z291,Z291⟩,⟨(R u7 Z1132 7),Z5262,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z6299,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u90 Z472 90),Z4400,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1433 90),Z5482,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2204,Z6801,Z2204,Z2204⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z680,Z4570,Z680,Z680⟩,⟨(R u65 Z1694 65),Z5609,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2368 62),Z6964,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z976 20),Z5013,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1898,Z5761,Z1898,Z1898⟩,⟨(R Z2660 u116 116),(R Z7491 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4208,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5290,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2035,Z6723,Z2035,Z2035⟩,(R u127 (R u120 Z2860 120) 127)⟩,⟨⟨(R u76 Z523 76),Z4451,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5519,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2271 108),(R Z6829 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z739 71),Z4624,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1739,Z5638,Z1739,Z1739⟩,⟨Z2408,Z7059,Z2408,Z2408⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,Z5211,Z1058,Z1058⟩,⟨Z1928,Z5800,Z1928,Z1928⟩,⟨Z2719,(R Z7590 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),Z4314,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5437,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u120 Z2076 120),Z6747,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4488,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u127 Z1583 127),Z5553,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6856,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3323⟩,⟨⟨Z788,Z4668,Z788,Z788⟩,⟨Z1760,Z5667,Z1760,Z1760⟩,⟨Z2463,(R Z7178 u28 28),Z2463,Z2463⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3931,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5242,Z1088,Z1088⟩,⟨Z1956,Z5841,Z1956,Z1956⟩,⟨(R Z2770 u125 125),(R Z7646 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4351,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),Z5460,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2128 121),Z6779,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z641,Z4528,Z641,Z641⟩,⟨(R Z1630 u64 64),Z5589,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2339,Z6919,Z2339,Z2339⟩,Z3385⟩,⟨⟨(R u65 Z843 65),Z4923,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z5693,Z1799,Z1799⟩,⟨(R u57 Z2512 57),Z7300,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),Z4992,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u108 Z1849 108),Z5733,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7398,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z296,Z4100,Z296,Z296⟩,⟨(R u7 Z1146 7),Z5268,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z6431,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2837⟩,⟨⟨(R u76 Z479 76),Z4414,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1461,Z5492,Z1461,Z1461⟩,⟨(R u108 Z2220 108),(R Z6808 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3071⟩,⟨⟨(R Z699 u94 94),Z4576,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1701 65),Z5615,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2384 126),(R Z6972 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 (R u20 Z986 20) 52),Z5027,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1905,Z5768,Z1905,Z1905⟩,⟨(R Z2664 u116 116),Z7498,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4216,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1199 20),Z5298,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2054 u56 56),Z6728,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u120 Z2907 120)⟩,⟨⟨(R u76 Z574 76),Z4462,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 Z1509 62),Z5524,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6833,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z746 71),Z4632,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,Z5648,Z1744,Z1744⟩,⟨Z2431,(R Z7072 u28 28),Z2431,Z2431⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,Z5216,Z1072,Z1072⟩,⟨Z1936,Z5809,Z1936,Z1936⟩,⟨Z2735,(R Z7596 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),Z4322,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z5445,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z6754 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2943 57)⟩,⟨⟨Z605,Z4492,Z605,Z605⟩,⟨(R u127 Z1588 127),Z5564,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2316,Z6862,Z2316,Z2316⟩,Z3337⟩,⟨⟨(R u76 Z797 76),Z4678,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1764,Z5675,Z1764,Z1764⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7217 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4056,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1101,Z5248,Z1101,Z1101⟩,⟨Z1965,Z5855,Z1965,Z1965⟩,⟨(R u62 Z2780 62),(R Z7696 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4362,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1385,Z5466,Z1385,Z1385⟩,⟨(R Z2157 u44 44),(R Z6783 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3018⟩,⟨⟨Z649,Z4536,Z649,Z649⟩,⟨Z1640,Z5593,Z1640,Z1640⟩,⟨(R Z2346 u125 125),Z6924,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3412⟩,⟨⟨(R u65 Z851 65),Z4933,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z5700,Z1814,Z1814⟩,⟨(R u121 Z2535 121),(R Z7322 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z4996,Z958,Z958⟩,⟨(R Z1867 u116 116),Z5739,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7417,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z4108,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z5273,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R Z6539 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u120 Z2852 120)⟩,⟨⟨Z484,Z4426,Z484,Z484⟩,⟨Z1471,Z5499,Z1471,Z1471⟩,⟨(R u108 Z2225 108),Z6812,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z704 u94 94),Z4594,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1712,Z5623,Z1712,Z1712⟩,⟨(R u126 Z2391 126),(R Z6992 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,Z5036,Z1032,Z1032⟩,⟨Z1919,Z5774,Z1919,Z1919⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z7568 u28 28),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u71 Z333 71),Z4228,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1223 120),Z5305,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2064 120),Z6735,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4474,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u62 Z1520 62),Z5528,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u108 Z2279 108),(R Z6841 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨Z1751,Z5657,Z1751,Z1751⟩,⟨(R u127 Z2439 127),Z7096,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3594⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3875,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1076,Z5223,Z1076,Z1076⟩,⟨Z1948,Z5821,Z1948,Z1948⟩,⟨Z2744,Z7606,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z367 71),Z4330,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5449,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),Z6759,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z625,Z4506,Z625,Z625⟩,⟨(R u127 Z1595 127),Z5572,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2321,Z6868,Z2321,Z2321⟩,Z3352⟩,⟨⟨(R u76 Z801 76),Z4694,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1773,Z5681,Z1773,Z1773⟩,⟨(R u108 Z2487 108),(R Z7248 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3663⟩⟩,⟨⟨⟨Z267,Z4072,Z267,Z267⟩,⟨Z1109,Z5252,Z1109,Z1109⟩,⟨Z1971,Z5987,Z1971,Z1971⟩,⟨(R u62 Z2792 62),(R Z7741 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z440,Z4376,Z440,Z440⟩,⟨Z1391,Z5471,Z1391,Z1391⟩,⟨(R Z2162 u44 44),Z6787,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u57 Z3032 57)⟩,⟨⟨Z653,Z4540,Z653,Z653⟩,⟨(R (R Z1656 u94 94) u128 128),Z5599,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u62 Z2354 62),Z6934,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3420⟩,⟨⟨Z864,Z4964,Z864,Z864⟩,⟨Z1818,Z5711,Z1818,Z1818⟩,⟨(R u121 Z2544 121),Z7327,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z899 90),Z4977,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1825,Z5719,Z1825,Z1825⟩,⟨Z2556,(R Z7343 u28 28),Z2556,Z2556⟩⟩,⟨⟨Z287,Z4082,Z287,Z287⟩,⟨(R Z1126 u94 94),Z5259,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1976,Z6245,Z1976,Z1976⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7751 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4390,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u90 Z1424 90),Z5477,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2187 u122 122),Z6795,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 Z3048 121)⟩,⟨⟨Z676,Z4562,Z676,Z676⟩,⟨(R u1 Z1672 1),Z5604,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2364 62),Z6960,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),Z5005,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,Z5754,Z1879,Z1879⟩,⟨Z2632,(R Z7446 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z4200,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5285,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z6718,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u120 Z2857 120)⟩,⟨⟨(R Z514 u12 12),Z4444,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1487,Z5515,Z1487,Z1487⟩,⟨Z2241,Z6820,Z2241,Z2241⟩,(R u62 Z3183 62)⟩,⟨⟨(R u7 Z720 7),Z4614,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,Z5632,Z1729,Z1729⟩,⟨Z2402,Z7055,Z2402,Z2402⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1053,Z5049,Z1053,Z1053⟩,⟨Z1924,Z5789,Z1924,Z1924⟩,⟨(R u52 (R u20 Z2681 20) 52),Z7581,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4240,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z5434,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2072 120),Z6742,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4483,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1564,Z5540,Z1564,Z1564⟩,⟨(R u108 Z2285 108),Z6848,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3317⟩,⟨⟨(R Z780 u12 12),Z4656,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1757,Z5664,Z1757,Z1757⟩,⟨(R u127 Z2446 127),Z7153,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5235,Z1082,Z1082⟩,⟨Z1953,Z5833,Z1953,Z1953⟩,⟨(R Z2766 u125 125),(R Z7633 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4340,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5457,Z1358,Z1358⟩,⟨(R u121 Z2123 121),Z6770,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z632,Z4522,Z632,Z632⟩,⟨Z1620,Z5582,Z1620,Z1620⟩,⟨Z2332,Z6894,Z2332,Z2332⟩,Z3375⟩,⟨⟨(R u1 Z814 1),Z4704,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z5688,Z1791,Z1791⟩,⟨(R Z2504 u128 128),Z7295,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z910 90),Z4985,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u52 Z1834 52),Z5728,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2572 52),(R Z7356 u28 28),(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨Z293,Z4094,Z293,Z293⟩,⟨(R u7 Z1135 7),Z5263,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z6311 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2816 126)⟩,⟨⟨Z473,Z4403,Z473,Z473⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5484,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2207,Z6803,Z2207,Z2207⟩,(R u121 Z3058 121)⟩,⟨⟨Z685,Z4571,Z685,Z685⟩,⟨(R u65 Z1695 65),Z5610,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2377 126),Z6965,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 (R u20 Z977 20) 52),Z5014,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1899,Z5762,Z1899,Z1899⟩,⟨(R Z2661 u116 116),Z7494,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4210,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z5292,Z1182,Z1182⟩,⟨Z2041,Z6724,Z2041,Z2041⟩,(R u127 Z2862 127)⟩,⟨⟨(R u76 Z529 76),Z4452,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5521,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6830,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4626,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1740,Z5639,Z1740,Z1740⟩,⟨(R Z2427 u63 63),Z7061,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,Z5212,Z1064,Z1064⟩,⟨Z1930,Z5802,Z1930,Z1930⟩,⟨Z2725,(R Z7591 u28 28),Z2725,Z2725⟩⟩,⟨⟨(R u7 Z344 7),Z4316,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5441,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2078,Z6749,Z2078,Z2078⟩,(R u57 Z2940 57)⟩,⟨⟨(R u76 Z593 76),Z4489,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1584,Z5557,Z1584,Z1584⟩,⟨(R u108 Z2289 108),Z6857,(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3325⟩,⟨⟨(R u76 Z790 76),Z4674,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1761,Z5668,Z1761,Z1761⟩,⟨(R (R Z2475 u44 44) u64 64),Z7189,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3947,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1093,Z5243,Z1093,Z1093⟩,⟨Z1957,Z5845,Z1957,Z1957⟩,⟨(R Z2771 u125 125),Z7672,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4352,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,Z5462,Z1372,Z1372⟩,⟨Z2131,Z6780,Z2131,Z2131⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z644,Z4530,Z644,Z644⟩,⟨(R (R Z1632 u28 28) u64 64),Z5590,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2342 u125 125),Z6920,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3386⟩,⟨⟨(R u65 Z845 65),Z4924,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z5694,Z1803,Z1803⟩,⟨(R u57 Z2518 57),(R Z7310 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),Z4993,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1851,Z5734,Z1851,Z1851⟩,⟨(R (R Z2608 u116 116) u122 122),Z7412,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z297,Z4102,Z297,Z297⟩,⟨(R u7 Z1148 7),Z5269,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z6447,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2838⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4416,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1464,Z5494,Z1464,Z1464⟩,⟨(R u108 Z2221 108),Z6809,(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R Z701 u94 94),Z4582,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1703 65),Z5617,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2386 126),Z6974,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u52 (R u20 Z989 20) 52),Z5029,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1909,Z5769,Z1909,Z1909⟩,⟨Z2665,Z7501,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z330 71),Z4218,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),Z5299,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2058,Z6731,Z2058,Z2058⟩,(R u120 Z2908 120)⟩,⟨⟨(R u76 Z575 76),Z4464,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u62 Z1510 62),Z5525,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u108 Z2276 108),Z6834,(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z748 71),Z4634,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,Z5653,Z1746,Z1746⟩,⟨(R u127 Z2433 127),Z7073,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,Z5218,Z1073,Z1073⟩,⟨Z1937,Z5812,Z1937,Z1937⟩,⟨Z2740,Z7598,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z364 71),Z4324,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),Z5446,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6755,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2944 57)⟩,⟨⟨Z609,Z4494,Z609,Z609⟩,⟨(R u127 Z1589 127),Z5566,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2318,Z6863,Z2318,Z2318⟩,Z3339⟩,⟨⟨Z798,Z4680,Z798,Z798⟩,⟨Z1765,Z5676,Z1765,Z1765⟩,⟨(R u108 Z2481 108),Z7218,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3645⟩⟩,⟨⟨⟨Z247,Z4062,Z247,Z247⟩,⟨Z1102,Z5249,Z1102,Z1102⟩,⟨Z1966,Z5858,Z1966,Z1966⟩,⟨(R u62 Z2781 62),(R Z7733 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4364,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,Z5467,Z1388,Z1388⟩,⟨(R Z2159 u44 44),Z6784,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u57 Z3020 57)⟩,⟨⟨Z650,Z4537,Z650,Z650⟩,⟨(R Z1653 u94 94),Z5594,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2347 u125 125),Z6925,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3413⟩,⟨⟨(R u65 Z853 65),Z4935,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1815,Z5703,Z1815,Z1815⟩,⟨(R u121 Z2538 121),Z7323,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,Z4997,Z961,Z961⟩,⟨Z1871,Z5741,Z1871,Z1871⟩,⟨(R u52 Z2618 52),Z7418,(R u52 Z2618 52),(R u52 Z2618 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4114,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5275,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6713,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u120 Z2853 120) 127)⟩,⟨⟨(R u90 Z485 90),Z4428,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1472,Z5501,Z1472,Z1472⟩,⟨Z2226,Z6813,Z2226,Z2226⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z710 7),Z4598,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1717,Z5625,Z1717,Z1717⟩,⟨(R u126 Z2393 126),(R Z6993 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,Z5040,Z1038,Z1038⟩,⟨Z1920,Z5775,Z1920,Z1920⟩,⟨(R u52 Z2674 52),Z7569,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z334,Z4232,Z334,Z334⟩,⟨(R u120 Z1224 120),Z5308,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2067,Z6737,Z2067,Z2067⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4476,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1553,Z5530,Z1553,Z1553⟩,⟨(R u108 Z2280 108),(R Z6842 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z761,Z4650,Z761,Z761⟩,⟨Z1752,Z5658,Z1752,Z1752⟩,⟨Z2440,Z7100,Z2440,Z2440⟩,Z3595⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3876,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1078,Z5228,Z1078,Z1078⟩,⟨Z1949,Z5823,Z1949,Z1949⟩,⟨Z2749,Z7607,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z368 71),Z4332,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5450,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2115 121),Z6764,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2948 57)⟩,⟨⟨Z626,Z4508,Z626,Z626⟩,⟨(R u127 Z1597 127),Z5573,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2322,Z6869,Z2322,Z2322⟩,Z3353⟩,⟨⟨(R u76 Z802 76),Z4695,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1782,Z5682,Z1782,Z1782⟩,⟨Z2489,(R Z7249 u28 28),Z2489,Z2489⟩,Z3670⟩⟩,⟨⟨⟨Z268,Z4074,Z268,Z268⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨Z1972,Z6001,Z1972,Z1972⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7743 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z447,Z4378,Z447,Z447⟩,⟨Z1392,Z5473,Z1392,Z1392⟩,⟨Z2171,Z6788,Z2171,Z2171⟩,(R u57 Z3033 57)⟩,⟨⟨Z654,Z4546,Z654,Z654⟩,⟨(R (R Z1658 u94 94) u128 128),Z5600,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u62 Z2356 62),(R Z6936 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3422⟩,⟨⟨(R u20 Z865 20),Z4966,(R u20 Z865 20),(R u20 Z865 20)⟩,⟨Z1819,Z5712,Z1819,Z1819⟩,⟨(R u121 Z2547 121),Z7331,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3753,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z907 90),Z4979,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u52 Z1828 52),Z5723,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2560,(R Z7353 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z288,Z4084,Z288,Z288⟩,⟨(R Z1127 u94 94),Z5260,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),(R Z6253 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7798,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4392,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1426 76),Z5479,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2189,(R Z6796 u28 28),Z2189,Z2189⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z677,Z4564,Z677,Z677⟩,⟨(R u65 Z1689 65),Z5606,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2365 62),(R Z6961 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5006,Z969,Z969⟩,⟨Z1893,Z5755,Z1893,Z1893⟩,⟨Z2651,Z7489,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z4204,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5286,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z6720,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u120 Z2858 120)⟩,⟨⟨(R Z515 u12 12),Z4448,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1490,Z5516,Z1490,Z1490⟩,⟨(R u108 Z2269 108),Z6822,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z722 7),Z4616,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1730,Z5634,Z1730,Z1730⟩,⟨Z2403,Z7056,Z2403,Z2403⟩,Z3531⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨Z1054,Z5052,Z1054,Z1054⟩,⟨Z1925,Z5790,Z1925,Z1925⟩,⟨(R u52 (R u20 Z2682 20) 52),Z7582,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4246,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5435,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u120 Z2073 120),Z6743,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u76 Z589 76),Z4484,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1581,Z5544,Z1581,Z1581⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6849,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3319⟩,⟨⟨(R u76 Z785 76),Z4660,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1758,Z5665,Z1758,Z1758⟩,⟨Z2449,Z7155,Z2449,Z2449⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3914,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1084,Z5238,Z1084,Z1084⟩,⟨Z1954,Z5838,Z1954,Z1954⟩,⟨(R Z2767 u125 125),Z7635,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4344,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z5458,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2125 121),Z6772,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z635,Z4524,Z635,Z635⟩,⟨(R (R Z1628 u28 28) u64 64),Z5587,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2334,Z6901,Z2334,Z2334⟩,Z3382⟩,⟨⟨(R u1 Z823 1),Z4714,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,Z5689,Z1794,Z1794⟩,⟨Z2507,(R Z7297 u28 28),Z2507,Z2507⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),Z4989,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u52 Z1837 52),Z5730,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2585,(R Z7357 u28 28),Z2585,Z2585⟩⟩,⟨⟨Z294,Z4096,Z294,Z294⟩,⟨(R u7 Z1137 7),Z5264,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z6415,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u90 Z476 90),Z4404,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1447,Z5486,Z1447,Z1447⟩,⟨(R Z2210 u44 44),Z6806,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u121 Z3059 121)⟩,⟨⟨Z687,Z4572,Z687,Z687⟩,⟨(R u65 Z1698 65),Z5611,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2380 126),Z6968,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 (R u20 Z980 20) 52),Z5015,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1902,Z5764,Z1902,Z1902⟩,⟨(R Z2662 u116 116),Z7495,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4212,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1193 20),Z5294,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2048,Z6725,Z2048,Z2048⟩,(R u127 Z2865 127)⟩,⟨⟨Z545,Z4454,Z545,Z545⟩,⟨(R (R Z1498 u94 94) u125 125),Z5522,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2273 108),Z6831,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z742 71),Z4628,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,Z5641,Z1741,Z1741⟩,⟨Z2428,Z7069,Z2428,Z2428⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,Z5214,Z1067,Z1067⟩,⟨Z1931,Z5803,Z1931,Z1931⟩,⟨Z2726,(R Z7592 u28 28),Z2726,Z2726⟩⟩,⟨⟨(R u71 Z361 71),Z4318,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),Z5443,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z6751,Z2083,Z2083⟩,(R u57 Z2941 57)⟩,⟨⟨Z599,Z4490,Z599,Z599⟩,⟨Z1585,Z5560,Z1585,Z1585⟩,⟨Z2295,Z6858,Z2295,Z2295⟩,Z3328⟩,⟨⟨(R u76 Z795 76),Z4675,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1762,Z5670,Z1762,Z1762⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7192 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3955,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1098,Z5245,Z1098,Z1098⟩,⟨Z1961,Z5848,Z1961,Z1961⟩,⟨Z2772,(R Z7690 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z422 65),Z4354,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,Z5464,Z1378,Z1378⟩,⟨Z2136,Z6781,Z2136,Z2136⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z646,Z4532,Z646,Z646⟩,⟨Z1637,Z5591,Z1637,Z1637⟩,⟨(R Z2344 u125 125),(R Z6922 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3388⟩,⟨⟨(R u65 Z847 65),Z4925,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z5696,Z1805,Z1805⟩,⟨(R u57 Z2522 57),Z7320,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z928,Z4994,Z928,Z928⟩,⟨(R u108 Z1855 108),Z5736,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7413 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z298,Z4103,Z298,Z298⟩,⟨(R u7 Z1149 7),Z5270,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z6453 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4422,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1469,Z5495,Z1469,Z1469⟩,⟨(R u108 Z2222 108),Z6810,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u108 Z3107 108)⟩,⟨⟨(R Z702 u94 94),Z4584,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1704 65),Z5619,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2388 126),Z6976,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5030,Z1023,Z1023⟩,⟨Z1911,Z5770,Z1911,Z1911⟩,⟨(R u52 Z2668 52),(R Z7502 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z331 71),Z4222,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1217 120),Z5301,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2059 120),Z6732,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u120 Z2914 120)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4470,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u62 Z1515 62),Z5526,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6836,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z751 71),Z4636,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1749,Z5655,Z1749,Z1749⟩,⟨(R u127 Z2435 127),Z7075,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,Z5220,Z1074,Z1074⟩,⟨Z1940,Z5817,Z1940,Z1940⟩,⟨Z2741,Z7599,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z365 71),Z4326,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1322 90),Z5447,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u57 Z2097 57),Z6756,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2945 57)⟩,⟨⟨Z620,Z4496,Z620,Z620⟩,⟨(R u127 Z1592 127),Z5568,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2319,Z6864,Z2319,Z2319⟩,Z3341⟩,⟨⟨Z799,Z4686,Z799,Z799⟩,⟨Z1767,Z5678,Z1767,Z1767⟩,⟨Z2482,Z7220,Z2482,Z2482⟩,Z3647⟩⟩,⟨⟨⟨Z263,Z4064,Z263,Z263⟩,⟨Z1103,Z5250,Z1103,Z1103⟩,⟨Z1968,Z5864,Z1968,Z1968⟩,⟨(R u62 Z2789 62),(R Z7734 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4372,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,Z5468,Z1389,Z1389⟩,⟨(R Z2160 u44 44),Z6785,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u57 Z3021 57)⟩,⟨⟨Z651,Z4538,Z651,Z651⟩,⟨(R (R Z1654 u94 94) u128 128),Z5596,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2348,Z6926,Z2348,Z2348⟩,Z3415⟩,⟨⟨(R u65 Z854 65),Z4954,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,Z5709,Z1816,Z1816⟩,⟨(R u121 Z2541 121),Z7325,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3782,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z4998,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1874,Z5743,Z1874,Z1874⟩,⟨(R u52 Z2619 52),Z7420,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4116,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5277,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z6714,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u120 Z2854 120)⟩,⟨⟨(R u90 Z486 90),Z4430,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1473,Z5504,Z1473,Z1473⟩,⟨Z2228,Z6815,Z2228,Z2228⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z714 7),Z4600,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,Z5626,Z1723,Z1723⟩,⟨(R u126 Z2394 126),(R Z6995 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,Z5042,Z1041,Z1041⟩,⟨Z1921,Z5777,Z1921,Z1921⟩,⟨(R u52 (R u20 Z2675 20) 52),Z7571,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4235,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1228 120),Z5419,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2068 120),(R Z6738 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R u120 Z2928 120) u128 128)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4478,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1554,Z5535,Z1554,Z1554⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6843 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z768,Z4652,Z768,Z768⟩,⟨Z1754,Z5659,Z1754,Z1754⟩,⟨(R u127 Z2441 127),Z7101,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3596⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3877,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1079,Z5229,Z1079,Z1079⟩,⟨Z1950,Z5824,Z1950,Z1950⟩,⟨Z2757,Z7612,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z369 71),Z4334,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5452,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2117 121),Z6766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z628,Z4514,Z628,Z628⟩,⟨(R u127 Z1598 127),Z5575,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2323,Z6888,Z2323,Z2323⟩,Z3355⟩,⟨⟨(R u76 Z803 76),Z4696,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1787,Z5683,Z1787,Z1787⟩,⟨(R u108 Z2491 108),(R Z7251 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3672⟩⟩,⟨⟨⟨Z269,Z4076,Z269,Z269⟩,⟨Z1115,Z5254,Z1115,Z1115⟩,⟨Z1973,Z6003,Z1973,Z1973⟩,⟨(R u126 Z2803 126),(R Z7745 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z458,Z4382,Z458,Z458⟩,⟨Z1393,Z5474,Z1393,Z1393⟩,⟨(R u108 Z2173 108),Z6790,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u57 Z3034 57)⟩,⟨⟨Z657,Z4548,Z657,Z657⟩,⟨Z1659,Z5601,Z1659,Z1659⟩,⟨(R u62 Z2358 62),Z6937,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3424⟩,⟨⟨(R u20 Z877 20),Z4967,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u52 Z1821 52),Z5713,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2548 121),Z7332,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z908 90),Z4980,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u52 Z1830 52),Z5725,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2561 52),(R Z7354 u28 28),(R u52 Z2561 52),(R u52 Z2561 52)⟩⟩,⟨⟨Z289,Z4086,Z289,Z289⟩,⟨(R Z1128 u94 94),Z5261,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1986 7),Z6281,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4396,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5481,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2202,Z6800,Z2202,Z2202⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z679,Z4566,Z679,Z679⟩,⟨(R u65 Z1692 65),Z5608,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2367 62),Z6962,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 (R u20 Z974 20) 52),Z5010,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1894,Z5759,Z1894,Z1894⟩,⟨Z2656,Z7490,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),Z4206,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5288,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z6722,Z2030,Z2030⟩,(R u127 (R u120 Z2859 120) 127)⟩,⟨⟨(R u76 Z522 76),Z4450,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5517,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2270 108),Z6823,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z723 7),Z4622,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,Z5636,Z1735,Z1735⟩,⟨Z2406,(R Z7058 u28 28),Z2406,Z2406⟩,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,Z5210,Z1056,Z1056⟩,⟨Z1927,Z5794,Z1927,Z1927⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z7589 u28 28),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4248,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5436,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u120 Z2075 120),Z6745,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4486,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1582,Z5549,Z1582,Z1582⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6850,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3321⟩,⟨⟨Z787,Z4666,Z787,Z787⟩,⟨Z1759,Z5666,Z1759,Z1759⟩,⟨Z2454,Z7173,Z2454,Z2454⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3915,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1086,Z5241,Z1086,Z1086⟩,⟨Z1955,Z5839,Z1955,Z1955⟩,⟨(R Z2769 u125 125),Z7637,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4348,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),Z5459,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2126 121),Z6773,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z638,Z4526,Z638,Z638⟩,⟨(R (R Z1629 u28 28) u64 64),Z5588,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2336,(R Z6907 u28 28),Z2336,Z2336⟩,Z3384⟩,⟨⟨(R u65 Z840 65),Z4716,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z5691,Z1797,Z1797⟩,⟨(R u57 Z2509 57),Z7298,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z919 20),Z4991,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1845,Z5732,Z1845,Z1845⟩,⟨Z2593,(R Z7361 u28 28),Z2593,Z2593⟩⟩,⟨⟨Z295,Z4098,Z295,Z295⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6423,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2825⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4408,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1458,Z5488,Z1458,Z1458⟩,⟨(R Z2212 u44 44),Z6807,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u121 Z3060 121)⟩,⟨⟨Z689,Z4574,Z689,Z689⟩,⟨(R u65 Z1700 65),Z5613,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2382 126),Z6971,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 (R u20 Z983 20) 52),Z5019,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1903,Z5766,Z1903,Z1903⟩,⟨(R Z2663 u116 116),Z7496,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4214,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u20 Z1194 20),Z5296,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z2053 u56 56),Z6726,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u127 Z2866 127)⟩,⟨⟨(R u76 Z573 76),Z4456,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 Z1504 62),Z5523,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u108 Z2274 108),Z6832,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z745 71),Z4631,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,Z5645,Z1743,Z1743⟩,⟨(R u127 Z2430 127),Z7070,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,Z5215,Z1070,Z1070⟩,⟨Z1934,Z5805,Z1934,Z1934⟩,⟨Z2729,(R Z7594 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z362 71),Z4320,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),Z5444,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z6753,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2942 57)⟩,⟨⟨Z602,Z4491,Z602,Z602⟩,⟨(R u127 Z1586 127),Z5562,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2310,Z6860,Z2310,Z2310⟩,Z3333⟩,⟨⟨(R u76 Z796 76),Z4676,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1763,Z5674,Z1763,Z1763⟩,⟨(R (R Z2479 u44 44) u64 64),Z7216,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3966,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1100,Z5247,Z1100,Z1100⟩,⟨Z1963,Z5853,Z1963,Z1963⟩,⟨(R u62 Z2777 62),(R Z7691 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4356,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z5465,Z1379,Z1379⟩,⟨Z2145,Z6782,Z2145,Z2145⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z647,Z4535,Z647,Z647⟩,⟨Z1638,Z5592,Z1638,Z1638⟩,⟨(R Z2345 u125 125),Z6923,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3390⟩,⟨⟨(R u65 Z849 65),Z4931,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z5698,Z1813,Z1813⟩,⟨Z2530,Z7321,Z2530,Z2530⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z4995,Z932,Z932⟩,⟨(R u108 Z1862 108),Z5738,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2611 u122 122),Z7416,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z4104,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z5271,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z6469,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨(R u90 Z483 90),Z4424,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1470,Z5497,Z1470,Z1470⟩,⟨(R u108 Z2223 108),Z6811,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z703 u94 94),Z4590,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,Z5621,Z1706,Z1706⟩,⟨(R u126 Z2390 126),Z6986,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,Z5034,Z1028,Z1028⟩,⟨Z1914,Z5772,Z1914,Z1914⟩,⟨(R u52 Z2669 52),(R Z7523 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4224,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,Z5303,Z1222,Z1222⟩,⟨(R u120 Z2062 120),Z6733,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u120 Z2920 120)⟩,⟨⟨(R u76 Z577 76),Z4472,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u62 Z1516 62),Z5527,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6840 u28 28),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R u127 Z3257 127)⟩,⟨⟨Z754,Z4642,Z754,Z754⟩,⟨Z1750,Z5656,Z1750,Z1750⟩,⟨(R u127 Z2437 127),Z7095,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1075,Z5222,Z1075,Z1075⟩,⟨Z1945,Z5819,Z1945,Z1945⟩,⟨Z2743,Z7605,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z366 71),Z4328,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1328 90),Z5448,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 Z2099 57),Z6757,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2946 57)⟩,⟨⟨Z621,Z4500,Z621,Z621⟩,⟨(R u127 Z1594 127),Z5570,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2320,Z6866,Z2320,Z2320⟩,Z3351⟩,⟨⟨Z800,Z4688,Z800,Z800⟩,⟨Z1770,Z5680,Z1770,Z1770⟩,⟨(R u108 Z2485 108),Z7221,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3651⟩⟩,⟨⟨⟨Z265,Z4068,Z265,Z265⟩,⟨Z1108,Z5251,Z1108,Z1108⟩,⟨Z1969,Z5977,Z1969,Z1969⟩,⟨(R u62 Z2790 62),(R Z7735 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z436,Z4374,Z436,Z436⟩,⟨Z1390,Z5469,Z1390,Z1390⟩,⟨Z2161,Z6786,Z2161,Z2161⟩,(R u57 Z3022 57)⟩,⟨⟨Z652,Z4539,Z652,Z652⟩,⟨(R (R Z1655 u94 94) u128 128),Z5598,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u62 Z2351 62),Z6933,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3417⟩,⟨⟨(R u65 Z856 65),Z4960,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,Z5710,Z1817,Z1817⟩,⟨(R u121 Z2542 121),Z7326,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3783,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z5000,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1876,Z5745,Z1876,Z1876⟩,⟨(R u52 Z2620 52),Z7423,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4194,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5279,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z6715,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u120 Z2855 120)⟩,⟨⟨Z493,Z4438,Z493,Z493⟩,⟨Z1484,Z5509,Z1484,Z1484⟩,⟨Z2232,Z6817,Z2232,Z2232⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z716 7),Z4602,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,Z5628,Z1724,Z1724⟩,⟨Z2396,Z7009,Z2396,Z2396⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,Z5043,Z1044,Z1044⟩,⟨Z1922,Z5781,Z1922,Z1922⟩,⟨(R u52 (R u20 Z2676 20) 52),Z7577,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4236,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),Z5425,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2070 120),Z6740,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨⟨(R u76 Z586 76),Z4481,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1558,Z5536,Z1558,Z1558⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6845 u28 28),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z774,Z4654,Z774,Z774⟩,⟨Z1755,Z5661,Z1755,Z1755⟩,⟨(R u127 Z2443 127),Z7107,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3613⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3878,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1080,Z5230,Z1080,Z1080⟩,⟨Z1951,Z5826,Z1951,Z1951⟩,⟨Z2758,Z7613,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z370 71),Z4336,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5454,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),Z6768,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z629,Z4516,Z629,Z629⟩,⟨Z1600,Z5577,Z1600,Z1600⟩,⟨Z2325,Z6889,Z2325,Z2325⟩,Z3372⟩,⟨⟨Z804,Z4702,Z804,Z804⟩,⟨Z1788,Z5685,Z1788,Z1788⟩,⟨(R u108 Z2493 108),Z7267,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3675⟩⟩,⟨⟨⟨Z270,Z4078,Z270,Z270⟩,⟨Z1121,Z5256,Z1121,Z1121⟩,⟨Z1974,Z6049,Z1974,Z1974⟩,⟨(R u126 Z2806 126),(R Z7748 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4384,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),Z5475,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 Z2177 108),Z6792,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z663,Z4554,Z663,Z663⟩,⟨(R u1 Z1663 1),Z5602,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2360 62),Z6939,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3425⟩,⟨⟨(R u90 Z895 90),Z4972,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1822,Z5715,Z1822,Z1822⟩,⟨(R u121 Z2550 121),(R Z7333 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27914 ok27914)
