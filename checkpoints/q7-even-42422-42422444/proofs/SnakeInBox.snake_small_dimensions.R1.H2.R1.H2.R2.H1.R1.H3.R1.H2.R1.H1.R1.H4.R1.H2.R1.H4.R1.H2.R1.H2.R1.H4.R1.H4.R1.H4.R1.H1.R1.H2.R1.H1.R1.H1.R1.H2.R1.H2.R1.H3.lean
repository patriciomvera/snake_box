import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s40118 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 8560289146082511536176) (lf 90117)) (node (lf 55528894275589) (lf 8265105201110486532124) (lf 55528894275589) (lf 55528894275589)) (node (lf 126458200121538) (lf 1080990361923141684) (lf 126458200121538) (lf 126458200121538)) (node (lf 108203214782563847118798918) (lf 1144046255204139120) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017446539126980612) (lf 94566053412875) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 1035920280117641256) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 8043645209526441345082) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 1103509462390210586) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10256777044238822162438) (lf 837753097467363352) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1387137825643986964) (lf 864785693166534700) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804250415303) (lf 1144019866924908608) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 1103496271471706186) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279038238836817932) (lf 1008889886126374936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405495) (lf 864793387331960884) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832738461) (lf 8043744303011894837332) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 8191327223218675843084) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3457381) (lf 8560226107782356140102) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 7822194198753371848744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745221) (lf 7896071254737473241142) (lf 57730333745221) (lf 57730333745221)) (node (lf 8781695141208057757862) (lf 1103503963624030216) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9961593105863934033926) (lf 105561169854471) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 97318390292645) (lf 1008898682219397160) (lf 97318390292645) (lf 97318390292645)) (node (lf 131956429430988) (lf 1144016568390025274) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856913489) (lf 1103486373316771876) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48930482233367) (lf 7527091320773662916632) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107989974220062870) (lf 918828888695078956) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348761) (lf 116554944118856) (lf 53332287348761) (lf 53332287348761)) (node (lf 140203706269886) (lf 5903633718300100444168) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1826971) (lf 7895963154052764991516) (lf 1826971) (lf 1826971)) (node (lf 106115691323553) (lf 1144019866924613684) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114603743) (lf 1080980466855444564) (lf 17114603743) (lf 17114603743)) (node (lf 3473717) (lf 7969714098252183502870) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 92365688045608) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980291) (lf 8855355989767643299894) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227497) (lf 1103503963892465676) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403094675) (lf 702645109585575960) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 981879282806980652) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 8043699256020504772672) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 1103512761730449446) (lf 974899) (lf 974899))) (node (node (lf 119307817394327) (lf 8855301930079440338968) (lf 119307817394327) (lf 119307817394327)) (node (lf 8120606761) (lf 8265123224305089069100) (lf 8120606761) (lf 8120606761)) (node (lf 119311441764505) (lf 123153356161096) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178765) (lf 7305703361494888349704) (lf 3178765) (lf 3178765))) (node (node (lf 15100813469) (lf 963856087936040988) (lf 15100813469) (lf 15100813469)) (node (lf 15235342531) (lf 1080976068271767604) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179345) (lf 1080981566367072342) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 7674728328156437577760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 837761896379007016) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793849485) (lf 981884782378696758) (lf 121509793849485) (lf 121509793849485)) (node (lf 16108036264) (lf 1103472078725873686) (lf 16108036264) (lf 16108036264))) (node (node (lf 86321931657349) (lf 756688308335345688) (lf 86321931657349) (lf 86321931657349)) (node (lf 131953275011240) (lf 8855256905078282829868) (lf 131953275011240) (lf 131953275011240)) (node (lf 9003002018649834406036) (lf 963875880085143616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 1103490773108179006) (lf 2023543) (lf 2023543))) (node (node (lf 10404368996933625331722) (lf 7896161310237346398232) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 104466155454634) (lf 1080958476622889004) (lf 104466155454634) (lf 104466155454634)) (node (lf 121510733373595) (lf 963882478497087564) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 5534689831825006821388) (lf 3277079) (lf 3277079))) (node (node (lf 15235063971) (lf 7527136358968959959068) (lf 15235063971) (lf 15235063971)) (node (lf 954875284410613892) (lf 1144031961552699444) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859747) (lf 1080987063388242016) (lf 1859747) (lf 1859747)) (node (lf 3342667) (lf 8191327236412815376420) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3162463) (lf 8560262132181328658494) (lf 155659)) (node (lf 95119098552483) (lf 1008892086491807772) (lf 95119098552483) (lf 95119098552483)) (node (lf 48933166964805) (lf 1144046255204073524) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777095) (lf 1103466580228128776) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112710479093893) (lf 6711312395) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234467) (lf 7822338313941447966760) (lf 11611234467) (lf 11611234467)) (node (lf 44535523156041) (lf 102261292859450) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584177088541540430) (lf 1103478676466827296) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 14429659287) (lf 954846689523826712) (lf 14429659287) (lf 14429659287)) (node (lf 3691307031) (lf 9371810775139363586092) (lf 3691307031) (lf 3691307031)) (node (lf 8191327264458147414166) (lf 9372026958916594040896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1999068) (lf 1103503968455868496) (lf 1999068) (lf 1999068))) (node (node (lf 88521223348365) (lf 1080947480969642008) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117047) (lf 1080966172666970164) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701911) (lf 963886876543598676) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 7231799298206673846292) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3424615) (lf 8560289158177139441734) (lf 1409359877)) (node (lf 127004935774371) (lf 8855211866882985787432) (lf 127004935774371) (lf 127004935774371)) (node (lf 48933703852041) (lf 8486367065097252634678) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 1103464381473275916) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 116556286296075) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 92367030616104) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16107962577) (lf 1144016568390189114) (lf 16107962577) (lf 16107962577)) (node (lf 62129454063665) (lf 1103496268921569316) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143619751945) (lf 8855256894083166552088) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691421721) (lf 7896161321232462676012) (lf 3691421721) (lf 3691421721)) (node (lf 53332287332425) (lf 981902372551442504) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 7969669054559328321544) (lf 3252619) (lf 3252619))) (node (node (lf 999903581619568790) (lf 6715389547731715719196) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 106115624206496) (lf 123151745351732) (lf 106115624206496) (lf 106115624206496)) (node (lf 17114587351) (lf 8855419057754612645974) (lf 17114587351) (lf 17114587351)) (node (lf 3227961) (lf 7674728322658879438870) (lf 3227961) (lf 3227961)))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (node (lf 2751782921) (lf 1144006672784982056) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 954863183272247350) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 1103466581033435156) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7748434236364146507923) (lf 702645111464624152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 1080958476085526572) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972369477) (lf 8855355995265201438784) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023669) (lf 1103500667370799146) (lf 2023669) (lf 2023669))) (node (node (lf 119307280490633) (lf 954846689523990552) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120705049) (lf 9371927868729675431980) (lf 8120705049) (lf 8120705049)) (node (lf 1008925627905638552) (lf 8053882952) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3162383) (lf 7969849198544423469064) (lf 3162383) (lf 3162383))) (node (node (lf 106113677893785) (lf 1035913683047710748) (lf 106113677893785) (lf 106113677893785)) (node (lf 46734412161093) (lf 981901273039798324) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 8486511200076538052698) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195205) (lf 7231871364596804927524) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10201669764) (lf 3408255) (lf 10201669764) (lf 10201669764)) (node (lf 128104984289447) (lf 7822284270745919422504) (lf 128104984289447) (lf 128104984289447)) (node (lf 990906280989769924) (lf 9371954895824997842998) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15973761226) (lf 1103486372377247766) (lf 15973761226) (lf 15973761226))) (node (node (lf 702645114753925252) (lf 7084324427007554584600) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3691421747) (lf 837764093523214380) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 9371909865326282195008) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 1103492972534120516) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 8855392002071987912728) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 864791188308672564) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253801626) (lf 8486511192379956658252) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195163) (lf 6124985642184786214924) (lf 3195163) (lf 3195163))) (node (node (lf 12013887651) (lf 864776898415689756) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 1080983764853276724) (lf 56630151028807) (lf 56630151028807)) (node (lf 55531981545509) (lf 9371981940512506298464) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375445) (lf 7305793449980110340134) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 8560181070686570725444) (lf 548883)) (node (lf 92370051022980) (lf 1144000075715608604) (lf 92370051022980) (lf 92370051022980)) (node (lf 57729796874311) (lf 8264979114614571089974) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526599) (lf 1103475376321282056) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112160656171140) (lf 100062269456395) (lf 112160656171140) (lf 112160656171140)) (node (lf 1417261) (lf 7896161319033439420456) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 8855355991966666555450) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 1103492970118201376) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429905047) (lf 83569595023384) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 981879282807144492) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 981896874993221704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563640414) (lf 1103509466550960216) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 990878240020267148) (lf 9371981900930087698456) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325179) (lf 954868679756480564) (lf 17114325179) (lf 17114325179)) (node (lf 12913153249393756520526) (lf 1008922871475208276) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178801) (lf 7969786154746709934100) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 126455112851618) (lf 837761893560385576) (lf 126455112851618) (lf 126455112851618)) (node (lf 99135754527523827993837576) (lf 918834384642572342) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273498665) (lf 1103473177566429196) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288604689) (lf 8053882887) (lf 3288604689) (lf 3288604689)) (node (lf 96768634421388) (lf 1144006672785539112) (lf 96768634421388) (lf 96768634421388)) (node (lf 5704933443) (lf 1008911876090298432) (lf 5704933443) (lf 5704933443)) (node (lf 132506789224625) (lf 1103512761596231716) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797321) (lf 864774696171208728) (lf 2214797321) (lf 2214797321)) (node (lf 8120705079) (lf 954857687056285740) (lf 8120705079) (lf 8120705079)) (node (lf 48933972287513) (lf 117655797940296) (lf 48933972287513) (lf 48933972287513)) (node (lf 3350935) (lf 7969714090555602108424) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 8264916049926136627228) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 8053653556) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 8486511197877514797142) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 8560289131788860375062) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 7822239234749645635624) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167996997) (lf 8265105215404137693238) (lf 5167996997) (lf 5167996997)) (node (lf 108807456308923179341512744) (lf 1103489670777962516) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46731190542357) (lf 6715371531134182948888) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645491191824) (lf 7084369473998944649260) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522516036) (lf 8043735284817523802176) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023651) (lf 1103490772168654896) (lf 2023651) (lf 2023651))) (node (node (lf 972865490711134356) (lf 1035911484024619032) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1531963) (lf 9371954890327439704108) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 131949449314376) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 8560172030501967134728) (lf 3293455) (lf 3293455))) (node (node (lf 1008911880453062808) (lf 819740898920677404) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 97926681079912863791333380) (lf 116556286296116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013430876934635680) (lf 119854821310554) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260743) (lf 7231979450987862016036) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 128104447385737) (lf 8486367057400671240232) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280989720716) (lf 1144014369366769718) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 925797) (lf 1103496267982045206) (lf 925797) (lf 925797))) (node (node (lf 954848893111279748) (lf 8043555118842196099096) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12282388643) (lf 837764096744439852) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1008911876358930496) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 1103509465208782916) (lf 7986798679) (lf 7986798679))) (node (node (lf 981886983818403986) (lf 963853889852588056) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 69823350956087) (lf 963870381587218484) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853205) (lf 1080976068271964236) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 7231790286609372577804) (lf 3490077) (lf 3490077))) (node (node (lf 29140078338083) (lf 1080949679992668188) (lf 29140078338083) (lf 29140078338083)) (node (lf 98530627489893313900199942) (lf 1035951066443415604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134550210374361710628) (lf 1080990361923141732) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3490133) (lf 7969885243834116915238) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 8191327254005001420868) (lf 1335429)) (node (lf 56628003282983) (lf 774711498374479912) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259986953) (lf 9371783759039157452854) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143297191) (lf 1103490769484300296) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 918839882200645643) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 963862687287787560) (lf 3020251173) (lf 3020251173)) (node (lf 101553901283135817486237712) (lf 9371909862027747311674) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139654084813030) (lf 1103509462792863776) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 13745439023113) (lf 1143997876691959832) (lf 13745439023113) (lf 13745439023113)) (node (lf 855784546461073558) (lf 94566053642284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426882133) (lf 1080976068271767624) (lf 66526426882133) (lf 66526426882133)) (node (lf 140203773386943) (lf 1103512766159634536) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1564833) (lf 756690502795198492) (lf 1564833) (lf 1564833)) (node (lf 4362592289) (lf 105559827677236) (lf 4362592289) (lf 4362592289)) (node (lf 140202833862875) (lf 1080980466318475348) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309873) (lf 8191327227616722354196) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 954855485616848936) (lf 1384489) (lf 1384489)) (node (lf 99739700883462732043010058) (lf 1080963973643829302) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500754985) (lf 1103490769752735756) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1543675923) (lf 6198808653873847435288) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 94562832252972) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 105561169920064) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367650955440) (lf 1103490771497566246) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88520954929301) (lf 8043645190834743672856) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362510377) (lf 963864884968865836) (lf 4362510377) (lf 4362510377)) (node (lf 66526963769369) (lf 119854821228616) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 7231871349203642138632) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516176400) (lf 774704905868115996) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 14161584323) (lf 981896874993221684) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 117655798054998) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162431) (lf 8191327230915257237530) (lf 3162431) (lf 3162431)))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670217) (lf 8855256902879259574312) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082885) (lf 963870383869182006) (lf 114912724082885) (lf 114912724082885)) (node (lf 16108036326) (lf 1103509461987557396) (lf 16108036326) (lf 16108036326))) (node (node (lf 83417800140907063963435012) (lf 7822176175558769311768) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833321) (lf 7896026213243641315372) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531272257522401300) (lf 954868682172563520) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859763) (lf 1103503966308384816) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 8265060162915189489688) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629402) (lf 1144008871808630828) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 8855392030659290234956) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 7969930263337716285448) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 819740902141902876) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366530) (lf 117654455762996) (lf 116561924366530) (lf 116561924366530)) (node (lf 1892579) (lf 1080983765390327898) (lf 1892579) (lf 1892579)) (node (lf 3424585) (lf 8191237164420267802660) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1155085) (lf 774704900767711239) (lf 1155085) (lf 1155085)) (node (lf 8560081976655523119240) (lf 954855485617012776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7449747535) (lf 9372026953419035902006) (lf 7449747535) (lf 7449747535)) (node (lf 827437) (lf 1103472078994309146) (lf 827437) (lf 827437))) (node (node (lf 10256632912558071889926) (lf 8855211858086892765208) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 837769598262853778) (lf 7822284272944942678060) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215052822) (lf 9371954901322555981888) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783959) (lf 1103500669249847366) (lf 17114783959) (lf 17114783959))) (node (node (lf 15944730714125) (lf 8265123213309972791320) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893935570990) (lf 1035927976698888244) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15101305037) (lf 9371981929517390020684) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 7969660049559096819724) (lf 3244321) (lf 3244321))) (node (node (lf 55528357437477) (lf 918820093944234012) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 126450683117620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 1144046255204073572) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424599) (lf 7674728336952530599984) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 7305793463174249873470) (lf 155653)) (node (lf 88253503491431971867082756) (lf 963856090218020892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15436792007) (lf 126451891093556) (lf 15436792007) (lf 15436792007)) (node (lf 108203214782563847118798886) (lf 1103458883646619656) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017453136398098442) (lf 100059182432263) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 1080956277062434856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 864793389747929146) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574799) (lf 1103472079396962336) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268893331) (lf 864774695634239512) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 8486367059599694495788) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1035933475465379904) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121032793) (lf 1103500669518282826) (lf 8121032793) (lf 8121032793))) (node (node (lf 1279039888305586188) (lf 1008889887468552216) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953575611) (lf 918836583665713204) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 8265105231896812109908) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8560262104693537964044) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106663500726404) (lf 3506533) (lf 8191327255104513048646) (lf 106663500726404)) (node (lf 88859811120685952419553286) (lf 7895981175048344272936) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166948361) (lf 8043645207327418089526) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076843046387410583718) (lf 1103509461182251016) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140957193) (lf 105561169854475) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 1008898683561574440) (lf 97318390292621) (lf 97318390292621)) (node (lf 15034097868) (lf 1035930176930496570) (lf 15034097868) (lf 15034097868)) (node (lf 62129856913457) (lf 1103489671851704356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677910025) (lf 8264961083723387158552) (lf 1677910025) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 8855355984270085161004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 1080980466318344264) (lf 66526426882121) (lf 66526426882121)) (node (lf 1148553160883421374) (lf 7231799291609604079624) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1564823) (lf 756690506016423964) (lf 1564823) (lf 1564823)) (node (lf 106115624206496) (lf 112155286896692) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202699612375) (lf 1144030862041350228) (lf 140202699612375) (lf 140202699612375)) (node (lf 3506485) (lf 7231862349700968775702) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 3288670247) (lf 1035920280117477416) (lf 3288670247) (lf 3288670247)) (node (lf 14698520779) (lf 918834387595395126) (lf 14698520779) (lf 14698520779)) (node (lf 66527500738633) (lf 1103509461450686476) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013707411) (lf 7822122132363240767512) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 1008900880973856812) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 8265060184905422045248) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 1103489672254357546) (lf 811091) (lf 811091))) (node (node (lf 119307280507017) (lf 864774699392434200) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120606745) (lf 981879283478380588) (lf 8120606745) (lf 8120606745)) (node (lf 123709622509721) (lf 1144037459110920264) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195149) (lf 7674638242969750470664) (lf 3195149) (lf 3195149))) (node (node (lf 12953329817) (lf 981870486713958428) (lf 12953329817) (lf 12953329817)) (node (lf 14161633475) (lf 112158239719476) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 9372026971011221946454) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506497) (lf 7674737335355692335136) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605869320014209030) (lf 3416479) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92919941079177) (lf 837761897721184296) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 1008906378800791606) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040878251) (lf 1103473178237517846) (lf 16040878251) (lf 16040878251))) (node (node (lf 117108525703317) (lf 9371702677753190219800) (lf 117108525703317) (lf 117108525703317)) (node (lf 131954281685164) (lf 819749698234925100) (lf 131954281685164) (lf 131954281685164)) (node (lf 9002984002601856041108) (lf 8486466149786613104704) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523817079) (lf 1103496270666399806) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550643867) (lf 8043735262827291246616) (lf 12550643867) (lf 12550643867)) (node (lf 104466155454618) (lf 9372026947921477763116) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245001371) (lf 981896875664425036) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 5682263784414951669772) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 7896071240443822080028) (lf 11476983971) (lf 11476983971)) (node (lf 116561924366468) (lf 1008926169741606964) (lf 116561924366468) (lf 116561924366468)) (node (lf 7047258211) (lf 123153356193888) (lf 7047258211) (lf 7047258211)) (node (lf 3178833) (lf 8560262117887677497380) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 8560289153779092930622) (lf 286731)) (node (lf 95119098552453) (lf 1035913683048103964) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259987013) (lf 139646433427508) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 1103469878763061256) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552835717) (lf 8053489675) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550774955) (lf 918826689671823400) (lf 12550774955) (lf 12550774955)) (node (lf 53331750412361) (lf 102262635036730) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143398363182) (lf 1103486373048336416) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 118209782161559) (lf 963853888912785432) (lf 118209782161559) (lf 118209782161559)) (node (lf 7986405399) (lf 918828887084433452) (lf 7986405399) (lf 7986405399)) (node (lf 9076798002144061571222) (lf 1144019866925072448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 1103509466014089296) (lf 2089087) (lf 2089087))) (node (node (lf 720662262378037388) (lf 83570937593880) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114341567) (lf 102262634922036) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701903) (lf 8265123246295321624660) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 7969687075554907602964) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 8191327260602071187536) (lf 2483101701)) (node (lf 127005875314855) (lf 774711502937882664) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 8855301946572114755638) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243941) (lf 1103466580496564236) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731785) (lf 117655797940235) (lf 2214731785) (lf 2214731785)) (node (lf 96768634470564) (lf 1144006672785375272) (lf 96768634470564) (lf 96768634470564)) (node (lf 1728595) (lf 918839882200711232) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 1103500666968145956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214797333) (lf 819738703118647320) (lf 2214797333) (lf 2214797333)) (node (lf 8120623157) (lf 8265096202707324796972) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769429) (lf 1008923970718318664) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260675) (lf 7231844327605877866504) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 6862963500321660567580) (lf 1318945) (lf 1318945)) (node (lf 12953452704) (lf 6711476276) (lf 12953452704) (lf 12953452704)) (node (lf 1144037465621479638) (lf 981902374564741206) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277113) (lf 7969876227838769135638) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221798021) (lf 3473779) (lf 13221798021) (lf 13221798021)) (node (lf 7046766631) (lf 7084369471799921393704) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 8855392018564662329398) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 1103469879568367636) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1220629) (lf 702645112806801432) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 94566053478444) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972369429) (lf 918839885153534016) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007267) (lf 1103509463463952426) (lf 2007267) (lf 2007267))) (node (node (lf 119307817394313) (lf 963853888912949272) (lf 119307817394313) (lf 119307817394313)) (node (lf 8120508441) (lf 1008900881242652716) (lf 8120508441) (lf 8120508441)) (node (lf 119311374647448) (lf 139646433263688) (lf 119311374647448) (lf 119311374647448)) (node (lf 3211535) (lf 7305793433487435923464) (lf 3211535) (lf 3211535))) (node (node (lf 123705863938201) (lf 1080949679992504348) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530505183301) (lf 1008922871206674484) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714764448) (lf 8855446081551400173658) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162439) (lf 8560036937906308562980) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11275411588) (lf 3441023) (lf 11275411588) (lf 11275411588)) (node (lf 128104447402121) (lf 7896071247040891846696) (lf 128104447402121) (lf 128104447402121)) (node (lf 936861435992506508) (lf 1035927976699265078) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15973761194) (lf 1103489670912180246) (lf 15973761194) (lf 15973761194))) (node (node (lf 954848893111279762) (lf 774702703623634968) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3959857203) (lf 8264979109117012951084) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 981890278594658368) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 1103496271069052996) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073885339) (lf 954846691940007960) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 100060390408244) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 8855446073854818779212) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375389) (lf 6272559594774731063308) (lf 3375389) (lf 3375389))) (node (node (lf 15235113123) (lf 9371810766343270563868) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 119854821228596) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258181) (lf 1080987063925211232) (lf 7047258181) (lf 7047258181)) (node (lf 3391829) (lf 7674728331454972461094) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 8781541999571487998020) (lf 548899)) (node (lf 94569074278532) (lf 1035913684256079900) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 837769592960401462) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 1103478674856214536) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112161729912964) (lf 100063611633675) (lf 112161729912964) (lf 112161729912964)) (node (lf 26941055131685) (lf 954855486690852904) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 918836586618650682) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 1103496268653133856) (lf 17114734831) (lf 17114734831))) (node (node (lf 963870386017198226) (lf 1035911484024455192) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015642742935) (lf 1008900880974020652) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1008918473160097864) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640382) (lf 1103512765085892696) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 990879889489035404) (lf 1080947481506611224) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17114325175) (lf 963875879145439284) (lf 17114325175) (lf 17114325175)) (node (lf 12913288357932669026382) (lf 8486511196778003169364) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3211569) (lf 7969876226739257507860) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981128999074) (lf 864783491727261736) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485877768) (lf 954863182198407222) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642343) (lf 1103475376589717516) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436088337) (lf 8053882891) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 819749693805723692) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 105559827742784) (lf 5704933395) (lf 5704933395)) (node (lf 132507124957392) (lf 1103478676869480486) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 48930482233353) (lf 7527136356769936703512) (lf 48930482233353) (lf 48930482233353)) (node (lf 3691323417) (lf 9371900847131911159852) (lf 3691323417) (lf 3691323417)) (node (lf 66526426865689) (lf 1144031961552699464) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 7231862342004387381256) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293657) (lf 774704904525938716) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033746499) (lf 139646433034292) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 8855446079352376918102) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 7231862351899992031258) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 2751766537) (lf 7896026211044618059816) (lf 2751766537) (lf 2751766537)) (node (lf 42336231399437) (lf 963870382527004726) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751456828358694338600) (lf 1103490770289606676) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46732801155093) (lf 6862945483724127797272) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494649641645491159056) (lf 819749695013699628) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1531272257522515988) (lf 8265096213702441074752) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023635) (lf 1103492971191943216) (lf 2023635) (lf 2023635))) (node (node (lf 972861642219094152) (lf 1080947480969412632) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576115739) (lf 1035922479141126188) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 139646433427528) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7674737322161552801800) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 7896026204447548293148) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 1144030862041055284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 1144034160576069722) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 8560145024297365651492) (lf 3293511) (lf 3293511)))) (node (node (node (lf 221195) (lf 864774695634010119) (lf 221195) (lf 221195)) (node (lf 128104984289417) (lf 864783495485456424) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465227) (lf 1035927977907241014) (lf 5436465227) (lf 5436465227)) (node (lf 925773) (lf 1103500666028621846) (lf 925773) (lf 925773))) (node (node (lf 1237015) (lf 8264916047727113371672) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 9371783753541599313964) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 8486511185782886891584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 1103512763743715396) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 8855401009271242670104) (lf 1286173) (lf 1286173)) (node (lf 34638576148527) (lf 981884780365135924) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853197) (lf 112158239916108) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 7305577262904345001996) (lf 3522845) (lf 3522845))) (node (node (lf 55528357404707) (lf 85769960620060) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217785703672605851654) (lf 1080987063388209204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 126451891093604) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 8191327237512327004198) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 8560262135479863541828) (lf 1597573)) (node (lf 56628540203047) (lf 6715389554328785485864) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852101) (lf 864791188845625398) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805189808295) (lf 1103492968507588616) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 105559827677191) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 9371909852132142661672) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 1008908579166224442) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1974385) (lf 1103473179177041956) (lf 1974385) (lf 1974385))) (node (node (lf 1677910037) (lf 6863008534118911098904) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974220161190) (lf 1144008871808401452) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106603545) (lf 112158239719496) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204243271902) (lf 5460866824533992112136) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1826977) (lf 6715371533333206204444) (lf 1826977) (lf 1826977)) (node (lf 35738356162593) (lf 1035933474257109044) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 116556286427220) (lf 15101321435) (lf 15101321435)) (node (lf 3375413) (lf 8560262109091584475156) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3260783) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 963862685005807656) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175202411205714526218) (lf 100063611781174) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731273269289) (lf 1103492968776024076) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1812111379) (lf 6346382606463792283672) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 918828887084269612) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1144019866924679232) (lf 14295916739) (lf 14295916739)) (node (lf 132506722107568) (lf 1103496269055787046) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 84122774184073) (lf 8265006119719660945432) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362510361) (lf 8855401020266358947884) (lf 4362510361) (lf 4362510361)) (node (lf 66526426767385) (lf 1144034160575987784) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260681) (lf 7305658325498614562824) (lf 3260681) (lf 3260681))) (node (node (lf 87046201075363972785569808) (lf 819740897712701468) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15235326147) (lf 1008918473160097844) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457250336) (lf 1144031961552814166) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244351) (lf 8560289133987883630618) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79790579942186610048679940) (lf 3506553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046832169) (lf 819747499211669544) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301387) (lf 9371909859828724056118) (lf 121510062301387) (lf 121510062301387)) (node (lf 131957033582760) (lf 1103512760522489876) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 86321931657363) (lf 7895963151853741735960) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607917) (lf 8043600165833586163756) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 9371900858127027437632) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 1103509463866605616) (lf 1728691) (lf 1728691))) (node (node (lf 32437539397651) (lf 918817893578801176) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414164371814563866) (lf 8855473077860397006892) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 954875279242330188) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 8560226073697495678984) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 9371765730346996776988) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 1035945568885194804) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007363) (lf 9372026973210245202010) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 7674737337554715590692) (lf 3457353) (lf 3457353)))) (node (node (node (lf 42334217805837) (lf 774704900767711243) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044928033423917192) (lf 963862685005971496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214727) (lf 1144014369366933558) (lf 5302214727) (lf 5302214727)) (node (lf 630829) (lf 1103475377529241626) (lf 630829) (lf 630829))) (node (node (lf 10256777027746147745798) (lf 774702706844860440) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3557187621) (lf 7896071249239915102252) (lf 3557187621) (lf 3557187621)) (node (lf 119311441748167) (lf 1035933474257403968) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783927) (lf 1103503967784779846) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888187405) (lf 981868288362102808) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732696719620923932726) (lf 1080963973643681844) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 15101304989) (lf 1080976068808933452) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 8191020978444014092300) (lf 3277089) (lf 3277089))) (node (node (lf 55528894308389) (lf 8043735265026314502172) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 131948912345140) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808365639) (lf 139646433427556) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490135) (lf 7969876242132420296752) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 7969876249829001691198) (lf 286725)) (node (lf 88255274378863047984037892) (lf 981870487385358364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126458200121538) (lf 1144040757645852724) (lf 126458200121538) (lf 126458200121538)) (node (lf 108203214755541699262988326) (lf 1103463281693196296) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000834017453136196747268) (lf 100059182432267) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10994466657705893576714) (lf 92367030386728) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 864793391090106426) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291535) (lf 1103473178908606496) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 100615582834835) (lf 83567715975192) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309031) (lf 8855301941074556616748) (lf 4228309031) (lf 4228309031)) (node (lf 122609976533143) (lf 9371981922920320254016) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264484952) (lf 1103509465611436106) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 88521223397517) (lf 9371954879332323426328) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117051) (lf 1008908577555300404) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690034775) (lf 963886875201421396) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 8560289126291302236172) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3359079) (lf 8560262136579375169606) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 8043555127638289121320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 8265006136212335362102) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1103512759717183496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731789) (lf 112158239719431) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 1035920280117870632) (lf 95119232770189) (lf 95119232770189)) (node (lf 16107839692) (lf 9371981919621785370682) (lf 16107839692) (lf 16107839692)) (node (lf 62129856716849) (lf 1103490771363348516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48929945346057) (lf 819738701776470040) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362526773) (lf 918828890037256236) (lf 4362526773) (lf 4362526773)) (node (lf 48934106505241) (lf 116556286296136) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 7305586267904576503816) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 756690507358601244) (lf 1826967) (lf 1826967)) (node (lf 12953567408) (lf 116553870278708) (lf 12953567408) (lf 12953567408)) (node (lf 14967070935) (lf 981902373222563926) (lf 14967070935) (lf 14967070935)) (node (lf 3522869) (lf 7231916392896497319958) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 1080956277062271016) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698504387) (lf 7896161326730020814902) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738601) (lf 1103512759985618956) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161191059) (lf 7895909108658213191704) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 94564711301164) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 918839883811356736) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 1103490771766001706) (lf 679987) (lf 679987))) (node (node (lf 88520954912905) (lf 9371810764144247308312) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362412057) (lf 8855419034664868462636) (lf 4362412057) (lf 4362412057)) (node (lf 123709622493337) (lf 126450683117640) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244301) (lf 7231979435594699227144) (lf 3244301) (lf 3244301))) (node (node (lf 15100813465) (lf 1008892084880834588) (lf 15100813465) (lf 15100813465)) (node (lf 8338874188302428700867) (lf 1144026463994478644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 1144031961552978006) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522881) (lf 8560262115688654241824) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92919001325701) (lf 3359103) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402149) (lf 864783492264230952) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301325) (lf 8855446061760190873654) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040681643) (lf 1103475377260806166) (lf 16040681643) (lf 16040681643))) (node (node (lf 117108257235077) (lf 774702702281457688) (lf 117108257235077) (lf 117108257235077)) (node (lf 131954281685160) (lf 9371765739143089799212) (lf 131954281685160) (lf 131954281685160)) (node (lf 9003002017000365523092) (lf 8855401031261475225664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 1103500668712976446) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698127515) (lf 8265096191712208519192) (lf 14698127515) (lf 14698127515)) (node (lf 104466155389082) (lf 1144008871808794668) (lf 104466155389082) (lf 104466155389082)) (node (lf 999920078253867210) (lf 981896877006602316) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326231) (lf 5903624713299868942348) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 864776897073512476) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 119853479051316) (lf 1630279) (lf 1630279)) (node (lf 6778806341) (lf 1144037459110953056) (lf 6778806341) (lf 6778806341)) (node (lf 3244369) (lf 8560289139485441769508) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 7674737355146901635140) (lf 548875)) (node (lf 94569275629730) (lf 1080949679992897564) (lf 94569275629730) (lf 94569275629730)) (node (lf 40136939708425) (lf 7084387493895012302902) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288167) (lf 1103472077786349576) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552966797) (lf 864791188308672523) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550758563) (lf 8855355982071061905448) (lf 12550758563) (lf 12550758563)) (node (lf 53331750395977) (lf 7822338323837052616762) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332299202606) (lf 1103489671583268896) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12282159251) (lf 981868287690702872) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 954857684640268332) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 954875276826345544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975227999) (lf 1103512764549021776) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 990879889489084564) (lf 1143997876692353048) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819325111) (lf 105557948629044) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451415) (lf 8486484175180238897236) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 7969732111551181389844) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 8560262142076933308496) (lf 4630585349)) (node (lf 127005875298467) (lf 9371720700947792756776) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745161) (lf 864791192066850870) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 1103469879031496716) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473609) (lf 119854821228555) (lf 3288473609) (lf 3288473609)) (node (lf 96768634470540) (lf 1035920281325846568) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839167571) (lf 954868679756546112) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 1103503965503078436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677893641) (lf 9371765728147973521432) (lf 1677893641) (lf 1677893641)) (node (lf 4362526761) (lf 954857685714108460) (lf 4362526761) (lf 4362526761)) (node (lf 53332287332377) (lf 117654455763016) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 7305631303900850290696) (lf 3293443) (lf 3293443))) (node (node (lf 53328528777241) (lf 7527046286976412385308) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 126450682888244) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 9371927891819419615318) (lf 1843297) (lf 1843297)) (node (lf 3309881) (lf 7674737329858134196246) (lf 3309881) (lf 3309881)))) (node (node (node (lf 7231862348606289805445) (lf 3506547) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 819747495990444072) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448843) (lf 954863184614424630) (lf 5436448843) (lf 5436448843)) (node (lf 62129453998121) (lf 1103472078591655956) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801122323) (lf 6346436649659320827928) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494649641645491191848) (lf 1144008871808237612) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 46734814781461) (lf 9371864829330008408128) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 1103486374122078256) (lf 2007251) (lf 2007251))) (node (node (lf 720660063086346376) (lf 1008889885857742872) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11511056562061215858712) (lf 8855446056262632734764) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 123159866687640) (lf 1080990361923141704) (lf 123159866687640) (lf 123159866687640)) (node (lf 3244303) (lf 7674728314962298044424) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454621) (lf 85769960456220) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042054213) (lf 116554944118836) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714698912) (lf 1008926171352268890) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211591) (lf 7231916400593078714404) (lf 3211591) (lf 3211591)))) (node (node (node (lf 92369178402948) (lf 3473791) (lf 92369178402948) (lf 92369178402948)) (node (lf 97318121808009) (lf 8265006128515753967656) (lf 97318121808009) (lf 97318121808009)) (node (lf 990906280989769868) (lf 1080963973644058678) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15973564586) (lf 1103490770423824406) (lf 15973564586) (lf 15973564586))) (node (node (lf 954846693886673028) (lf 7527046284777389129752) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959873587) (lf 837764095402262572) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 8486484164185122619456) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 1103500669115629636) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111123) (lf 8043744270026546003992) (lf 14698111123) (lf 14698111123)) (node (lf 35738356244535) (lf 918834384642424884) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 1008918474770874444) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391773) (lf 6493920523659648335884) (lf 3391773) (lf 3391773))) (node (node (lf 8338730055520019054755) (lf 1008892084880998428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 1144034160575987764) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731139018789) (lf 9372026976508780085344) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 7969876236634862157862) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 7969930296323065118788) (lf 77978150488493595035746308)) (node (lf 94569275629700) (lf 1080949680529866780) (lf 94569275629700) (lf 94569275629700)) (node (lf 57730333745223) (lf 8855274924974350483510) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941383) (lf 1103486371437723656) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 139275) (lf 102262634921995) (lf 139275) (lf 139275)) (node (lf 3288703019) (lf 954855488033030184) (lf 3288703019) (lf 3288703019)) (node (lf 53331750363153) (lf 954865383637680186) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735783) (lf 1103500666699710496) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1253401) (lf 1080947480969248792) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 94564711465004) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 112156897542216) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563509310) (lf 1103509466953613406) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1319067) (lf 1143997876692516888) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 981890277923356724) (lf 1581121) (lf 1581121)) (node (lf 12913288357932668993614) (lf 1008922872817385556) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3244337) (lf 7674755343157132083220) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 126456052383911) (lf 92363808997416) (lf 126456052383911) (lf 126456052383911)) (node (lf 99135754527527676485861384) (lf 1008906378532159542) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454243913) (lf 1103486371706159116) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5436219409) (lf 131949449314315) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 837764092583641132) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1035933474257174592) (lf 6107619411) (lf 6107619411)) (node (lf 132507124957360) (lf 1103486373450989606) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5972959257) (lf 7822284261949826400280) (lf 5972959257) (lf 5972959257)) (node (lf 8120623145) (lf 8043744281021662281772) (lf 8120623145) (lf 8120623145)) (node (lf 66526963769417) (lf 1008926169741606984) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 7305649318299359805448) (lf 3178761) (lf 3178761))) (node (node (lf 10625612834976674545680) (lf 8486276978811053899804) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 13356277955) (lf 954875276826345524) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 1008923972329013334) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506491) (lf 8560145018799807512602) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 7046766629) (lf 8264961092519480180776) (lf 7046766629) (lf 7046766629)) (node (lf 5436448837) (lf 8486466144289054965814) (lf 5436448837) (lf 5436448837)) (node (lf 108807751488355205487591464) (lf 1103496267847827476) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 46732801187861) (lf 7084306412609045069848) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645356941328) (lf 7527091331768779194412) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 12544182333624451366932) (lf 954868680830386240) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023603) (lf 1103496269726875696) (lf 2023603) (lf 2023603))) (node (node (lf 972865490711134344) (lf 83570937364504) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638576050203) (lf 1080958476085919788) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 954875277900152908) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 7969885227341442498568) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 819740900799725596) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 981902372551442484) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 1035947769116541018) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 7305793448880598712356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 352267) (lf 864774695634010123) (lf 352267) (lf 352267)) (node (lf 792726454291169416) (lf 9371810772940340330536) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465223) (lf 9371981917422762115126) (lf 5436465223) (lf 5436465223)) (node (lf 925741) (lf 1103509462121775126) (lf 925741) (lf 925741))) (node (node (lf 47832447000599) (lf 774702705502683160) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824099) (lf 864785691287486508) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 8855446067257749012544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1103492972668338246) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236565) (lf 963853891194765336) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705591) (lf 1008906378532012084) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853149) (lf 1144026463994675276) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 7453151215494289850380) (lf 3178785) (lf 3178785))) (node (node (lf 55528894275619) (lf 918820092602056732) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821732469624815622) (lf 123153356161076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616135) (lf 1144040757645852772) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359063) (lf 8560262118987189125158) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 8781623064364780814404) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 7084324435803647606824) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 7527136373262611120182) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394310) (lf 1103496267042521096) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647179) (lf 105559827677195) (lf 647179) (lf 647179)) (node (lf 3288703013) (lf 981877084455125032) (lf 3288703013) (lf 3288703013)) (node (lf 101553901350691461298454544) (lf 1080966172667314234) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211049) (lf 1103475378200330276) (lf 7584211049) (lf 7584211049))) (node (node (lf 18143619768329) (lf 7084369463003828371480) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 7822338316140471222316) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348809) (lf 963886874261880904) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204243271870) (lf 5534689829625983565832) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1269911) (lf 7084306414808068325404) (lf 1269911) (lf 1269911)) (node (lf 4362477601) (lf 1080969471201902644) (lf 4362477601) (lf 4362477601)) (node (lf 140202833862871) (lf 1144030862041186388) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391797) (lf 8560289130689348747284) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 2751782949) (lf 981877083783725096) (lf 2751782949) (lf 2751782949)) (node (lf 12175256455500754599946) (lf 8265060179407863906358) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642341) (lf 1103496267310956556) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812127763) (lf 702645108243398680) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 954857684640104492) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 7822338327135587500096) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 1103500667102363686) (lf 974947) (lf 974947))) (node (node (lf 119307280507029) (lf 864774698050256920) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120705077) (lf 963864886311043116) (lf 8120705077) (lf 8120705077)) (node (lf 103972048137830297584074776) (lf 123152013983816) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293449) (lf 7674593206973476683784) (lf 3293449) (lf 3293449))) (node (node (lf 10805813401) (lf 864776894657495068) (lf 10805813401) (lf 10805813401)) (node (lf 13624729795) (lf 112156897542196) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 1035945570093285462) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277119) (lf 8560027928508030550048) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79791760533807327459983364) (lf 3539321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 9371765736944066543656) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082829) (lf 981884781036519478) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638249640) (lf 1103466581167652886) (lf 15638249640) (lf 15638249640))) (node (node (lf 117108257235091) (lf 756688306993168408) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607913) (lf 8264961094718503436332) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311307415701) (lf 8043744292016778559552) (lf 119311307415701) (lf 119311307415701)) (node (lf 1108019663920054450) (lf 1103512762401538096) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 50031738724379) (lf 8855355973274968883224) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 1035922480349102124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 8265105227498765598796) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 8191327221019652587528) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 7527109337371195686940) (lf 11476967587) (lf 11476967587)) (node (lf 112163408068740) (lf 1080981565829988404) (lf 112163408068740) (lf 112163408068740)) (node (lf 15504007331) (lf 1144034160576233562) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 8560181053094384680996) (lf 3195211) (lf 3195211)))) (node (node (node (lf 80999653353768227677749252) (lf 85769960259595) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044931881915957384) (lf 1008898681950765096) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989323) (lf 7527136375461634375738) (lf 6375989323) (lf 6375989323)) (node (lf 1639371843725525036) (lf 1103489671180615706) (lf 1639371843725525036) (lf 1639371843725525036))) (node (node (lf 84023517546404981246148614) (lf 9371720692151699734552) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3557187605) (lf 8043645201829859950636) (lf 3557187605) (lf 3557187605)) (node (lf 122610110881991) (lf 1080969471202197568) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 1103509465343000646) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279039888305635348) (lf 981868289704280088) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732696719620923899950) (lf 100063611633716) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 14832804045) (lf 9372026965513663807564) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 8559955859918876213260) (lf 3195173) (lf 3195173))) (node (node (lf 29140078338053) (lf 954848889621086236) (lf 29140078338053) (lf 29140078338053)) (node (lf 14362927298) (lf 8053882932) (lf 14362927298) (lf 14362927298)) (node (lf 61029808365607) (lf 1080990362460094566) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342681) (lf 7674737344151785357360) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 7969885257028256448574) (lf 548869)) (node (lf 88255274414891845003001860) (lf 981870488727535644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 131949449314356) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118569510) (lf 1103464381204840456) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 95118293049477) (lf 105557411659787) (lf 95118293049477) (lf 95118293049477)) (node (lf 102815948431523) (lf 1144006672785145896) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 918836583665827898) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 1103475377931894816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12282175639) (lf 918817891967991832) (lf 12282175639) (lf 12282175639)) (node (lf 4228309015) (lf 864785694508711980) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571270) (lf 1080969471739166784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007261) (lf 1103500669920936016) (lf 2007261) (lf 2007261))) (node (node (lf 86322065875085) (lf 1035911484024848408) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575607) (lf 102261292744756) (lf 12953575607) (lf 12953575607)) (node (lf 69825498701915) (lf 8855401042256591503444) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 5903633724897170210836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3408231) (lf 8781623065464292442182) (lf 872488965)) (node (lf 100616656707747) (lf 774711501595705384) (lf 100616656707747) (lf 100616656707747)) (node (lf 57730333810761) (lf 864791190724673590) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870067985174806694) (lf 1103463281961631756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 112158239719435) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 1080956277062664232) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430988) (lf 1080966173204283450) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584161873) (lf 1103492970386636836) (lf 7584161873) (lf 7584161873))) (node (node (lf 5972893719) (lf 8486322012608304431128) (lf 5972893719) (lf 5972893719)) (node (lf 3691421737) (lf 9371864818334892130348) (lf 3691421737) (lf 3691421737)) (node (lf 66526426882073) (lf 1144030862041055304) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 7674521149379438624776) (lf 3195139) (lf 3195139))) (node (node (lf 1827007) (lf 774704901304713244) (lf 1827007) (lf 1827007)) (node (lf 12953567392) (lf 117653516124212) (lf 12953567392) (lf 12953567392)) (node (lf 17114587355) (lf 8486484176279750525014) (lf 17114587355) (lf 17114587355)) (node (lf 3178809) (lf 7305793441184017317910) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 92367030222888) (lf 57727649128487) (lf 57727649128487)) (node (lf 119860459299010) (lf 8265096208204882935862) (lf 119860459299010) (lf 119860459299010)) (node (lf 57731139051561) (lf 1103464382010146836) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 12013756563) (lf 8043483061248158040088) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 1035922479140732972) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 8486421113790339317824) (lf 14698569875) (lf 14698569875)) (node (lf 1666396739890462770) (lf 1103496269324222506) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 119307817394325) (lf 918817891968155672) (lf 119307817394325) (lf 119307817394325)) (node (lf 8120705065) (lf 981879284820557868) (lf 8120705065) (lf 8120705065)) (node (lf 123159866687700) (lf 131948912345160) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326221) (lf 7305766411889671651336) (lf 3326221) (lf 3326221))) (node (node (lf 15101075617) (lf 85768618278940) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 963886874261880884) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1008926170010091610) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 8560289137286418513952) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92369178402948) (lf 3383707) (lf 92369178402948) (lf 92369178402948)) (node (lf 97318121824393) (lf 7527136365566029725736) (lf 97318121824393) (lf 97318121824393)) (node (lf 121509793800333) (lf 1008906380142968886) (lf 121509793800333) (lf 121509793800333)) (node (lf 15235375275) (lf 1103478675795738646) (lf 15235375275) (lf 15235375275))) (node (node (lf 117108525670533) (lf 6862963498122637312024) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 7084387488397454164012) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 963875881427320896) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147479) (lf 1103490773510832196) (lf 8121147479) (lf 8121147479))) (node (node (lf 102814874558611) (lf 954846690597830680) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816283967642) (lf 837769590141796404) (lf 102816283967642) (lf 102816283967642)) (node (lf 999920078253867162) (lf 1008918473428697164) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162395) (lf 6051198665889813790732) (lf 3162395) (lf 3162395))) (node (node (lf 15235080355) (lf 8855301932278463594524) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 1035947767908483124) (lf 47833655337027) (lf 47833655337027)) (node (lf 6778806309) (lf 1035951067651424352) (lf 6778806309) (lf 6778806309)) (node (lf 3342673) (lf 8781695104366632828964) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 7969885260326791331908) (lf 286739)) (node (lf 774711505958748292) (lf 85769960849436) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 48933703852103) (lf 7896044233139708969014) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608413863) (lf 1103473177297993736) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 94568470126724) (lf 100060390408203) (lf 94568470126724) (lf 94568470126724)) (node (lf 102266125508770) (lf 918826691014000680) (lf 102266125508770) (lf 102266125508770)) (node (lf 62127843418185) (lf 918836585276473402) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584176538181550126) (lf 1103490771094913056) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 118209782145171) (lf 1008889885857579032) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 963864884029227052) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061472918) (lf 963882476215304264) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826438225983) (lf 1103503968992739416) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 990879889489084556) (lf 1035911485232824344) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 140200551866551) (lf 918839882200645684) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364418639) (lf 981901275053113428) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 7969759133148945661972) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 8560289168072744091736) (lf 1409392645)) (node (lf 100066833784994) (lf 819747494782468136) (lf 100066833784994) (lf 100066833784994)) (node (lf 99135754527527676485877828) (lf 9371810780636921724982) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731273498697) (lf 1103472078054785036) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957257) (lf 123153356161035) (lf 5435957257) (lf 5435957257)) (node (lf 95119165653132) (lf 1080956277599633448) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107603027) (lf 963875879145504832) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 1103509463061299236) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972893717) (lf 837753101628162072) (lf 5972893717) (lf 5972893717)) (node (lf 4362526745) (lf 8855392013067104190508) (lf 4362526745) (lf 4362526745)) (node (lf 66526426865737) (lf 1035945568885194824) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 7674566185375712411656) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777233) (lf 7895981168451274506268) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 131948912115764) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1008923970986836054) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 8191327228716233981974) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 3288670245) (lf 7527091329569755938856) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 9371900852629469298742) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500509225) (lf 1103478675661520916) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 29139004497941) (lf 756688303771942936) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494582086001678942224) (lf 6863008545114027376684) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972254741) (lf 7896161332227578953792) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 1103489672657010736) (lf 2007219) (lf 2007219))) (node (node (lf 7969714099905612644488) (lf 83569595187224) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11511308769138040963096) (lf 1008900882584829996) (lf 11511308769138040963096) (lf 11511308769138040963096)) (node (lf 123159866671256) (lf 126451891093576) (lf 123159866671256) (lf 123159866671256)) (node (lf 3260687) (lf 7969876220142187741192) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454617) (lf 7084369465202851627036) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042086981) (lf 1080980466318344244) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976446263456) (lf 1080983764853358682) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227975) (lf 8560081973902582349860) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11275534473) (lf 3506559) (lf 11275534473) (lf 11275534473)) (node (lf 128104984289445) (lf 864783494143279144) (lf 128104984289445) (lf 128104984289445)) (node (lf 990904631520952460) (lf 100063612010550) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15168258218) (lf 1103492969447112726) (lf 15168258218) (lf 15168258218))) (node (node (lf 954848892909928580) (lf 7822194189957278826520) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550856883) (lf 8855274919476792344620) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 981890279936835648) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 1103503967650562116) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698373275) (lf 8265105198911463276568) (lf 14698373275) (lf 14698373275)) (node (lf 69823350956091) (lf 954863182198259764) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305051) (lf 1035940071327170636) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 7010429357724455305228) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 85768618442780) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 123152013983796) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778560549) (lf 1144037459111116896) (lf 6778560549) (lf 6778560549)) (node (lf 3473749) (lf 7674737338654227218470) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 8560226106682844512324) (lf 1204357)) (node (lf 1368103) (lf 1144000075715772444) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 837769594302578742) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941351) (lf 1103489669972656136) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385041) (lf 918839882200645639) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 8855401018067335692328) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 963872582892437562) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718439) (lf 1103503965234642976) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143619768341) (lf 83570937200664) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 1080958476085690412) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 1035940071326974024) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310388927) (lf 1103512765488545886) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1319063) (lf 6346436651858344083484) (lf 1319063) (lf 1319063)) (node (lf 4362592305) (lf 1008911876090232884) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195735) (lf 1035944469373681748) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260721) (lf 8560226080294565445652) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 126456052375714) (lf 918826688061014056) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 100062269603894) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 1103489670241091596) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 139646433427467) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 864785690750517292) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 1080969471201968192) (lf 14430150867) (lf 14430150867)) (node (lf 132507124760752) (lf 1103489671985922086) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5972893705) (lf 7896071238244798824472) (lf 5972893705) (lf 5972893705)) (node (lf 8120623129) (lf 8265105209906579554348) (lf 8120623129) (lf 8120623129)) (node (lf 53332287234073) (lf 119853479051336) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 7674584199774221926408) (lf 3211529) (lf 3211529))) (node (node (lf 10625756950164750401552) (lf 8855211860285916020764) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624713411) (lf 963882476215304244) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 1080981565830103126) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522875) (lf 7969876230037792391194) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 819747497869492264) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 8855401025763917086774) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 1103500665894404116) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46732801122309) (lf 756688305114120216) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751766697) (lf 7822239236948668891180) (lf 106114751766697) (lf 106114751766697)) (node (lf 1531270608053633044) (lf 8855392024062220468288) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 1103500667773452336) (lf 1859795) (lf 1859795))) (node (node (lf 972865490711117960) (lf 1143997876692123672) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1414164371814629418) (lf 94566053871660) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 8486457149184428113996) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 8560181037701221892104) (lf 3195157) (lf 3195157))) (node (node (lf 2885984291) (lf 8855256896282189807644) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 1008923970718318644) (lf 117111747289221) (lf 117111747289221)) (node (lf 13060754226330580041762) (lf 9371981937213971415130) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3408201) (lf 7674728330355460833316) (lf 3408201) (lf 3408201)))) (node (node (node (lf 614411) (lf 83570936971275) (lf 614411) (lf 614411)) (node (lf 1044931881915957412) (lf 918826688061177896) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6376005711) (lf 1080963974181027894) (lf 6376005711) (lf 6376005711)) (node (lf 827469) (lf 1103469879971020826) (lf 827469) (lf 827469))) (node (node (lf 47832446984211) (lf 8486276976612030644248) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824083) (lf 7527136367765052981292) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 1008911877701107776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783975) (lf 1103496271203270726) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236557) (lf 9371909843336049639448) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705583) (lf 100062269456436) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305045) (lf 1035940072535146572) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 7674512144379207122956) (lf 3211553) (lf 3211553))) (node (node (lf 29140078370853) (lf 8855355975473992138780) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768226848774) (lf 1144037459110920244) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 131949449314404) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408215) (lf 7305793455477668479024) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 7969930297422576746566) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 7527046293573482151976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 7822284278442500816950) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394278) (lf 1103500665089097736) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647215) (lf 1080969471201902599) (lf 647215) (lf 647215)) (node (lf 3288702989) (lf 981877085797302312) (lf 3288702989) (lf 3288702989)) (node (lf 132506252353741) (lf 102262635266106) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211025) (lf 1103478676735262756) (lf 7584211025) (lf 7584211025))) (node (node (lf 2214797335) (lf 819738699897421848) (lf 2214797335) (lf 2214797335)) (node (lf 1107986125593821334) (lf 8043699245025388494892) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769431) (lf 1008922871206674504) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204243140798) (lf 5903624711100845686792) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1564827) (lf 756690504137375772) (lf 1564827) (lf 1564827)) (node (lf 1441187619047604256) (lf 105561169854516) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321431) (lf 1035944470581657684) (lf 15101321431) (lf 15101321431)) (node (lf 3424565) (lf 7231844335302459260950) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 1008898681950601256) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 918834386253217846) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454227529) (lf 1103500665357533196) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10134659219) (lf 7084252369413516525592) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 963864884029063212) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 7896125303430559924288) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 1103509463195516966) (lf 974931) (lf 974931))) (node (node (lf 88520954929289) (lf 8486367048604578218008) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557105689) (lf 9371909854331165917228) (lf 3557105689) (lf 3557105689)) (node (lf 123709622509781) (lf 1080987063388209224) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326217) (lf 7231916385199915925512) (lf 3326217) (lf 3326217))) (node (node (lf 12953329821) (lf 918820090991247388) (lf 12953329821) (lf 12953329821)) (node (lf 14161600707) (lf 1035940071326974004) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 9371981935014948159574) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309887) (lf 7305793446681575456800) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 7896044225443127574568) (lf 7046766601) (lf 7046766601)) (node (lf 112713566560397) (lf 8855419040162426601526) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957033582760) (lf 1103469879702585366) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 117108525670547) (lf 8855193843688383250456) (lf 117108525670547) (lf 117108525670547)) (node (lf 105564995944616) (lf 819749696892747820) (lf 105564995944616) (lf 105564995944616)) (node (lf 9003002018649834406084) (lf 8265105220901695832128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007253) (lf 1103489673596534846) (lf 2007253) (lf 2007253))) (node (node (lf 10404224881745549475850) (lf 918817894920978456) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105015911276699) (lf 9371981911925203976236) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439179) (lf 963882477154910284) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227927) (lf 8560262102494514708488) (lf 3227927) (lf 3227927))) (node (node (lf 12013838499) (lf 837755300651417628) (lf 12013838499) (lf 12013838499)) (node (lf 116561454579844) (lf 117655797940276) (lf 116561454579844) (lf 116561454579844)) (node (lf 1859779) (lf 1035951066443448416) (lf 1859779) (lf 1859779)) (node (lf 3293515) (lf 8560226089090658467876) (lf 3293515) (lf 3293515)))) (node (node (node (lf 81000833945388945089052676) (lf 864783491727163403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044931881915941000) (lf 92365688209448) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449731147) (lf 7896071256936496496698) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 1103490770692259866) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044238889312262) (lf 819738698689445912) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3557072917) (lf 8265006130714777223212) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881943) (lf 105561170149440) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 1103512763877933126) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305635340) (lf 9371927857734559154200) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732696719070832541742) (lf 1144014369366392884) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 14832803997) (lf 1144026463994839116) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 8781316788803793485836) (lf 3162407) (lf 3162407))) (node (node (lf 55528894341157) (lf 954848890963263516) (lf 55528894341157) (lf 55528894341157)) (node (lf 15436669122) (lf 139646433263668) (lf 15436669122) (lf 15436669122)) (node (lf 61029808136231) (lf 1144040757646000230) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 8560262124484747264048) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p40118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9e42f8766a39302e408b80f8a38f007c00b83dea1f302e487c505f807a417a57ecac1168e0cf457e51c582ba03628e1c26700d5470608280c8841f076c10751bf8be646f28ddc6b1237546f68d58230a377099c1d382e4a3730c0c8dbd1ab045d46d60cb850aa36700fc03451b18d3612a28d7c10900d11d3e01c865700d502863a780a0a35b150c03451ab803201aa8d3c0190e991d7e87d80808e9b09cc0354749809e028402787490e9a217c42787350ebe016c8d380f8a3531a9424c51a784720c0c11751a58f961cd28a7d14f037143fe87f80a0a3470aec86c51a18f9a1f7643087dca33f09248cec04f01421d2442f873500be001410a51018142440407d47cf81421d243a6885f109e1cd43e7805d000e0fc28cdc53f07b5466620f8496a32b01cc8ca5197861a1e1a8cac0bd061a1eba8c9c0270101464639c878ea31f013c20983f2a31b02843a6873900bd1d4e3a980a0a31713a41fe51898e1e0dfa8c3c045011d4616027811d01f5143e2d9850ea3071ce43f2518185260b2a8bfc7490141085610a821ea2fb0c3412482c122f7048c3c3484790c6211c36351798d620b928bbc04f047e00ac02d5175857a45ce1aa8378a2e31ce43ca516f876a0ff28b6c3a705bd45ae30c8402a2d3013c016842500b9459e1cd82d2a2cb0e641be51638b661272872c70f0d1a0df434d839505c91e1e027910f101a1e1c10e800f000a4392887c04f0e7a1d8c88750ffa1fe088a3dec83d0f79458635882e0a1d7005405090eb0e4d457e0ee82ac8fab1f043ea50fba1f602823a5c74b014143b61aa80a121da057a287c0a1093a143c3a4515da24206d28adc04f014601f402e91598e721d128abc0bd01f10a0e1aa8282a2ab12d42c28556a2a706540c9515190d21ec643187b0a29f44143bc514d807601aa3a3c7e70f821d1a8a5c2a705bd45263078402a28f066418e472f8e5e1f9a399c7330fe1451684185b8a287155c8a0c8691003218c400513fa20a1e3a42ac85710a944f60cb831c8ea31d4405047eb90c61faa838c2eb06b11e2e3c59071059544ee115831aa27307341d45137893e1ada89ac03b00d144ce37685890e2944c624290f6a25f067418e512d85da0dd41ac512b88c6024a432c86710ca42c2894c13f00d9449e42f878aa0ef00f483b512583b217fc1125123909e1e0a890c7790e73213c39c47af80a2028488081008f27219c3d7478d8f1a1e4c167474390c21d0a86fd0d5059d207636390df1039447e430878ca1ff43fc3c1511d839a0eaa88ac053222943ee3a4885f0e812726053829b059d26d601c808e8eff26d44e481ff14151cc63ea872f81421cc43a947258efe1e1c392872f0e6a1f4c87d511b8e9a028287dd0fb00bd446642787cea22f1e1c40687d2a22b076410f5113876613c41fc506d807641b2888c0bd21f91ca602880ad04b2048c05087490e9a1c9439487350ebe443e02d800301f1417601e905ca21b00f4035510b80fa0b2c884c7430f2721843c95107a202028287ed0fd01414416427875ea20702c41ce90d6a2031d7c87fc84f0e9943f63a781e101f11e663978798a1f7001c1f950f980a20bfc08d834d01f21e9c3adc85f0eb543de028802b0156047487ac05b21a702848698734a1e706641d550e1a1c21dfa878c39d059543be42f877e8ed321843b447cb90be1f2a876c76921d721843a550e9836a02848698774a1cf00e403547618ec220f43c250e581f2016c871c75b21c3217c39a475790c21d5a86fc8671089437617f80350405436e3978786842b1e1c050872f0ea108361068019042943660ec821ca1af0b2c86ac0a10f22434e42f8748a1a3010404750cf83b608ba866c1db0461432e37187132193410c38250c7807e01aa862c6950e39430e380810b05e20c72860c5350926192484350bf83ca079c36e47338e66216a85ec6df0e1142ee16e90aea17306b42dc50b782160c7a85ac6e50c6e1c12859c15d02f942c63718714a11f423c3d7479d90c61e72857c1ab075542b637883eb09e542ae85085b8a1530cf456241df83be008a853c7ed09a542963778714a14716dc850c7eb10c6204a84fc6df096e15042bf80e309c1427625784d2a13715cc38450998a3a0fac813484990921b1a3b7c76f0fdb215c3f647ff8ffe219c3b55097900a20643da50958fd2424e43387fea1231ffc847c86710a14236279908b8fd21fd643387f48f3f215c3cf50898ae6110c23450878e0a42162db908390aa215c40a50818a2e41fe25684d0a0fb005c00f83daa0f70e141b1507984da019a83bc27100d941d60cc83a4a0e70ef4223507190be1e423dcc85f0f7141be1ff86fd07f941b60a28068a0d71f440f0c83d0ec1077e0ef81e10db941a62bc846ca0cf11cc24d5065829601a2831c1470a9d202642f8808a0c315e4238505f84da01aa82ec27100d5143e42f87e28a13143c36985088b7f16fc3845059876e416282dc3b507fd416622c8446a0af1b3482ac5810e11414e0f1828ea0a3214c40fc863103d413e366904d8af21c22825c6db0da608ac18f50498db61b4c0ce9047833e0c72822c6192075410e428904190ce219281fc4bb097a008a81ec2ed06da0d5a81dc1e3046d40e62c284b50aa940de81b851f0a4632c281bccaf0a6a337a81ac51f0a4630d2819c48f092635b2818c3eb085d) (ReplayFast.packedGroup 6 0x4402971c04b00454b8624185f507e54b7e35282d2a5bb13f42015107a20e03fa96dc26705c14b661c082ef06c1410e8218714a5af16040468192a5ab192c31e8a40a5a729143228bfaa5a3410438852cf839e15dc95952cda29a0552965c4ad0a2a134a964c5d50e594b0625692c0a15712b428a85892156134a963c5150b1244cc962c5b92587205c43752c18a2a44cc26992bf8fda21aa95ec57709bd03c625f856681d703c400b80eaa5771db440952b98aea1c2295bc4b909bd4ad61de83fea567172c958c1a7074d0f8e02483dc87b30f6400d83e2a55f0114956c45f076e0f6a955c5870b714aa62b884b909c148ae221922a8abb16342ae52a7895a4a963f584d0a54712e427252a182164a7e3808510a53b1c0418e529b85ba1ad294cc4b709c54a5e25b84e0a52b1c04085831ca5270a2c1b35291839a0e9a947c57308861592942c57525094a36130831ea5171fac2c49289902616da943c70102161504285528582d6159a941c5870ab14a0625790a7a14e200a93fc57502ca159a93ec2dd075549ee07384e4a4f3121c2db52778a56134c26880cb078e064c23881ab090e16f293ac4b90ac949ce07184e0a4e303540c0526f85b60eaa936c2db075149ae1ae92698f261daa933c28b0cd549961458360a4c70b6c35b526185d60d7292fc2d7074949760d583a8a4b706c40bf5259895e156a92bc0530fa6446486d911b0016087a92ac5730ad5206e301882510351dde0da877700f9494e022809086ff0d541bf525187e6493e8d2805ea49b00bc02880a5249647243a0c75b0e81492e0bd807ca4930adc1cd8378a48f00b4056825d084a017a922c5d90cd1490e15b839b0ea21efc1bc52418af6064a91fc02d081a0fcc91ed1a500b948ee01c8090a4731a842fa868aa46f1be438e516184de458291ac30701f148ce16f82e30d5a09ea918c07d0eee06da3a6c03f0e9948be1cd915ca45b0c3407c522b897e15bc2cb8564a45302a401984570101489e8778220a44b13b408051cf8bc2473a30ac6110c2a1b72911c57d217948862bf8708a43f0f041df86dca1db01d415e90eca43b15e4234521b883217e403090e1043d486618691570ec2087290bc30d0172468c3b080f8a42b20bc4018554a42707548bb90e104394846342837c81b302ec06c520f8df2167438f520d861203e2905c57b0e114826349866ca40f160423452058d5a0b82901c6990bb219ba900c3af07e147fe02583daa3fb06dc03f87778e861dda06cc03505fe03628fdc01700d147e618491dd0ec2088a8fbd183092d47d62828402a3d70ed48f551f3a24206da8f8c7190d3147be18491dca3db0bac1ab51eb8a0a0ff28f4c5b5036d479e07d91e583c21caa8f1c3b523c313f41fe51df80420f723aac75b0ea90f4e10f87810f121f243ea883307a60fd428c8652a3a713c408051cb889212628ccc73900bd1e36159878d050946561849193a3461d848ee518f8ff61b1a8bfc175005245728b3c3b507bd458e8e980928f1701d414981d70f15456e096805a87770eec1dc86dca24b016c87191dca2271be42ce871a88cb1194384510b902e16da42bc0a700620a6c42b50ff807a01a2190c11d23b90c6618c86d5064143961118867a22e0fca431c703069d218624290e48f170acc3c5485f8036472a42bc07122151d7e038875e842b014c10a484f80a643fa392c0550e490a0e03a8282909b02bc8cc484b88ee458a424c2b722cd2116160919490870154892484188fa444a41fc07122b520f623a918e906f01c48c9405f809e017a02dc04f00b50186027806080bb013c02e4063809e018a0afc07302bd0876029821c810301c4040408580e20212142c07505090586039816087eb01541fa43f380aa0fca03ec07100f910ee03b843a87e301541f843f980aa0fe21fbc05507ed08860298220844b014c112421f80a6087a111c05304450406028810081f7014407d40fd80a203f207fc05101fd10e603b843880ff01c403f408380e2020a21ec077087920be42b88489053215c41447f990ae1fe23ecc8570fb11db6431876c8baf213c2eb482b909e20ba3d4c84f0f511d6642787589033217c8bf47c790be20da3e2c7c70f891ede3e387b68f4b1f1c3d247738f8e1dca40bc819102d201640c88048ff720643fd47f190321fc23b8c8190ee12096421882a8fb7210c3ed482190862082396c8670e591f0643388248cfb1f0433e48358f822102419c7c11065203e3e0880e8ffb1f043fe47e78f821f9a406c80d107d20c640688308f5b20343d6480b907a202a3d5c83d0f551dee41e877a8e4f218439347c990c21f223bec8610ef91b1e42686c69037212c363472d908a1b1a33ec8350cf9175e40d85d6802b1cb400a472b8e560052393c72700294576055804f22b9468e02991a2a3bb02f407cc05101f1476e01c806689c31b7c27044e78dbe139a271c6df09c5137e36f84de89cb1b7c27251d9877a0ff28ebc03f20c9475601c80688f171e2c14251d38b0206328aed15d00b5474603980bb02ea057a8e7c5df0045473615b80b107360b2a3c1c3050f05455e029830d22ad472e0108212a2f7171c25450d9848a43628b9c6930e411efe40687bea1b302b48bd47838582014c8b9878321b11e1e18487868f071e0c42787ba966b162459a47e18f821f8283cc03d20f1)) (q (ReplayFast.packedGroup 6 0x43c605890f086ff0af41bf5239890648e290cc2c12431436615a90d8a76f121ca00515b8052456a9dac03127814e8620c93a0a6934ed49db434586920d1297fc5732691492e01592fe9a9b18b46a640f5895a03d2017c02f2495157625a855ca2ff04a48bf4283857a0a0a425c0b310952126058884890870afc421484180aa210241fc027107d50e60a5806e80ff00bc03f53958b024e52a1bc3712149472602891c8906f028c41b54358086084aa19c65707fd50c62ff8724a85f01cc03a9260a85b1b541b0542b85ae0ea2a14c1cd26a141ee36a907aa84f0bbc18d542587124d9aa11c01d002e08423e7c7cf0002003491e542187be4e741ee423383b608caa0fc3092819507642d9356a8371b643115419823a1892a0bc309024602e407c802904921d8c0f090db0e76088c04b915aa82b438c02e54138db60c7aa08c261219d503e1d783f4a4a30a4c8e64725a4a21c92a06c1d5047a0872a05c5a301e1502602380ee92030d2419e890091870354482852f122d230646188c10a5e232aa03c57709c1501637886e70dda37fa326c63f0c99500e31f86350c9237caa00c413278524c6a008b8d068624c2a00c33d069224124f7cbab1a4203544f753ff81aa4b02325c64d1a92192c53f464d8c9a192455453fd879e0f3453b53fb8c5618fc31e8d4ea5e735249798d44a5d3009c97453f9813e4fd410e53f78bf208849fac78527e7078407f53f1828647529f7c1d5058208729f6c4b90acd4fae05484790ebd4fa636e83bb27cf177401150c98dc64324388492d925a24641958994a7cb18241ff52e981464ba402d53e3826202ac02d53e18bbe110433453dfa7be4f844d381fb13654f860fb81f9138d4f7e4cb89a303fe26629eec1db046d4f6e14582aaa7b3146c29085271b294f5e00d83fca6e717fc9b953d58b02064a9e9c57d09c94f4636686c90a214f3e0c28090a79b12bc26853cb8fd6204c2de53c989561442797c02f1e5d4e9e0ea93a6a78f02c4880477782f602943bb506ba0d60fe29e2c1ab0b79416627880fa87b7116482c92a907b54f0e9e1841f084a40829e1d00d085640428fec4251dcd01fe0bd80a500fd3cbe0bd91fc9e5b153c2a6857d096e1392795cf2b1e5e101c7964f27880e3c9a9d0c411274147ce08e91f300b54f0614d80808e5f1cbc24d53bf8d0218029dec7330e094eee0568245056a206488087350006016a9dcc41508423d2a9dbd3b7201e10b480853b78846109481253b5881a106420b901aa7673bdc20f8ee6a22b0aec88a53b18586484e11f9212a6171c0498553af850240f29d6c29b21bd4eae7ab84091ea14ea600883f8a74f08ec9bc4fc19c3e105470c4fbf9f7e104c7e053a5a3e645da9d1c7d12232078488d800901f54e862058f4ca73f1b5c368850c8c4b0b048cb46218c4a1b44310539d8afa4a5a9cdc6e30e214e662218668a72f0c341609106a72b0234238539386de42c29c8c2ff0be14946009800524a14e3e22483e0a71b12b4856523f875e48fa790c1271e413c7608f8f1c9e3f3c8408d8f1e9f0f04c409681231f0d0406112876102014b469688810a7171c54885d10b10dd4e261c283a8a70f15c4384518f8de2463c8565385895a42b42db87f510214e0e10882ae840f07543e687d30efa436c418820704420cac329538184e601ba9bfc73b0fa2104c1f8937d800e01729bdc6650cce18729bcc2b504291e1e09187868e4b1c9410f5377875e10241f8537583aa4dce161821ea33346643f25371807e01b29b7c60f23414db646588bf067a22f29b5c45f26d30edc22350e9873243a29b3c6fb0e391f7e21d868b101a1f7a9b2c39704b60b4a8c4c2c523114d8e05e8100a6c301443a8535f8172046c91a4345868a0cec52350978bb21b0435f92450cd610dc1408555212e0d5a9aec5a10e3d27f619e8bdc91934d749af88c901a627f29afc0cf01aa259a9aec911138e03445e64927924e18b449247ff8ffe05fa9adc69526b31bdc38d53578dca1c129aac4bb07b94d4e085870126994d462bd85cca69f1bec1c4871ea69b12fc2b292b50a214d2e3718704a693110c23753478e02141a9a2c5870aa94d0e04682aca683060c3b784d6a67f1514954533d8fea13d299dc1cf074d431637b90c49f933e8c1848fc8802b1eb400a533985ba4cde0e783aaa66b410438953338d8e1fc426853318fe21b1a997c58108d94cb633f8712a6571a4435a53258aee14fc94b508b86ea4c9207ac6f501ea146c06884f52116134a994c7a50fe54c9e013805aa64b160c85253238b3a172a990c5870aad4c7e25f856aa63b009c02e9159106d4c6e0e483a6a6331ccc2695317905e21aa98ac6930d6d4c4e0f18230a62345a4987d0e301f14c360ed826104612a265498a89079629e235ec6bd0d8613ca985c10b096e137c82d850c83d307a40f586dca613200440985b8a343076c1328230887b11ec1d983f9234210f2983c0bd22014c162b980f0a60701dc23e8818a6030b0488d52ff847e075410152fd824a03fa97dc6eb0e254be635884a4a5ef0a840ee828ea5eb00f40334d4d8c8618f46a652f38c6618dc3168d4690cb219442852f1889e112c7b8523da47a0fc2977cf79024a3d82927c4750826493c1fb52ed808e03b2975c619046d4ba68ac807ca5cf02bc8bb52e5817202f47b1510180a2) (q (ReplayFast.packedGroup 6 0x6640c652d3a5aa4b4aab1d5631741573e29c851f0a6a252aae6d5cd0a4e14ec69555cd929a148c4b755cb85ea0bdc01155c5ab8e571283dd07b2b8157261c283a6ab8f0e54acc8325067624aaae2d599185a0ca44a155c394b60ce461655c1870a1c7a491c32b124523f61a188fc925b0d0c496511180a24442adfc48d0a6a16da885c5890a3e442c9cd557981c655e289dc6ff22753096a95832b067a3092adec3fd0c4556ee2c4851f219131a61958c6892470d0c49155b982b2156aadbc2ef071e0d8aadac2ef071e0d82a4ec4af293956ce2c490b8ab630e041d355af89e6514e3fc8802a85b514ca16455d82b21572ad6c1ad02f936962c38da4ab5733bc19d897ca4431b7c91055a981c61532ad3c6ff0bba1b72a95d52b19ed56962c685871b69541ea838ceeab470d2448955a1868e28eaa1ed43d1741567e1988b6aab3b0d0c492559b86560d0452b5599867a0cac1a1891cab2f12342db5595884e108420a900cab2716346d755918db20d82ac7c5231b5d561e2b884b92b0d4b3e2a292ceab1b0cac61e558b8dc61b946bc5589864a2b8aac3c4df25520edc1f15585866e2da2ac1c98b0a8236e2a59d4b321614216842934aab030b64158557f895a36aaabec1ff03f62872a7dd4fb0e0955ee19b8910aaf307240c955778c3a189c32b822eaaeb0cac63855738a520f3426855718cee2f12ab7cba106922462ab6c3b72931509e1159426aad7290419a8b76aad302cc874556799de0ce454f5565972a28f61a38a3caac70d1c5244a2d868228b2569c32b15a5558619e8a6eaabf1b24365861caa7f15e4a9f555d89e23deaaadc3cb174950b61c2942caab320c43e95557a74e3da2aaac5890e21554e19e89d88f831f04428555190b2209430046f385d21bcc396554f8702553616e83a4aa9714d45d254a3902e1fec3f886ed095a1624a5155498dfe0c7aa5dd4bb0601551e380810b0a15551603c8182aa870b7435b5541893e1732a9fc49f0b9154f624f86b2aa770cac6245539839e172aa9bc33d13c954d637f861caa6714642958daeaa6318a499686b2aa5f0bbc1c08362a84f1bfca13552d8ba61b72a85c0430121535619e8bb4a98f531c5e8950b19b1531ea6a94c6aa570c9463355298c5a4d5a536c34114d9542619e9508a4b71dcc3e281b106ce0d840ac836b24b60e7c03c82c70559549e4e38677137d54963738ce8aa470c946215521866a28caa8fcb8f06622db29a3d29f268e042c2a7551d84fe48ec158551b86722a3a533c34114cd54661a38a36aa2f07bc03c82b0aa2b0dac1d25513871e1bec38f4cc5867a3312a88cde30a2a36e2a87c3cf20fd543637e861caa170c94626550986722a8aa83c32518c15416523832d16f950b6a16871eaa071b8c3758df2aa030ce44d254ff86ce53f60cf8360a9f7214c4009038954b193c31b8aa4a9f31adc16c865ca9ef0d0c49d54f5a07e137c27083b701be008aa79c32b06822962a78c63d0c862ebaa77c919066e2dfaa76ccff0676262aa75d45928f953a629a8539129d539e2dc9083a1061c126d2c5891b4949ee2be83d724f553961958c6ca9c70c64a2c528990024a22a70cd0706722abaa6fc01f003603b2a6ec34b1231536e1a38a3894eb0cf41a08a74a9b3006c10854d7867a0d0c49a54d5867a0cac60f5459867a5162611c32b1845534e685833b1329534616b82b0a99f0cf468054cd81964b5aa65c3311735532637783710e25531e5c8833116dd51e6a3c8b98a96b52d45cb4b7386622dca93bc58110a6216c3f5881724ed207640e85f0a98b0b6ca61d0f3074953063199356a97f192438254bd8d0218cc86554bb8d8a134aa5cd039212a4b2aa5bc32518ed52d61988b74a8a70e14a2954b386d605641b154b18362060aa57c6eb0d021c42a56c4b5268952ae1c6831ca9532e341b88b6aa94f070c1d34d818b0e16246c054a58a3e14d468e5091895e4d1429590912695528e26884f3080e16daa50c4c30db9527e19a8b74a93b4d1484a84d09b6316346d8549b8986043c94f549980960f7a952c3cd2549525e8488704a92b266419a89baa927424c40854918f3e200aa47c3cd1dd9523629584d894632e2c518833516cd522e2c485b8a9130dbc64f5487a6961c143738be0a90b0f348405483a8022f5aa40c7f110b64d2a998c5d526614f2e28a80d503624f2c965547f81e613d2a3eccff064a31baa3dc33d19c151d6a3a8d00a8f30cc45bb5477867a37daa3ac33d1bf551ce50a80d51b4151c62e485cd039e152aa37c347148951b634092faa8d70cf467854698656318a883c051220d519e2fc90c8a8cb14a429589f2a8c714a42958d48a8c30f34482545f866a23faa2ec32b06860d04468545b836205f2a2cc32b184d515e16d83a4a8ab06c42de92bb02f9514e3328720a8a30304077544f8362341aa26c5290a561454698544b973a2dec1988c06a8933a6478a85b31e15511e1ba912d288b4544389543ba87616bc2da8e96a8870dac1d45441922e240c19888fea4d70bac9358180a87f50ec783543d86622dfaa1dce950b663c3aa00c5290a562ec29e0ce8d0b663bba8f9c0ab23e51f7e23f87dea4630294918521b849a486a797c0a51e5d4efe37593bea6ff02bc9bf478784921e1a9b2c2b726c94b7e05a92dea603014c980524f815e493a985c5412615) (ReplayFast.packedGroup 6 0xdb463d48d386aa234a7a1cf431ff210347fe565d88163d52abfd65d2afe363ab58cc33186a14ac61d56af89461aeab56ca85152a14a4551568b8dfe584c36e55ddad165772b55ca652d530cf451a55cf834a0532ae6d5cf2b991cce399948cad4f2a6419c8ce6ad4b56845c996a3868229aaa6dca6929b62e42b50ccd906de3252a50c70129415a7e147866ead3b2c4c2958b0ca0871b8c9a5836b2085584e1789612a2570114895569b96322d3c2948b30ad3306940aa569787fe1432b33c2eb2665584e1798022abe357c44a485391a3d57c6299852b12994eee02993baab430cf4ad055dd990a0dd46164dab891a16f26c0c5891b5525be6c0896eaac757c4aee96131b2929b65369666956305940de818c94eb558c53a8ab10672342ab4ac70109860bcc36e5693896a1634856500ba002402c1cd8fc6ad2315fc81f802301be1382658d401067a32c2b3cc1bd0325130608595470a1213041ff55efad1a3362997c08d265d55be0858318a9a71b6c18d4945928a55bca694945928a342c1a18ba0aadf0cf4ab755e78a9e4a842a3544586de51141ad4c0f86de0dc460755d7a80232c419e83251b1757bc6264cb1996232e466c852919ed32c6af3852f0a5632c24bfc6eb18e525e61b7835692df360c2c68d8a92db25b44bc858d12dd25de4bf858512ed1f3e02a87ce868b59e4b4883452bad5a46539833f12855a3e1a28347119d5a3654a833917a15a2e1b8836f182d10f62a9843ca53f044494f4c819902163463f568985e60c6ab43c18f028e0642ab1d5631815577e2c0846e94932dfc19a8a48aa130d0caef4a6daa1229b467b566797ea28fc1a38b96a8db0dbca365635898e159aae1c6e51b7d541652595c32a095486b1a8cda9497292ca905637867a2ae27d4d66719ad3e9e1e68d508a373ea47d385310a3634c265dd63719755a16b42852f0a6623aab42cb0d0a7623ba594c52f0a762582587cb290a5e14645874b299652148c5865683995a148c66756818dfa187a7d4cd8912d614946924fa792aa145c4ba4f239f523c8c2098fa6acff0c9cb3ec32911c1566628681a50a0d54969a58705067a5492ac2c6e30dce370a600c62d0c7a3002a20d59928820d24ac2567b8dd636f2b3ccb9f068a245aa69d4d3181559de0ff81fb145559d60ee9434ace70ed42005671ac9e301ab37c62f1bf92a0e32186450c7a2a0ab36c32b157554c6371885310d254c4382566b8dfe187ab34c33d1811599e19e8bce99bb12bc2568cdcacc30f3cb30566586762f42aadd55b1769450e376858d096a450c38856638722058c1b15661879a346ab2fc6791595597625784b51b11596e33c8b469b5f26042938daeacaf51a45f7559d8a3e595aabdd57b2b3a2ddaabdc32b2af559661958be4acaf14e44b856558a3e3612a2cd45928f1594e16e9514aca306ac8a2564f8c7e2ec2b26c33b13054f9e2ed93e6ac9717741148622a9671634a59564997ae148c5d456478692243ab22c3d509c9590e29a851f161d5906362855694372b8493e8a1aa967214c4288801208252cc2ab54dda9ba2922b1fc337122958f60798318ac7749f451d56398cf22bf299ed33d10a1571633c8ac0865f57141975589ab122c1aad5d5ab17d528b65168acc94bb29241958a5cac6f0cf45d9543d886e1552617d43d06560cf46175635867a2f4ab19c2e90dde20bab18cc0b1a160c9463d5523aa46332ab17c701216d58b62c3932122824292a35d46b17dd54ae19e8bcc984754ac5fa4b7398460cf45b94c2398462e52b15cb072b122b2aa5bd4b7180d58a60d3935aaa47548c5e15507aa0e2faab13c0b50d4a0ae486f56258fea214227ac4b509ea155ab11c6ed096a16348a18714ac4302249ea46f585d21bd4417561f82b20632962d2c50e29587635f8556a5a34b442dc4da98b0e16246d44b358b0e2cd24b6c5870b1225b2b0dc0e101120642a29c529079a4f3227ad45309e95836b0695f4ac330f345d15617a43e1012b0ac04101d9584e29b8d24a66b4cd43f45289a5121552b08c4c10db94a2e294928b2101583e1e4848d0a52428c9e6560d90061fb49e648319062194ab05c6eb1a5d582637393bd2101581e1e49080ac0b2164b01c8250c05580624385830b6d57fe33f871aabfb0c9467355fb839249f2afcc6f92b8157de1928cb8abeb12bc2ab5321895e4c82a0ec7f1283957c6af895dcabe714ac297853312995486af983312a4157ce517834716d157c629685311a8157be6338529187557b66268327152957ae1a0832b14a157a61958a54abcf579c669554b9b9a12bc6ca5401a8022ec45fa852917a15006af494012a9557a65d4852f1795579e29a8cacabcb311c2978c34abc724c45d88955067632e2af0ca4b2b87570c192832714e5292e19e83410656292aaefc33d06822352aeec9832bb32554294896aabaf0ce44705441ab8a5102a52c535129129a619e834114d15136aec944d294a575a1b0d5cb06c14f66aec944d2b9e25ac9ec8d88abb3577caee95d8abbf360c6ca85231a3d577628c852f1a55576e1fe8620abb3350428b8db4abaf362428e8d24abab147c5d3432f922e2df41978b9ea92716dca498558aba70d245c955a989be56a42724bedaba62fb42c28be0aba716242c38bd4aa0b54145cf55d1aba2243c2938bd6aba314e428f890aa5ab)))) (q (q (ReplayFast.packedGroup 6 0x55a500c51313c6032c38386df140214c42978529085a19344c58bfd1bc637dc06a8a0f039649042e890e7093e0f6470b4a019a92144c4f180cb0e0e1b7c29585331402360c282894f1a7a27bc0e5819321ce053a6c1c5130e0e1b7c4a78d3d13de072c2e54a018a261b24366959893c71b7c4f18a011b36193c6904a018dbe19143238d2493c71b7c5498a950c8629e24b0c6df1b0a191454848c58dbe242c46280d512c1261636f8a0117ae03546c149778dbe333c5c980d513c525b64b689771309435605a90d4ad031984b4057d58bb219aa83dc19b032a41eabe9c4fd23b15f461c4925eaf9f0e141d257cda4aa5f2e0d08564af931a5c30e51df8032477ab76d6ed00455f1e1c496f9269d5f1637c85a90e3d5f0e217972d27995f06027805100aa3c9242bc39b056e215abc6d78704a25e32bdfc4b72f7b1c04085850ca70f1b7c9c357bb8b0e4e6a843c6e70b0a421abdcc03901254a1e25b9286af6f4c942bb853f2f6b012426f508da0fe12b484657b386ea0bb41ab57b1851606841b256cb8bb25b2abd7c0c1018a159abd6c57f09c9487624f921caf571a4492257a9860a5e92bd3c70703195e961608222a22f088c88b940ea9a71b4ca6957a385220d4414750e58bf20b048725431890650c2bd0c0a300bd5e7e0598752af3b08ac13b561d8b0e4104849961d0e215e6e1c5871e82f305e473b817b1c5505e60bc81751c595e665548a4703fe28aabcbc1f703f22ff2bcac6471bed5e1e0159786af27097403157918ef61e5a794c11f026204d479450bd8aee42f2bc7c60b046107a60f4828eaf1b45c4165578ba20a48d2bc4c25f00b54486890805aaf0f094402d525d86d64972bc2c6750ce22c52bbec0172ef95e0e48c838911fd5e0617683589e3b04ac0d58f871e395dfe18983a2a1ab0ae486a92de8f173db47b3878b1ed55df600f83dca29f453c07c50d780ea0acc14990d6aef70acc16951e9816647a28fdc1e3045d044e8fd8112aef30ef420252578bee4dd43c488330ca1081e2fc820707e5004e92b83f3001a004c10a5777aeee06cc0d888c4aeef24dc0d689e2aeeb19d43455773890a11e42db468f890a1a3abb8c62d0c095dbe8ea8274aedb110c92a576b8ade16642b34c1daed6307419e8b6caed70cc41958b8ea81715c4a05576982160552bb3c5850b715d961a18abaaec75d74b09962eaec311cc24c575f8096084abacd75916495d762ed83fb0c455d6e25685192902134abaccb210c862c2a98bd3170e295d5e36d86d50a155d565988b4f0a5a23eaba9c22b06315d4642c9528ae9f176430f574d85ba41d493e574b85ba5d260e19747870e0e8a436c82510d95d1616b93daae8711142b2574183920e8ab9fc0b508ee435ab9ecc731a060c9460151a9816a46a28c6c04f2319433e13190ce8ed300a405d8175015605843b4805cae7712049bb573988f60ecc1f841eb851e07ac334573780fe1d048e457358b82128ab99c6930d695cc6349866aa7db15c49f6572f8de24ccab96c7eb0fad5cae2ec9266ae53028c0139124ae4f19ac1409260ae17120c0ea970aa4e715fc939572582ba4552b91d08f06b15c8625684f2a8cf17fca33571f881a405a8a2c535228a42d2b8ec0d509b15c6e2c188648e5b0bac3965719895a4c6698c8704ae2f02441585715a4ce0a2cac857138c3208c29bfc47526fd4b7e15c92dea1b30c2486c5711822e5af2aefc08d2bbd4ed605393b4805f029401756358aea58d295bc571256d21861628860a7ef13bc9fb539780a64e5a103c255040d43f602890fca74b02ac9d248c381a2230a9d1c05127455c3e18293eeae1b0adc3a8879926c95c2e2ff886726e55c2620f802d00b95c1e3c2873b00b6001410f523d823a4dfc20981e1230a0044001923ca60f01cc98341df807a077ab7ac56f2de95c1625a815d0aad483e1c5920eac5358a4862570381960532b80c38b074d5bfe2d085cca80f1514a03476f895e0344269876f21655bf61c596fb8e3e5be60cd83a6adef1514a9c56f58b321732b79c1b10b712196432934a91b323641a1834b14712366484834111b15bc62c390a4addf19ac8298626acbb4d247a7965d1ebd5a5e0879696addb584ca5056eb820a0c7aaa3c10b2a8e1b6c94e56e984c60c7ab73c6ff045656f2b72c1cd24f95b8e19e959eadc33094a5a432fa8820cbab6fc331067a2dfab6ec6d90da20c72b6dc22703d91da63b48736adb306740a656d78a6614bc4a5567b8dc659eab6ac4af09ad5b4e0d0856aad1f1bfc31155e5821205526c5d5e51b1558460c9818f01824bb2ad2c04901d93606ad28d811b9931ee63d8d0aab870bbcb1755098e0258427fed4052b850d161a28ffd2a125a3ab54d6d3068e5aa2b69cb8d06822992a8dd51b1785299e5338b8ead075a0c28c852f195d5b46071933ead9f121c21a56cd8b0e2b02b65c6910cd55b263608714ad8f414cb5f56c58342069c1b156c386e20dbc56756c186de0d6280ed0190e1e4072b5fc6212d024762b1ac1692c69576eb4095da86670ccc19f8b7ca9bb0edc01148e391c65372b5ec0b901f55aee16d82b091c70d041a188e2ad730f0c22356b1863e068c18d55e5abca14d4b58497f8e2a42944bf567ba80a59eab5bc49f01255ad6088831ead6708c4b174ffdaa12240c1a58a329ff313c49834c7b9952) (q (ReplayFast.packedGroup 6 0x5f7c2d6898b0a261b7c4ab86792ea9255e8da926e91831b7c46089090a5e24124a8c707039a0632460c4cb0dbe236429784cb0682235a40ec34111b9132e26589672b3e23044b480d32bb214bc28987070dbe5b5caf891b50b95132e4b389612b3e23044b480d32bb2255c29780d30996133c28986df103a253c33889512be2254c32b97ed1de2127c1ec49518a5e254240ec94f0dc6175417f82fd1039255ec1189672b3e23044b480d32bb214bc4ab582392ce567c460896901a65764b6b859d2be5576636f95d90a26260cbef81c113161c1c2e8849f304319dc4af57df931657de3388992a94b11742524969afbe14bc299890492cf567c36f95f7025e567c4b386df294a25aa4b3d59f0dbe259c097896492cf567c36f812f12ce25a44b553238e0e46d499157fd839a172a461c28b25b12306097959f0dbe2304bfe88c312115ff6acf88c101aa5f6c36f97fd294a2592bfed59f0dbe230406a97db119225a636f833d126a5fe43388968aff3071c93e48c18dbe2302afbc12f1211567eacf97f912c2144c36786df30466084c179401289a57dc32c860f20ba09ccb1783ab1b1604fc17f8e9b06123982afbc513304260bc03297ef2bee3bc426797fcb05f1c1cc0457fd8d9e1b7ca00944d095258bc7858d8b08365ff2c16cef13053012cbf75823ab3e258428987070dbe60b4c1183ab20be09cc95998291d5d60b6acf851301961b2436f86cd02ae073ca26819b0a0d60ae0d383a4b047144c36486df0d9a073c09f850d289960260e792b2abef1b7c13182671d5e0eac17f81cf2801567e4b086df30420194c1183d92fde0f7c22483ad076e6024acf8efd1e0a11ecb9c87cd0fba10eaacfd7f930420194c1197ef0dbe0f7cc0483ad0472196482e826b04e617ccacf82ff1d3e3a6c75282b507ea1f4c86d8223065657daacfc6cf2b3d6026c10806530465fbcc04982b027e042436f83d90a26032c383944d300617442319240b057608403298232fde144c06586c90dbe1b340a8850d289a072cc0158098a261b2436698090a5e606c2865823b0565fe44b085130196608c77884cf0836606c7858151038a12a2c11d82b30421b7c82e826b04e660b4c1182ff172214bc5cf582d8d921b3c36f8ea3099e606c18f94c6b04760b417f9822b05b1b3c36f962f305a133ca63582d8dbe3adc76782ff298e0e742978e8d16fa04fc1848e6ab05760844b086cf30563bc482e826b1d460bfcacfd82317622e34b17959eb0571b7c2678cad9a4a2e9419e8cac9dbb108c2148eea9a3f0b0c15a8edc93db347c06a89ecb0530bfca00582783323b7ac12c73500b5608ec048bdeb043144cc0fc0cb303b054c0cb8156b0371b7ca63810b30123622c09c46307b13a4602286df1d1e382c01480610e6a1f2cb9c98131d22117c1f0525388c6494ac0cc0d51785605ea5b8d06b02b2ff406a8a0eb0275ce41d683b707e211d47805811846e09d2a3ed47d17f9603e0579708aff35fe499c97f914f7144c53d97e78e0e0714bf3580d8dbe34945d8980181aa27ca53dd7f90a26032c383980917be29ecc00580b8342172ac04c6df2d06602419e852f178d602636f9683300f0cf45d35805838a069c2e5555b8dbe556c5e6580397be600636f8d8901aa280abffc32b28015ff61958d24aff7282406a8d94aff31b7ca26851301965fe2bf8cd9b28c6378a53ec52f2fe127c669e94631a4125864b08a7d0e0627c2bfcc109236a0542bf8c5351b215fb63838d3f8b92066c2e849f193e2144c36f8d3f085a1084bf695632fd746d4bf557ed8a265fb4bf857f78dbe3bac70e8ef72feb00fc8b357f18a26032cbf9927d2fe20542bf9c51323695fc636f810b2bad5fbe36f9166afdb1c1cbf6859f0b915fb636486df0d9a127c1ec8e172fd604fc2e2850aafd71c1cbf34d3f81961b7c6928bb101aa034c4f98d3f12a95fa633b8d1a9a7f5fa428986c90d9a042428549f193e234fcbf257e9837a278abf2cd492fc719c46a84d3f93e2348cbf1851301961c1c2948d3f17fa37dc6f180d5141e072c2e89241094a117423195df0cea2d5a69fcd2301961c1c31f8c071bd6035450a81cb0ba24904252845d08c6577c33c8b609a471b7cbf249f18dbe27c469186430c9236624f8d7e30a26032c38386df0a5e14ac4f88d3d13de351c0e585d12482129422e84632bbe5e124f8c70729e218f406a89f11a7e072cbf3c59f0b955f8ebf197e70a5e14cc4a9863d129d5f9e36f8d230a76190c4b34d238dbe348431e8d22afc71b7cbf097e32fcb366c6d0863f1a495f8e06997deafc3262c4c9863f12a95f7e48b8531176146d636486cd033646d2beec91703fe262abedc6df17a225ac06789feafb327fc06989ccab3307240ab4d838d921b34084850b0336053a53ec0cb0dbe1c0c5ef8d8901a603544ba8a030a261c1c36f944d14f7072c2e589e383425e9a4b9c9710c7a25ca4b0c961099e278a4b0ca0112c229f454c852f14f529f653e8db90c8e34c253ec52f0c8a34b24b0c6df12c23622500c51313c62804acc852f0a5614cc6c18a7d11ad360e4f1899f946a03544cf4a7d8196360c53e55999402144c4f18a4701aa269406988e101962a142948aa31b07072c6c14a018a26278c50086450c8e5662bebc0d3132556660658bb101a603544aa89f3037a360e383819321ce) (ReplayFast.packedGroup 6 0x1b3c32186491cc642dc18d83a11279398e63682dd184d30063678c010c86295c53788dd07424a52600c6df14f2299446b81c9133d27061928c3a918b1f0c46291b4920b30045fc863317f523164e088ff0f86231436486cf120a398c5d5864917f60b745cc819703320cc418e8b769cc7231436786df0c8653c45d282dd12622e340cc81bd06624a544e849d393a62eac3168bac93a7190c31b8bf8920b23fc78587c3118a08e448281150282052c4e9490591fe3c2c3e188c504721c1c4828e2323ae47547788e4308e2556c22b96191779241609680af22b6241439a84130eb63bf428196bd1ce9270609788ff0f861b7c5fe8bd1138231d66038c751cc63c2c5d883cd09263bc45fa91d70a86388c09689169cc7593c5fe4c7597fa593c78849c197fa23fc3e188c512e70b64b2f48c5918a291c5fe91b512e6150c0a58bb117ea191c7858e230926094c1248413180e3abc75f8efd0d66076cb8949738dbe2f441a2891701a206fc4e648c5918a46d41a286df25cd23168da86cf28ca052c2a181410d9e1b7c1d081c9252a261446283351472290451a822f0c860f3400c802107be3bc2462c985145e2dd44e88b770c8a3c2c711849304a62dec63a8eae8f8723fc09786c90d9e1f0c5ec8bdf118a520c51d95a11216191419a8b931e222dc41d08141063923163e18bdf0dbe2f1c09786c90d9e2314485812d01a20d2419b89c117262dc41d082dd05ae073418d92db0a92387a462c2390f8623fc08a89730282052c4628f0b13a739d47118029015e016c39a875b2d7923165ef88c517b125ce5ef8bd9025e3c44462c643174d1f0e47f82c7035604bc36f82ff242623146c48db93006034c4ba8e630396339c6da832518b248cc1b5839f0f86205c2de89730cf21a9c59e82d91b8125ce36486cf1e223abc0a0928c918b484c47f812f0dbe0d0c4e988c529c6073416e854912e63c424e9d21305fe04bc36f89d3033248ce36486cf063a0c6c0a082611d55484e4b0948325d20354731834111b607244d04e6392ea0724c0148ff91fe567c1d092132466398c974d6a7067a5a8a731c2ff1cc61b2436786df04de09a4730831f1d36274c1848c58a4671b243678bdf172656841988269063e2dc2909d59f074223fc7318115025e050409f8f071c3e02bc01492e917be2e4cad08347066209bc134805b1d563af439b92130efa0b0c9258f13052248ca974c12f05fe3aac137914b12c20834a828e3f01aa0a4418992e904923af2acfc8ff032e567aaecc4131df1567e36486cf063a567c5ef8b71066a28e41348a3aab3f1b3c364831d1cc61b7c4e98c5914720c9c1348a9893a70cac19e8c45184203540e489d2a9c7242c4ba949f867a24daa41c96101a62f7c1a58a3a9cc7065c09786c90d9e1b7c0cc831d065e06fc0e388c50a92046c73948ff8d921b3c36f88ff04d2398c8da819906360cbc973c1c70a9d3ad633b89069cc723fc134826f04e608e409780cb022a398c7838ebd02a6387c75580af22ee1cd4877970f03463b92731c8ff04d204541378273047205040cc8a3929060e5416e86590be63ad49738e9b21f2398a973c2c125cd520e47f826902821b3cb1781991472150c139812f0e0e1b24366949f0e3a520c27e81bd032a538c2b3959f2bb14b9e111878521de078439a935f1c0e39c49738e609d6b3ad473494171c2928e651c8eb5061239a2a71c6df298e27441e68c6f29c62dda4e8cb6b01aa2742aecce6b1c2e3adc76f8eeb015e45f2acfc3e50dbe531c3148707078e0f648b383b5008a50cc2368437037a567cb708b7321225b7c65d97c309263422acfc6df298e60543389816a9071b240a086cd2905527e36486cd0d5a196430494838336144247fc6cf11fe0d14a32d50522eb066494a48ff91fe28c6356866091ff0e8409786cf11fe4a5494e8a3122ea1b2438e812f05fe01bca3288e31815519670f8e251c2a13fc3878e20a7bf4e04706517580de19847068c7585b60832518c6c90e3a04b45188c750cc20b6c1068eab1d623a8427f870f1d5931d6096825305fe233a518c8e3132923fe518812d18ea070c47f4c75825a070c63a8327066a245a63ac8cf28ba238251cc307060a398a47fc8ff11a20d044954a3187420e548da9439032a3854364871d0d9e0d8c7048a3923f650447088e0d06aa0bfc5184a399c4a0b1436586c91c1e0c1451c876326be381c27f85031c423864313870f0bfe31d251cc3050f7e436c8ba940d1c224bdc706412f899e5fcc09749858dbe2614af68bd0930b1b7caf586df12d32dbc19a8a3889970d04a4f412f92d2133c09784cb12c24f7c4c281c914da14acb534985899625844b48984a7bf1b7ca418bc6930b26142959802952302bc0568ed494f745c41694a51817203f24f6cea90d623a7a4b4c4cf025e073c53d44cf825e144c06584cf02ad2546153820c899f04bc26580cb099e25424b0c6df152236241a08bc692af0d0452849518a26054438386df30364acca2694010216362c193832b1529133e2658961099e431c7468ef1099e144c065870721ce4434330819312ae174486386b11d46254471b496782f64f7a4abc6df28020354a328a090a5e27b24a8c17b05624f7a460c6b10cc104be09784cb0a26032c38386df118225ac48b897501aa232c1a2895713060734c05895092af))) (q (ReplayFast.packedGroup 6 0xf347754c2583822fd42498bb098035f6c06980d5119523fe36f894301a6336224ed2331802274c24e812f0dbe4b6c6128da101aa28540e48d0711fe52da612c12f093a274c600914524664b6c17f9465029605042a188ff0cb219842f99417296a0724612948f09262702a5ac6df301a124cbfd54179c3a3aa47388265282e3aeaa47c67119fd51968da9144a2b3456441b53238ce22ff296dcbfd251b19c460352339802274c24e87c32466070c097849d13a630048a287c3173e48ccae9865703324a340a08bfd0d9e4a545be8a3920764f74155965ea51b3b5c1cb8ee4a4671b7c5e88917025a03444e681bf173e0d1419781990d921b3c18d826b1c260e5c70a47c393a604bc36f87c3246625acbed833b19b207342a7928ca4671f0c0e1811505fe451460089d3093a1b2436786df19b2531c192833924665a323e1c0d501a6274c96d88cb037e250c1ca87c2a5b7035406982ff093a451460089d30d921b3c0de81c313d20c9419c89d9134a48ce85b810b04ca09acaf5514593a61b7c6c48bdf3006034c0de89749803274c24e86bb1802370463ac6711b71307e36f8c072fae3682600c49d0d76274c0978c0105fe31d408a91451e223c2c757814b0282388c9198c1f064a60340e48cb8a28b1aec6008c7505fe1b243668d23228a052c09f8f071dae143475586a9007a35446fb97ef291d451617f86bb228a4b6c21592131d514b6e35d82ff228a097c63a8d511a92603454293fb039209f41158cb9064a4b6a909c4250856106477598291ded45166918e1d1c2638343548d511bee0f342088e173052386263ac2ff18ea5f840698d2298eb3c2c75790ff1c4604b44aa8c1f8826107c9094c018dbe2ff463a8bd093a712740978c0128ca307c4e98b93171a2e6432191450d763c447858b9d0a8645d62498b96a28b307c60089d31726519424e812f0d9e45d4ae98b990ce22e7432b91b517362da43748b8d1732190c36f8b91079a06ac38386c90282150c5cb91450e0a160c429934d0fd64f345b949d3983e519424e812f0662586434d89d311fe19c45bb52d39e0e3b5c3528493072e432ca5a93232dbd23fe33086592ab605047838ed7016a23fa4e9d6190d360cc41a38c1f28ca127409786c90d9e4b4cad08b71118a3c440a089d3063d4b4e09792d32c9e2dac3248f111e165a9e2a1849316e9593e36486cf216e042c4e952d38d364b4c51a8f111e16124c2a18a3e93a70454097822b13a6593ab0cc331068e307ca328115093a04bcb0c86bb17ba2fec5228b7b29e2042cb27cf11029648cc0f7827eac330cc460f849d025e18a4b0c95a116e22f645ee86b70cae19fc5ed85d52c9e1a4c5f056198662307ca3286c90d9e58645bd915ba2b642dab0cc49d18025194ae986290662307c09786df0d9a1adc32b867f2d4e531c5b58b7716f20f3437285d526ae214c42c87eb104a1a4c33b93cd0c02180cb6f8c1d2c322dcaaf5ce0d15224b9e70692e71cc1574e36486cf2a0a197433090b70c161ada60fd5eb067a300424e8c1f0c521aec67e8643196d307e19e832b28ca300436786df2ba6333c8ba8c1eaba7574caf5833d05fe5194600849d025e5b5cb5381bd12ed5b5e19e832b2a0a306c61583cd2b3f1aec32b959f1851414682885f0ad4f51943679174ad47104c75255d3867a0caca328c010d9e574aaf5c33d0656519460086cf0ce2574e6709175184d556e36486cf22b60c7aa32cc01093a04bca3254e3a9c60d0cae9546592625194a41832f068a57ac1a183492ab62e7435d86b70cae19fc5cd85d52c9e1a4c4a2564f8dca1b24367934b219621641b588250636085c30155eb92625194a4195eb2852520c36f8909079a0d1436686bb0d6e195c33f89130dca17549ab885310b21fac41286930cee4f343018601128a241c4869619a8ce57b62c1928eabd75194a4183450dbe0bfc19e8935079a556c4a086bb0cae24fcacfc5d50be22084ba8555b8ce2520ea41893d067a2442a41c34306922e62a32c6df0c52190c32486bb1b3226240698bfaa85319c448a528d8236065c739515b8cc244f61158658a0eb189c32c4c01893a41d247fc5f304721b24367830304563af418f82b5044604fc8778e1f0e6a456a462cbd90c7a2f723e1c6c90d9e0cbc0cc913c893b1f0c46291b50dbe127447f811501a60cec2a78cd92fb6170ca1448ff893a1f0c46291b505fe1b7c47f83031802050427f896b0a9e0cbc06a94291195300618181991472504473083071d4123fe24e88ff0f8623148da82ff0d921b3c6008141029648cc9bf928d063e4b6a946c6cf25194dfe7068ea91cc2097c05792e7a2b602e487180fca5b71b7c62680d5037a2762946d175282148ce7858eaf1cea388c05c80fd015e078439d937f2e12484ec168efc98031b7c4b5854f01aa070446549d188263bf224ec8ff0f8623148da82ff06860cac19e849d029601bc82f826713a23aba24ec8c506820cac1a188ff0f8646d436f8c011e16388c057915b0e6a1cfc3ad87e714a239d40a084ff0a06153c78a8efd0b5a11dc209849d0ce2253a600c8c506820cf419583430f8646d417f8c0113a209847068ea9005202bc8ad842b0e6a1d6c5288e610282140c4a78ea50c5a493a4e8c6cf0dbe484c919962f1866306c0e489d0a4671b243678931123e0e8418d52138d92) (q (ReplayFast.packedGroup 6 0xeac48c8913126a231409549358ce22e72489c3ab0d6e195c33f891316d22e6c2ea89350d262e8249ac6e92696432c42c83052c05244e33f89d32196244a48cc6c90d9e42dc085826b0299244e34996de918b0cc44628b7b16d60cc4b5392d2918b1b24367915a82573a4c1ce8ed4806b046c24e80cb02560e541a38331118a00d40a6891302162ddc48c867116f524661988b7705b219e4559491382560cc45b8811b093a032c01a8757820e053201ac395068e0cc4462812f0d921b3c032826704da09cc01a90b7063e2f643ab8ba6806b0cc41ca812f0dbe531c5bb888511062dac32183cd1e223afc74c8eaf1de2050c0ea803507be39d41d680b923ca5c42462c0cb0dbe28eca8294db1482042c0a690e700d628d416f803f079a0a447358e8d249a38da095c11b093a1c1c09585cd1226231449a8b99172e24e451995050c8a2464a2449398e0e17345cb8b9904e62e343219448926b0e9c49a806505ae032c38386c90d9a04240cf8511031a5fbc4da847102f2549a49ac3a701961c1c1c3819f031a439c0bc949492331b2436786cd216e4a84307865c918b1c1c2e68b9317ae0e9c462944904e628ec19a838716e1244e383849d0256173408d80cb0dbe055c0a688d98212151a462cbd9118a1914b1d48bd8cf2286245cc6cb0d92198432c82690c4d1f0e71189d11e1504ae08d849d025e032c09587c302ae1f2e27f814c8f871b3c0d383a7252a2e64a828b6904ce09cc5c68a390eaf190c0a18f1083e70c248a7412b893a4ac45c9411b893a04bc0f9811b02563a5472f81a50e0e1b7c3e1431b8b9a579a0f9c7cb093a04bc06586df03e60eaca4194e306360cf449a80d526da5e9c0ac87570ce2250435d86290b061b7c49a94830d6e19fcaf190c9079a25142d1960d12711d5e36f87070b9a24ec2a7943e863712740f983ab068a08e43e594e329060cbc09787070dbe242448188bd138a160c2e688b9121e5124138831b228a24340148a9100b612bc489858711b21cdc4018919086e1d5c2ad95130176471448049c5893a07cc1d5890313a61f2c1a288bd29c604bc4e28865121a24642d18e97073a3b624e9c399072e3a224e2c7cb093a07cc1d58345117a1b7c4849483025e12bc48988030aaa10dc46c49138dbe2424a4187ed28c24f3246cc6df12123ad438386cb08d20f1c9e687f110b619a4a94934b12261a5c48c48b987561b7ca41832f0e0e1b342e6890f1d6a0c6c45c846908da01148b393469173243436f890929061b2421b909112321c6c33282ab0e3319e4472431b8e0e1b3438c856483e71f2c24e812f0e0e1b3418d891103e60d1446783a7066a19141b5978310ca160c2e6890f0b0e24342b289110e33110c75a41f3863624443e5849d025e1b24367823903e600a445e88b904de09a438c831f065e49f4a144719917a08e4485870711b23c1c74a85d11d563af49f1890f0e6a50ec2d990ef0a0a5c3c77c8ee510ca493c2ff89190e323c4a46cc7070dbe274a45cc0291216127409787071d323c449f187350eb65c4445c8e74917b2444321863d122a49f449841f38636244448587cb093a04bc0f98395065e236445e86431261236638386c90d9e09cc1348e0b1c3e387418f84ff0b9a38842d9890e917b1c1c36486cf1c463c44133831f117313fc2e69449121d07ce488890324fa245431e81f320f209bc71141f39222240c93e89150c7a0b5c47283a70472032c38388d91c16383471181f304d2383c45c83091c0e06740c68e0902ea22f246cc911120649f448a863d074e08e4065870704ce09cc75f8e991d5e3c440ea88b9061239d40ce84ff031a3a042e6944902ea271245cc36b12060d34bc187a7297a489a18dc7cb093a0bfc1958a51117223649ef8e0d1d5e307c13386c90d9e0c6a46cc6c90d9e41e413782611c46236418dd57b29060e1c18d48d98d921b3c321863d126249f4b58892891730d0417f80cb0e0e1b7c46c80d51172064c8ed89511c1929463e58341093a032c38386df1d0a294446c820d01aa0a9c0c988b894a33a143e58341067a0cac24e8c0104de2942742c0570f960d0419e832b05fe1274741917f015639e40ce92e6984b16cc0dc4a5180523a648bf93e31d021cd43ad8a51033a39d2600c7cb093a1b7c60088c9183f190c31e895324fa578a600c0570f960cac17f849d01965e9c6008261033a4dfa600c49d01961c1c0c981730c5200a402b87cb06820cf4195827b054e50d40ee921300c21cd48778c0122ba3a12600d1a322ba3a1a3e5c49d01961c1c60f891713160bfc60081930f9647549198e91184a3aa2919c0cb0e0e245c6008193131630947064e91893a307c48b82ff0f963a4420f89549d23245c36f80cb0e0e30040c9898b0cf223ec96b82a707b23a8a612c2a711ff19e447d47cb893a032c3838c1f122e30040c986df12d6035c4ba812f07560d1419788ff04720c0c61291451522016c39a87cb0eb629449198e951d26397c2818e8f08ea104c1f88e91075e3a32919c707073a3b5c76a8e6709fe173476c85b313054516705839d1c2530960658707180247540c94c1f893a046c096812b1cbe382c60f82ff06763a0c47f90790755307e0978e950e0e1b7c5ef89d389fe1f0e2e6854e893b1b7c4e99233093a307c3e18bfd17a2245c09680d1139a309470e91b31762) (ReplayFast.packedGroup 6 0x11b433282ae9d231c1c7788e370856109c70b8eed221a01ac037814b1d4600ec74682550326394417f817b13313a1638386df07b2012c23683b707bd398e08a83449b0f1a44ba74d23838a173a64cc1c50b952a1e555862f150d315e25790a70aa930ce33c8af4983f326462d836d19d13006519957d14dd2a66376960a952f19dc5854a6ba57e4f3252fcf871e3a3c7a529c413080e3d42528c41d203d286e00c89d180420f7a4d2c1cf0745268606a8182933b12b428c84d2933712bc06884d292ef1b5436c861c84fb08ac13e49678c5210649e1415b82b643aa4b0c6d5283525467b385ed1ee124e637b85d92f91246611582d90cae09da489c4c52f99133e33889e6893b0a8c0cf83668257072407192d682370a2c06bc091055d033628f84ce806b032c36f849d023600d417f812b06560cf406680d712262a644b38919189649f4a6349198dbe259c624863d138a1b7c4b38c33134a311a489c6df199e25846c2927d0ce2361a3e5c6270377476433440d7819a00d40958341067a0cac17f811b093a04bc06a80d703764ba4670867119ca0b6433c8afa837704bc24e811b006a0bfc095832b067a0d0406680d501ae06ec93e87cb18a619c462b47cb893a24ea0ddc49d074e0dac097811b006a0bfc095832b067a0d0406680d501ae032c3838a5313420e041c481932f4e297c54d895102b241c43718ea90f661edc3d8885510e254c438287130d422a5a06bc0cb0e0e271406b81bb1226266c3e58a548377259c16b81bb1cc619d456f41bb8ce219e450d40d78196035c4b38c270ce230ac16c867915a1035e4899504819b00d40958341067a046c24e80cb0e0e1b7c1d580cd14d229ac06a88c503262672066c49d01961c1c1d5803502560cf4097811b05fe0cac48c897703261b7c66780d5019a035c6708341022a32bc32183cd127227447788e8d1d9e02c477682710a8e385c2d6912103752746383819300861b7c1ec83df25ae0084a1a4939822a1b7c74f8e831d563aa475180b50a8e0114bf785ad1d4a453c2098e610286383248cc3ab0d9e24e4b17891913a208ac35d8eaf1d3e3aa43548d4d19f924e636f94c7184e306c32183cd0ce2567c615412b806a0bfc08d849d01961c1c36f812b12720eac6738cff19b2271406a8cf713d2064c4628cb9079a29440218c011dd64abc1ef8021286a4cbc1ec4c018e0e064c02186df0756336467f8cb9079a12342498ccb1a0e4b5c35d943504e200840a681a507be4f02528c6df19b233fc65c83cd1d460f6496b8679160d23164629504927304ac01a82ff0236127436f89391b1233645288a9992262612528c6df138a365493e8d251b42348c4d2c4931e1609bc7544939825600d408d849d01aa269449c8a51019609b40a6815704de098438386cb0d921b3c36f89c5216e140c27f86231532064c1538043286a00841ef8c0128921f0c6a04c01980251f46a4927d280637da600d3fb180232e493e8d5098030f3490993a11e952a66c0a8a0913e6284c3179448927300d417f812f1d56269406a80d70256046c24e80cb1272259c528cdb919ce49f451dc6711b8124e67418239022a24e451d814322ba383251dc14d1cc2099c1848e9a927324e463749a5806a035417f811b093a04bc0658707147629444e289a5064e27643e58c66934b271438389a515461f2e0c989511d063aac75485b31d5a439c3e54a5195320c9c62c4a3b825600d417f811b093a244c673893b870e0e9a489c3030196042c0a6910d00d6439c7418ea91cc200fc7178ea308ae5cda462c10b21ce0532095c49d0196046c01a8339122604ac49d80d5118a5e9c51d82ff1d060e640cf8ea0947704ac24e80cb0236244c82f875692771b7c6c489672d192316065980312ce2692095c913006a0ce417f811b093a04ac49d812f118a032c38386df13a236246dc9803153234c40c983cd008628ec8a2841314a20e7474691671d1d294636f8ecf22ce3b4251dc6c90d9e050cb7449d18d921b3c85b810b029a25ce131910c92773a7c1ce8e82922700d419283950236127406586df18b2531ca3e9505138a035463389d9187624e4095848d18864b5c48949398ce231dc16c89138cf22b8a01ac11b093a04bc065803517be244c4b98395127624e24b9c035093a2e7c5fe8671180e49bcb2f493b92e624ea4e2c7070a8617424b9cbfd0ce225cc60349678d921b3c85b810b04ce053249dc3950e0e54140858151029a150c8738bf5032606c44e6493992261b7c5e88bfd1d2a3a4c2a18bf51762124c1e68c071d1a24d416c8a472a0a191c0858e990e9a053249ad65f17f9244e36f8bd117fa0eac5cf89d3025623142a18bf51762124c1e68c070d76574c4898e8d1d16069c49a814d228a140c2098e8e926b1b2436f86cd00ca050c8b3851092270e742d98ecd034e3b62462ced7073a3a5201ac49d025e00d446283ab1726274c36f8707126a0e7474a89131d1524d636f83ab1726274c3838ed71d9a244e2a381a70b99231624e80350756046c06588c517320d1c198812b14822ddc08589191756054435d854317f6124c5f748c5893a00d408d812f118a18a4321863d0d762eba462c3ab01961c1c46295050216053488690e72ba63abc0c982b11c86259c74c48c58756231435d8edb1d323c2c788839d0a862e348ba8b9c918b))))) (q (q (q (ReplayFast.packedGroup 6 0x7c36f83df1c2e17b46598d49068e29fa120c017003e1b7c1ef8e811b06121c16d82d9068a54140828e0700a20c0ca118e0d022a02dc00e82911c2e00dc7248e230d6617b407c875d0e861df49148e030546384403a81d70e4e08141d782411c325c4c7074e499c2e1ab47128479068a54140828e070606045432e85f31c9238641d783f30fa207848ee81951c11392608286c90d9e3922740c2db05b2005c1a29505020a007c36486cf0dbe3a141ef865d1c2e101c70c8e498c1e0c7a6c1c2db05b2005c1a29505020a381c18194231c1a045405b801f0dbe360c74283df0cba1ab407c8e170be638943b1840721b638643078e0f058607541124d839c1602cc16d82d92a0a0c0c1a28115016e1a6c6c180bf01b6381c07c87650fce392471080bf0d921b3c0d3831d2a09360e16c82db1b06382c24387070b9a38842d98a6c9c9311dc00f80170dbe212c24c844901220f8471684571d19360e36786cd034a06840644a79825a01724cfc747093100ee35986df07b200ec1ef83b70d961c1c23682a30cdd1d664cf8a7880771b7c1ec87070096022c74b403385b23a14019803b0eb23c2c7758ef70832431c70e475985b60b64019803b2a0a1b2c36486cf0d5e18743ac8ef11dce105420c8eed1c2e01bc873814314d20c7a3acc03b05b60b64a8286df07b2431c24f8758950f1b7c1578e5d293129a6989930d055d1d661a28a69150e1d647e04a879c463bf420b8f1094d31b3c36f86cd0a8e579c3afc1a725291d6636486cf0dbe1b3421684191df2041caf38741834e0c7201dc2d905b600ec3a0950480773a0401d80331d0a1c1c36f86b31c3a3bac90983d91e3a3a5a3a0c6cb0d5e3c7c357803b00661b2c36482d905b60a443ac8e17068a5fbc82d916f0216012c024861f055e1d046c14759860600cc16c875922de47641fe8e371dd22a1c3af8e5c8eb33a042168303007600cc74282d905b613a40888e630eb229a407f4a879d0210b401d80331d0a0b6416d82910346067c731875914d239248ee8e7c8ebf0a84740842d0d5e00ec01986cb0d921b7c16c82910ebe3bcc78983d920b645bc24f861f02221d042a7475f8d921c7401380a300e2013c18186df08fe429c3af80a10ea611243de883507b2128c7768ea31dbe170412b8eef10c21c3c54350a78d9e0b1476f8ee522de140c94e4e8180663a1436586df1de23c2c1ec86af014b11643344033a14e10947428f0b0d5e3c6416d82d92a0a015c36486cf068a041c052831d00660a8c1538199034e3b2c7578e991e2a01d415f8253226100ce85384251c86028c16d82d9068a0454a828303081a3bf401680570d921b3c052831d1d02397401983fc9d030a84757819f04a6449474050a79d0a1b2c36486cf05b20b6c8538f0b1c465414357910d21ce01bc01d861d055e3bf498984091e22050c18f50a785b20b6ca82842108163a1436586c90d9e0b648538ef71c323be403786af221a439c0a1861d063e43ae98982aea14f0c0c74286cb05b20b6c01d8e1d0d5e429c1a28107006606ea853c6cb1e3f0a8c3354e5d8042006c9c14e49804e028c36f83d9076a5fbc22483fd0096012441b84e90e8a5af439c8e4d04ae016a3acc6cb0d921b7c7398e711cd61abc82d83d92fde187c24f80190092153c11787591c8d29a60f0873b085a00ec74286df1c9229a41538f1d1d4639ac776802b04ae397402d85470a9602ac0e28e8c9cbb0a443ae87431e3e0b6416d80f3024639747c3c3032a093c7e36f8ef107b23c7422488371c8539760f0873b0ec620343df875d0efa00ec74282d9052210b47248a6905460a9c78e8ec31d463bac776802b03ae095c35784fd00b608147798eef015618bc43098271d1939260f0873b0146009cbc44a698d961b2436f82d9052238dc71e8e3f20b60f64bf786af0c3e127c025854f0e820aba019c11509d200ec05280ff0066390c2128e02814b381c2128e74806700cc1e3803b1d0a1b7c16c82db05221d743a18a01014a0f241e58d9b14d22f32052c081106e029470e8e0b038a128a500c763101a1d743a1870705221a6c224847108de020441b86af256a025c04c8e250be61a2a3a0d1fb060604543ac8a0109d2150c25184491c925fbc0248e051c4e1d047234e499c6e385c7358741906e1d0407f4a018d9606ea3acc6c90d9e451cb81403b9d0a1b2c36482d905224434873806b00de00ec157801b007e3ad43ac8eeb1c6e394435783ff07fa042430f8a011cd647ec776830302964934746475985220b64742806f00d600ec873910d055e006c75a80190d921b3c16d84210eb21acc78397130286266618f95048eb301ac00d803b00de439c36586c90d5e0ffc1fe81090c3e47ec18180851c7e395c8da8e73249a3a52042c06b00360ff4274806f022a009401d90e7221a1c1c36486cf0296150c18e81930946067c22480851c9a389c7258e4904aa17b40bb89a2810b05e43ac8745010a38bc12a82ff13311d663ac91052d7a398406c8e5c9d6b439c36586c91e16390c72c86af07fe0ff4084861f09d239d48fd812f06063c44926814b1d313a1616c84871d0a1074203841f1dfa388c035803b003639648c580349d0b0b6474290e71d6a3c74778842b1c2d3c7602297ee9d6b121c748c7c3082210ac70c4e85890e1acc38386df05b23a441ec8e851d2f) (ReplayFast.packedGroup 6 0x219a0b0c0af0dbe012c1f0844910cd057e16c80bb00760a8454380bb005e09040b0815f1c7a1abc7228485050b066c720415f82be090601d818585420b6401996cb0cb9058605d803b05421b2c0b082411c79058605182d9017600ec150804f05b6057c71e8e331c6e1abc03a802d1c8a0afc1a2811502c1057e0af803a82c3434c02e415f804e0a8436582912d9619ac98686ad0d5e3aec7858ec703b20aec126828523225e8201dc0bb005e013c16c82db1c5e01c4051802702be0d1408a805d0e6a00ec75486af03363ac4756848510320b140b0403b817638bc0af80a305b60b641a2811505224c7422b8ea3090e057c05d8e2f01461b7c148869b00760f6435684491d6220dc23c899e82bf02ec71780a300e2013c36f82d9058e0a44019865d0d5a27b4758841f082611e47518ea507b2183c2248e9b106e0b0c87d40bb854e1da471580bb083e3c7475140bb8ed2212c15382a31d3a01d4017884302e606140c48e791c9a00a405d804f033629e40cb81991d5a1cd47308ea108ee1d6c3b3881902be04641b980f8908738ac3b4884b054e0a8c74e8075005e013c00e86df05b227bc72680291c760064421819b2e263ab474d8a7908ee0aec8694e3b81221da442582a7005e007434d8e3b08ee066c7564e2b8ed20a9c00e86df05b23a942098e2b0d5a3abc74b87591c9a27be02080ee8eb31b7cc0689ef0c8a1d6274bc2a71d4a00bc425876908ea0a8c74e804f02e606140c48e791c9a02ec87681609c771b7c224808d093203bc3f28e4d0e7200a453c4e2d808a1b7c9564e2b854e00bc16c82db03363ac4364871b1d5a05843878a748ed30a9c15186cb0ed1212e15382a30d9602bc3b4cea904831abc335416183323a82081c6df302500be16c82db005e02ac0518e83229638b2017c2d9005e058412080330d5a197408182a71d463aa478e96a28207013c36f829102063a8c7548eb107b2104c2248ea50c1e459c74d82c31c5e00949f541038d96040a120c161005e1b7c16c82db052209047548eeb22960a840258e631c7a39749c7931c8483058400e86df05b20b6c14882410ed2212c7468e371cc620fc0b9817b28123942425c2d90542397436f82db0522012c1f08449109638b4433ce632639212e16c804b0422076c0e986df054239741f08449003a0b6c1488e631096502498e8e331c62389c15d802900ba1cd4893828490971c1c1488173031e20fc718884b0fca1ce4124806290971a6c42581a11c811da636f8e831d4638bc098883f02e605ec7268563809203ba120c1610dbe0a9c7518045255a05841538ea3008a3a0c098801d0dbe1a6c753824100ba00a472680ef011a0f62120c4730dbe1cfc3f3849908920f620b0c02f05b20b6c148869b078e00b41208867054e3aa420f813100ba1ce439f87e502c2360c753416185b20a9c098805d0e6a1d9c75482a31d3a007436f869b0faa1f9c4258ead02c2158c9ca808b01de06847268e7923a2069c1aa8ea08ac71b2c3b4866b0d5a3aba0b0c5510ac6058473c4769888e41cc01083ad1d4a5b2c118847507e617e474d41618dbe01743b487350e7639343b3877b008203bc076817323d2058475580bd027a3982433c29105b60b640178241005a0f1c00e87070dbe1a6c23888671c7a38bc20f82a11cc6397402e873f0fce212c7208d831c76111c2a885631c56063c3b494091c4d360e225976090cf007416c82db0522219c019841f0cba3aa415096ca90cf00b44338ea924521d1439c813100b9219e01686df1cc6017441f873702e605ec3a1940924523952120c02d1d063a4c8a5841f1c5a48a43a287391cc60172017c6cb0d5e00bc7418103854219aa017c1030d6200cc35786cb0d920b6416d82410c3e187436581bb052213a4433914b03b650441088303022200940238e6300ba1cd439b875b0e8600bc07f8d831cd500be721802f1cb1360e8b487350e6e1d6c3a180ff1c8e00bc714486789d23abc751884323f60c0c0888e61023a03fc871916890871b2c33542418d6200cc35782d904824c341188eaf1d6200841ff8ea50bea360a120c1030d6200cc35782d905b609048a582a11cba0ffc74b8ef12a0a3c6475f8ecb1dfa0c0c1d78483108617fc4334e978e4e360e6a78a810c8a3512120ceaf1d623a6c2fb824d1501040e36f83d90d6200cc00e86df05b20a442248463150e0a847178027106e1d1439c8a7900ba393408a95a4803b3a5c00e82d90d921b3c08180bf05b6541418f82310be60c0c1a2811501820904a11801f002e1b7c34d8f1f1d023f0401582531c920f7c83e841f1b0541f673e91251cd53f0636f8e611cf23aa475291dd08ea104c91f87651d461f9c8e5907c9e3f3a5c16c8103017e0b6ca828303068a04541209423016e007c00b86df0d6200cc1ef8e491cc23abc9888ea29c93094cb558e489d2f0b6436486cf020602fc16d9505063a0c0c1a2811501820904a1180af0156066472f8e771d263a0c8ee86b10056094c0f080330e760182742c4e90b5a151a081c2d905b60d1412080570d9e1b3408180c9032a0532740d7130c1e1aca724cd49150a07ec5d84d83881a3bda120c2d9002e01ac12049998d921b3c4cc47278e4e17dc2fc8efe8e4f3b042fa8eb884830b6c16c82411c3a1ac401987269403280470147278d62388ca118e0d002e)) (q (ReplayFast.packedGroup 6 0x257e7b092ef232d20ae12d86a5057202d44af82cf0bea11d441588392ee920ae35282b9016a257c16785f5082220ac33c8650841f098c107495f85721e443e3923892670ae405a8239082650c47b486a508ea09947b3802b00be1cf439f87990fce0b3c33d91a891db0ae43528239016a09ac1388f691ece17fcb859375080e103c8918f711ef21e548eb82d3073a3d92462c23d1ecd20ee7bf83fd07fe13a428285030be63dec7bc848503463dbc162870f0d1a20ec40585950b5a16c42518f65273a04fc41e48678bfe0ebc24183f890971bec1c788438d261c7241fc83f1e9e104c80a483f880e10347ac483daac657c4af9853b0a6a25921e0c619256a0ffc1e0866e825b04b441e83430676332a41ecb8f06922f0a41bc8f5101319ec4ad47778cf21dda3c6d47517fd1dde33b8b268ed319dc476476799e214ac66a4759a91233fa280c50109f61b723abc75715a22b9c1ba8b088eaf5b0c572836d15e51d5605a878c826f04dc79881231f4104de09b8f208913577463d44538baa5dc21b9cea91d46115c717431f850644fc9b1431b99b227a406a8b9e850b5d5c94e41b7ac264a720c2c11102f31c04285412d92be241c19e893281b303647ca84531eed036622b844b1ee900ce05791991b0500be08e80fe803b00cc017801d025a382a066c19702a5021632e86b280670b6416d95050066007416c82db068a021406c813f050a392c0668e9481b3021416d82d9068a00cc36486cf228e0542042c2db05b20d1408a83030066007436486cf0296050c72f831f063a09048738e831c96067c73b817923ba1d5406c403385b2453200ec2d905b63e1c0d582d905b602141b98345029a0b6c16c802f06e60d1408a80851c0e00cc70e9505030a007436486cf063a0c6c24481b714d11d1601083fe891308b4740431b8d921b3c04282db05b2541418e82db05b25414019848903560c6a0dbc0b30dbe27bc0c381731c1247748828779036e069c2d98e2086e70b6416d950505b206142448085006606ac36486cf063a01ac00c82311d020c6e0d387070dbe1b3418d4241807a1d12042c0330912061401782d905b60a4412080f30a260d14a828115027a0c4c7028e15073200d40428e0d22961d1470180250eed021670a86c90dbe0bfc5c88b9f146612b437382551c461ab4712871d14ea1c3c99e934a806712240c2802f0d961b2416c82db0d621abc01980850c3a4c34534823527e20c4c7118e251c32383470a85f504aa0e6453840858dbe140c1b9854a806712240c281ab0eae0b64019910d0ed21d12019c6b10066121c017870705b20a443b38019003608bc3b490c700de00e40a48193055e3ad404287591ca11da600d83fd09d2009401782d905b60d14703814d022a150c07f8041009228042514767a3865fbc7118e0d1c2e17b412a8a7e8eaf1ac401986af030a00bc36586c90d9e1b3416c861d046208d400c831d034e14440358e231c4a381c70c8e210bea13c4697448985b20b6c1a2848905b20b6c1b9448989120b640d5914d02a112260d582d905b60d1424481548e8b076c1084741ae26126630c8021080903360668a6c830b0614244c2db05b20d141b9c1072a09033636f812f019a1454af742858e0e06942e5424182860d12101c0b921f9061616c82db133100be017812d85b20b6c0cb812c82c35764783412daa0a1b243679146807706244f7402f80761c1c096802f0d921b3c16c82db2a0a392401986b10ba217340b0813d0e81058616d82d9025a541402b8756825b0b6416d8344807700ec02b801d0dbe0b6416d8345025a27bc0ab88c50a8d04b616c82db2a0a0c0c1a28115005e094c01d82a30056015c1488173011a04b40b0814d030e06140eb82031cee397c8ee912503c202bc39d8e9300c21ac4019420384a600ac9f187370efa0814101915d067a19dc54741859cf6399474380ab2249058636f815f8216151a096c2db05b20d14a828057020e055205dc485103101f6ab08a40807700ec01782d905b6392201dc02f03de0abc015801d0e0e1b7c16c829100661ac4356865d0be600ec71e8f0d014601f475d860f03c63bdc2068eeb07b21124236883729ba1d1402487391caa04b40af407d814600ac36f823f03aa4dd43c090ef0e861df439a883700fa492c1029177089205cc06783cb022a0f640758e5080770b64019865d0d5a00bc16d80af082600ec05d8e630056057e129805a8177104c214841f0dbe0a4439a873710121d0c41b8449091a122422783d91dd23bb4773907323b25f4c2a884e90b223bba01dc5f3068a391471c81150c1e38c411f917721c24dd2017c03b030a057c05782d9017600ec1508e5d005e0b6c34d8161068a045412083731c6e5c2439f87e7093211dc1424373817600ec15082d91cba057c0b082db068a090408a80af0dbe1a6c025821103b638c41b98e4508f2459c24c8e390fca17fc88c873926fa20f21b9c0bb00760b64025821103b638c40af82db068a0454057802f0d5a390c0cb8199049a38a43128e3484831b7c22491ff022a38cc057804f1c6e00b4b84873504821ab472196cb261a0ffc7188e3903b20aec90d42419c6601d47228479057e20620b0c15f05b202ec01d82a11cba007436586df05b60a440b0824108ae0d1408a883f02e65024728866b0d5a1d647784241815e) (q (ReplayFast.packedGroup 6 0x1ca695a8f748d070adc1cb8e331e3602b43c3812304b23da488787bf0f320df41bc82cb05a61c2c1a882910d36414c7b580750e521a0c7bf86190d3138ce1cb82b7058e052c10790ff00d201bc7bd801b1c661eec1be870f07fe3dfc304861904ed38ce882918b1c634d8c07f8f63023e06547b24e2f89de049c07f4e2b8566066c0cc8195032e3dec7b78f631ec20e5c1aa830725ca0de43dd910523a638a47b9424383323dbc0cb82c1033606547b08f7b1ec60c349728e290ec61efc3cc90db281a3d9c0ee8e2b1eda090c1cb822306fa0de42f9870b06a21a64147869b059b0a441664e2ba0f209b415081c305bd38a69b1922509d23de49eb90649a5f41747b382392e1e1e140f08305032a065c3f38d2f1ec51ebe0588f650486025c1118305044b06647b7410180a20c34080911b0f5e448c00782248203002400581009b0712a47bb41d783ae0aec11f821e9a5f4d8c7b048e18e062382287c4770a1d29de7ba8f77016a02cc7b68f650e9a09cca1c8f7108d64bc47bc841b14ed2b9e27482c3150e24cc2fb8f7d20ba507c7b34a878f0a078418480fe92670b0c1848222918b00f4462488f8c1e0ffa415c5f30bf21a643568f7c8ffb0adc40c47e58832097c1f991a500c51cc603a82bd22350eee8ec8f7485a30eec971420fa3ae3dc40a585c3041e3dcc1688f77080e11d41d7805500de43fc11c8f67034a1cfc7b08f7d270209ac7b68f69034e1f9c05a8d2f06120c641f8888f0e610b467969734841f13f42a6406d80aa11cc03b80b30fca101c207806d1ee23de47bd803f0e9a3db4697911b1032446489187750f221ff463d8493073a0b4c1688243049e0a447b4820f1ecd1f96059805508e601dc3f28f6d1a5e20ac88d47e592663dec3a68f7104e602cc0d583b308e62a1c1f991190fca360c34d92b105c92a1e24384370e9a11ac97882730be641740358a771ece006411e82311ed124ce3a692f1016611cc2d984970fca4464b9c84f109d63d847bc8143270120ae23991190166015403b8d2f10563dec2d988190fc62b9a415ca871a5e015403b8473016620643c882c7076644641f985f3224606ac415839d049e435453282d31efe38a41d147fd88e601dc3c890771ece38ac7b983b30ffa3d94415806e8ffb24cc3fe4e2ba5ba17cc3079556905734bc11c826b10563da47bf839d2e1e4e9c1698f6f0be638a634d91f080db01dc2088f7d080e3dc43a68f6d1a5e24cc7b280b308ea015440c806c9a5f0acc15a82b91ed63da47bf81e304d65e3a036c9331eca16cc1d98077080e3dc42088f7d0e9a3db401f80b308ea01543ba879118f601b483b823904d620ac7b38f691efe07541ce82b526f20b4c05085f307d61a6c34c880b0e16165263dc115164f0e740dc4ae788ea125cb9c92f109e213ac8d98f6102863de2568c1a72ab92a3e0ed826304610f6e1278a8f1ed2049c5738ad1012e027c15982b901fe3dac7bf81e10e765e1c78d83db1eee103cb9c8af38cca3dd2573d3f30fa12b465478f69024e2b4478d80ad2f0e1cd43ad80fe95a3049c5688475081e02d41f8800d220d2b460938f7707b6120407f8f7b0ec6069c3cc819b1ede3d94424867523990f6e28993771ee200fc863826b1efa1054b9c83f11eea0eb41ed4a8f824e0ad418493f52819267e3af8f692872431c7bc8f71056a090c4cf8a87a0ba3d9a53cc00f0439267e184812703aa50349fc87890faa4dda3afc2c710ce3dfc1f2860b04d64c4c1188235234250e47b5801905e23d9c1548f7900ce44a41498f61049e13bc511875f0a11219e3f381971ec229e47b68867022a267c7b4826b0fce065c7b08a791eda219c08a899f1ed2052c7bc8483218e3dc49bb87d103c246e407f499f8572120c4cf85ff0612088c3c2878903c21f549d480fc94f31f9c241874d04e63dc4a1c8f7926ee1f443e981e121b64e0408a8a791ed20b0c2ff8309044a003c07e4a7981fe0c0c344486780d246cc7b887e7007a3d9c4338f6904d601ba433c23b10ce17fc3e990db26e920c69c08f6c8ffb1f9cb9c473f875e24cc23a873f07e21f9e0cb8f610336557239fc0370faa1cfc49987fd1e36081c3f38f6c8ffb02bc02f47e7a23211d402a80b50fce066488d82b71edd081e29e8f7923ae3dc41d7814b126611d483c8f6712a200dc12a82071ed2099c0338019046217cc1f98a4111ba1f4c1a188308a7b24cc5688a87151e0fb40cb8f6103363dec2d78a790eca1c0c09387fd0a792a3e4998475151e0fda568c93308ea2a1c1f88a8f89de2802543c7d103c229e60cd8199032e3dec7b781951ec24b9418391d294d3066c7bd4a01832e3d82499c413081e101c78d88ed9ef2475c7b8482b91da24cc78d47e780ee3dd403a8f6b105619947bf46518bea3dc44a8840b25c25564328468984ce46da2afc10706390f0e8fd8313078628047b043c38eca203c3f38763101a47ec1898f61061e4c4c37f85f31c4e06640d382e51eca3dec34d86910bb23dfc36e848507861a2c344809714d2157c7bb85b30b2213a427891d91ee5157e35887090c3a116c2af907294d31a6c71385510b0e111c224849b1eee116c3844a018606067c0cc8f631eca047c8ee49ed833e3d8a4cfc247047609147be8f6720ba3c6a4ccc6a30bee002c0d38f7b090a0ad40298751101a1a2a4b2c50523b1) (ReplayFast.packedGroup 6 0x3dd420883b307e506060c0876b20821e4c930837906f60b149cd453d824e3d9408f81e107e303fc07c84f1063e4b921f4c30703aa08f4160821d0f0a448c0f0911b07b7002407c43d1860e049c7b2811f04823da40ea823d0582087490c87851ec6078407f84f1063f06847bd4241824e3d941b582411ee2431c11c826704d63db41d1831f055302c415b8307073207bc08f82910552473414087950f221e5c88287a90f721dec8ee834d06f249ac0da431f9efa08e41838399023e0c7c6138c1b0c7e190c424834f0f561e5a18fc0b104720c1c1cc811f04560c7c7b5905306a249243dd87bd0f521e5c1a788490c66500c65a431f80aa0a4c86b8af507d22c0a120c1271eca0e641b5820f04d646ec7b683a3056e3db41278a3310fe07bc02a8c0114de07fc15491032626120c3058f7e841f049c7b2839906d63df412a840b0bda29fc659820784ce0e8a093c65b1efa07640cc8f6f024e3dcc1078263040e09047b889510816065c61b8285860e3d82120c1d9041e099c7b682631ece049c7b981991ede475c8d98f79027e3d8418384ef07b5081e0938f730cb63df40cc819b1ef6081c8eb91b31ef2551c20a870309d634c2103ca0103b2083c1318f671ee200dc0938f73075e196c7be840b12a2081c29e8f7703363dec2408303048213c47bc83f10b8e1f343e483d10892128a107c65b1efa081ca1c8f790e06431c1078951155109062778e2f0eca1f54b9d8a68841f09040ec4127824e081e11c865b1efa09548868f66824f065c53481d903323dbc7b082071efe0b14387820f04ce049c7b687a7060e0e5c3dc837c841f3d8410381991ede3dfc3878583041d090e46283fe840f076410387630f5a049c8d59712824f07640cc8f6f0cb63df41338f6d060e0e5c3418f79024e218a107d4391ef213b4a1c81d9033246ac118822f0c361c8c1428a9a840f06647b781951ec64b941838e2883b3196c7be8f69040e08e418f86531ef2052c8eb820f1ef619547b9824320ca43fc7b5801b004a3d9c4a881d907fe0ff42f98503222a3d843c0877d040a0a4c7b683091c6119565008f69040e08e432d8f7d0bf2194c7bc91d71ee2102c1d7820f1ef612041f987d321b61f440f083090442003c8e94653840e08e47b4865b1efa194c7b884210caa3dcc1d781991ede066c0cb8f7b1ec2120418690e48cab280432d8f7d0ca63dc4210865521fe2544093894e8cab3da418f82431ed6081c11c8115232a06547b146538cb63df48d987031ed204fc7b083090ca63dcc2fc841509de353c61d8d3112c258ba329c31f236604fc7b08207022a08e47b4824320b645bc7b585f309d22a1c88a431f840e08e47b4865b1efa389c7bf85f7063e475c01f8f792366045409f8f610612194c49984150f0a3dcc0f0905b22de0ed437e95db09d21b5c36c80fd016e4fa2329c65b1efa0c7c8eb8f7923661c0c7b4813f1ec20c241038115007e3dfc2fb82390ca63d9c0ea93750f1220cc9fb86551ee61a6c35083b51eee0f7c1fe93250951194e18f91d71ef2196c7be8f691efe17dc1618207047209b47b686a30f5d0c7e32d8f7d1ed23dfc2fb82c3040e08e47b886530ebe3de4210831f04da3db43d7c7030caa20b487797a9043e1ebc4cc8f6e8ebf3dfc3298f710cb63df47b482070472052c3af831f083a3ddc2e38f2d09451d7e0a590fe8ca73dc432d8f7d1ed217dc10382390d361a843518f771eda09b47b3895126ea1e2441983d322f63de21e9c4210e06194a103cf69040e3dfc03783d31eda196c7be85f70586052c09f8f791ec2092c381830904461e2441990c70bee3dc4210865320be25421e9c65b1efa17dc16182470d4650e47bc806f027e3d84381830904461e2441986550842431c7b8431f9ece254492b42079ed2081c7b6831f1ee6090c7158f6a863f196c7be824728723de415a85f9082a431c7b8831f027e3d842778309222d0c7e32d8f7d048e50e47bc90c71ee20ebc20a85f9056a019c97a80251ece25440ea83d2840f50e47b4875f040e0e8447642078ebe0c0c7bc865b1efa066c7bd82e505be1abc1488f77040e3dcc1218199032e3dac7b781951ec207647b184ed063d1d7e7bc865b1efa066c7bd81971ec213b43af82e505be1abc1488f77040e3dcc12181991ed63dbc0ca81d9061a0c7c7b1475f9ef23df41d08f6f060a092c3818a5a8cb71f9c7b9886703323dfc7b7875f1eda09cc3a686ad28723dc41728f7908120e5432d8f6905820c140cb8f6109de38bc3b187650f7e1f541be940f0e1620aa476c1970631196e356860b0cb51f9e3f38f6904d6223e44788c5803601aa3f3d05d1ece085c0cc8f6f05821f9c11c82731eda0c14b8783970f0a448c0f087ab0f2a23b47bf824327ca3dac00d83bd052601a483282cb027e3de453b88c51ec123b682e8f670fce08e40cc8f6f2e1e448c3ca87850f5607841398f6d072e0c1410b92df1eee065c7b086831ef22316079812706320d3c07f84ed206a17147bd47e780de01ac08a813f003623147b093e51efe2b9c1fe475f8ebe3da469787e7133e280239fd40d1ecd14f639f853d11d938c6112814b20f24e047be8f6704aa38cc7b98e3120ca13a49eb4e3382964e047be91d71ee212041d7840b21ca01bc1338f689c634e047be90791ece0954718806f0ec6099c86d93ef1ed1)))) (q (q (ReplayFast.packedGroup 6 0x16411791fb03a63dac141829105920b847b640599c4e08b41298311021a0b447b3401183ca3df43058f7f0c1e3dcc2418f1b04be00447bd81a70336016212fcf1b045e076c29e40598f4e3d92008cf7309e23dfc2f9830301fe1d943ea884106fe0fe47ba8059001a004487e82c505720afc7b78f6d1ed60e1c1e141e584be3c6a003c2310c163df4b898f730cfe001c0f28f1b0832235a12bc1a5034e066c7b0802f1ec907967be806726e200f44a888dc800f3df41178303020e3d8400384f11ef6069c0d0819b1ede3d8c7b291dd005e1d8c88285010f7e1e643d687791eda02c41ce82b710920d3c63d837d0d52442a003c22f020e3d847be8303046217cc07f876503c21f5439d81e51e361064030800707e9079611781071efa049c2808f651eda5d241ce90c714ca102c7b840759e36076c7b3802b04ae01d47b781990346067c0d38f651ec24b947bd80ab09da016c87180fa80eb3c6c0ed825703c63dac0f2836b00ea3d940ca8f6306d2234a03ac1e31ed60af41b58f1b03b6095c03a8f670056013c055805b21ea1cf43cc92511eda0f043a48f7b1efa06940178f60878312041e08f7284af3d9c12b82510e073df43a48f6c86ab0dac7bc819d1ec61eec08390cf046a08bc8fd8f670c1607947b583691efa0d5412a870314c51eee7bc8067003200f41188f670c163df412a88e08f5f065c09a8f648b2b13acb9d859510161f42099cf7925de04cc0cb8f648cab04c47b281970ca7048c7b046139ec2065c0988f6487ef120c242847f1ee63decbe98f7487b721847b6437f89e20fda18fc239063e06640cf81a71eca3d8c7bd83db00e6047432a8f1a863f08e47b782c506fe049c13582671eca3df47b6811f07361a8c058830705a61e543c891050f72477418f837c86ff3dbc11c8f1b06fe01cc0008009012a3d8c0ca8f65023a016c39a875b24690dfe78d81231e363dbc16286131eca06540cd8f631ef612141bf802b1ece098434180ad1ed90dfe0cd8f7b0e1e12140ca92e51ec60b1411c805121ea02b40578f6d1eee09a47be8307246a1d8c0f087bf0e760dfc8c480611ed60d4421681e3051e3de416c917a8c273c6c7b782c5047203cc0d580ab005e3df413482651eda05341d18f6707365e1c18390f70f5e1cd449f87b924210f6e0cf81a71ec63dec03986551e36025c1ed86530c251956242826b04ce3df47b682b90d4602c41ce93610f320b4a1edc1a71ef612140cf8f6300e64b9478d80ab012e3fe432a8f72812f0ae404b83da84530c0c11791fb046a076c7b58f6700ea0afc3dd865304523c6a3ddc3071edd1ebe78d802f21ee3df4241860f1ee51e9e11c8f1b03ce14f23a4c60b21d64812350c2c509061a842788f7b03423d8c972807321f91a869d1910700ea00347b583f90be64c4a0f3c02f1efa3c6c05581db26de46847b985f30c163dfc241923f1ee2012c108402f9e36097c7b7830703ce3dfc78d80ab0d423d9c015912500b63d8c39a81a10eb63dec01784e909e245ac7b946a183ce3dfc78d80ab1ede1a847b984190e92018c7bd873503421d6c3afc3211ec5079e78d80ab03ce3d8c0d0809704be3dbc1838f6f1ef61c3c055910f0f7e4592350c6a106063c6c05581ab03b603cc7b786192e264c3411c8f6d07460534887839b127e1e643d6834f0c664d923a4c0ab083213c424087cf247a0b1415b82bd1eee3dfc7b68f6b0d5e098415082e083cf3dbc04b81e71ee6120c341461383b63d9a0f3c67f0c26079c0f1866a8c2702f47b780971e361a0c23f8f750c263d9c0158257060e4492391c6a305a5184e1de8f1b1c4e1a8418193111ee2012c82d94dd2c26184ca5083fc8d4306ac0798f6f28223db41d1814d07360c1c48e4683817a01cc18390fc812f3c6c04b82bf058a0ae47b58f6f1eda06640d1819f034e3d947b092e51ef6047432d8f670056095c02d87350eb6461482c84e91ee605348b78f7112a210944a7465ba8220e3497b465580e64c1c3a484e9005a45bc7b845f7809e0b0c2fb821510320014c1246538332069c7b291311ef508a611491aa8ca3194c30c86508ca713a401084050ca32b447b9450184ce08c40358f7d007e3dc401e89511ece006c2f98f61024e3d9413383031c4e047c12a88dd02a229fc2058f730c320ff43098f7f09d213f428080ff1ef60c3c3b18f6f0f7e203443043138626049c32891bb1eed19463a68f71024e3d941898f6f07320c0c05986530c1e19442038f728ca7099c8d382308ca317cc307860b1ee63dfc02a8475075e0b141f987d122321ef488d837d00e60c7e387831f1ec514f61298f6687e302bc0988c2487b73df41348f6c87a33dc41d7865080db049c7b2811f07a217fc2fc8f7f1efa01b47ba819f1ec6464c3328f6a87a30754110853d0f090dee0ea9373281a08847bf82b50bf23db47be882b04e60e2c8bc434da18e01ac0d38f7100323dec1d7823109e217cc83580fe8303049c7b2811f00aa0c1c1e88f7708ea02cc1f48f69030208e412a824f1efa3db43a6806b1ee200641d78407046217cc30583f31efe1f443ea82c503c20f6cbcf418180aa049c7b2811f08ea02cc1f48f69060e0e641f2853d0fa20fc43b191050f7e1eb43bc8731069e0d340dc81b51ed616cc0f1818100e6028415b82c51eda3dfc13382310c2e17cc305937b1efa) (q (ReplayFast.packedGroup 6 0x3dda0f2c1a503423d84972923483b701540938f65090216c4b868f7910ea06040a18f60821b16b4003826b1efa07c43e38067021a17cc30c81e51efe0c7c7b081a3034a3dbc7bd870f090a0ae4346410d8e8a08da03ac2c700ce001c00881fd021a3dcc03a8f6704fe183c81d8f6b0566460203ac1db04ca4bac7be80751efd04360fe8f1b00c21ce402781f10eb6019c003801104523dbc15b82cb021a09949ee8f7d0be6095c7bd8481223600343f2410d856e3c6c16381f10f8e1ee403380071ece09fc0868293060e3dac7b0903b034a17cc3058f7b1efe1c3c34741fd83e21d6c03380070022049c13582631eca3df47b380751efe07f47b590451ee601541148f6f0cca3dd403b847b0ff908a60d1819f034e3d8497290591ef507c6033800700221cd43ba879100c23c6c093826704c63d947b68f67073a02c40dc85ad03e240ec7b581fd85660a4c87841f18022001c1358f7d04ce3db40938f65073a02c403a8f7f0be6186430b8f7303ca2124bbd8f6f1ed6068c0cf81a726f63d847b18f7b1eea13c421e41e58d361aa46c1414f9ee225441e9407585721c8a030c00700c23df413482651eda3d9c056978680c3001c00880751eda09847b3802b03ce4f8c0308f650832065c7b98f610c320c7c7bf407580ce001c05692472f265e1c7b8842d08323d9c7bc8f7327ba18648b78f7f0a060c7c7b04067800e08ac0338f1b00ea09841328f6d1efa02b40a78735248e0794bc9414f80ce001c03a82651efa095c7bd8f1b04c23db4056804f06061ee43ad812302b63dbc7b29747056e0e5c017837d1ec20444083893710ea163c3fe407580ce3c6c003822b060600447b3802b029e3db41348f7d03ce1cd43ad812300e9079e030842503cb10647b8905b1ee501d67b78067000e3d9c0a78f6d04d23df478d802b060600443ad815b1eca02ac1cc802f27c63d8439d8111020e1dec3d581b910c616b403a415b832e06547b091dd1ec5053e0338f1b00560c0c00880ad00b61cd43dc875b024604347b741238332068c0cf8f650ebe3d82086c0ad072e0adcbc6837905220a4c0914067800e08ac181812704ce098c0338f651ece3d84086876323ba03fc7b184e9033e100c7b781811ee50436003831f1efe3db41ce80b11ece08ac113830300221efc3cc810d1ede0aa4924925102473dac1a89052821b3db41c9838d0d321a6c16a878b05220a3a03ac54d1ef1019e003826304560c0c0938f6504ce3db41ce80b11ece004471381a3033a5dfc18883170222041c7b78f63031621cc4818937117e585c43a893f056e3dcc1f783ed2206490c0f881fd02b5001e00380671e3646dc083806e80cf001c0cb8f650262019c00381971eca02ac02781a51ef606747b181a31ede004402d87350e761cf439c91270ef61eac3cc8075045e47ec0e981db1ed63d9c928873105063db4242847705220b847bf86af1eed01d600381971eca06947bd81a31ede00441818111020e236c1cc834f037223542c4934f11c5019e0038e27005600b47b38f7103b608c411786ff06220434168400780223d840038f7f00ce08a403a406780ce096c09140679efa46dc18181271eca001c7bf8f61002246ac2808f6d01620ae4351811f00ce0e7407f82d30f321d8a091d1b7000e3dfc7b0888f1ee646fc12040759ec2004478d865504aa02ac0f38f7903ca4bf40f0873b00c6016c216841700563df47b9936f1ecd001e7b0801100ea001c0a781231e35053e7b08127023e3d9203ac01900d63d8478d82991e363d840d5811d03ce3de40a780748533048c12acf6503323dbc0cd8f7b032a3d8c0088255046208bc00385f306063dfc8ee8485058a1d8c34187bf101a02b41ed42559eca06647b7819525ca3d8c0e981db03c63d9c7b5829905065e2c3c741e79e360044055811d03ce3dfc00381db03c63d9c7b5802b00b61cd439e875b0f3209547b7802f24a21c0a12ac19f0ca2093e97280fa83cf3c6c08e80ab00220fdc114824f0002000c01590fd1ece0ae415f81e71eda196c7b5424f823a004411480ab049e016c004930e849f19540278011015608a489290f51ec60b140cf8f6e83cb3c6c27480111ef204cc27684ef1ef63dcc0d0819b04ae1d047b18f651efa3dfc055936f045244940158f6680cf047c8db80f309d2004402c8f7309e23dec0d38f6f2dba06047b381db151e4174003953480b34f5c0354011847201647b081a3034a065c7b78f7b1eca0794008824f046a08bc86780191ece019c0a18f7906aa09542d88f7f1efa121438790c70c1e3dc42ca8f72849f08e40f2801100b23d840838067007a3d9c12a824f1efa0c4c7b641e5847204540f28f1b00ce00f47b38255049e097e4188f7c83cb184c02cc23903ca016478d81230021079611c822f0032079408a80670caa3c6a0f2c239045e0064035801080b301642f9823903ca182c3078f7f1ee6090412dc11500dd090624190c71ee20c0c0938f6504b63ddc82e8f67069a09047b7425b89060ebc05984070d420fcc7b787d1033e069c0f092e523a63dea0f2c22d01e63df4280825b1ed9016611c91bc80233c6c0f28f7d0022468429e401183ca3df478d804f0be6182c307860d1efe3dcc24180111ec2068c0ce81a5032e3dbc7b18f7b1eca0b143878073015648fc3a587511ee2447c406868d0d36) (ReplayFast.packedGroup 6 0x7543c287bd0f021df40078f7d024e3d940a191b300d20c141cc878312a2006401283791ed65e8c10240978f0a1eac3c4800f1efa001478d81271eca001c7b4809723660454182839910c5025e0028f1b00223db482f8833001e053c7be4011800a3c6c0938f650162003c7be80071ed2091c04b84a90b5a026408a8011013e02ac7b7839b03721de43d483052f5218cc1a740ab822a16b40938f650162001c7b481a3033e3d84972839d03e5027e08a81271eca02c43c2877b164d026604b84a9094a15e40038f69056a003c7be8247000a3c6c8d9806921fe254400d80251ece075403a821f0f021df410282931ed611bc33286671efe576c3518df080eb17cc2fc8074812f1a6c008407587fe3dca008c0071ed2001478d800f1efa091c03a8011058e09da03ac1271eca02c40038f69056a43fc08a839d05a61e543cb910522461dec0dc802f1ef616c47bc81431ec20c2453c80f8805f069c0f28f6e8023001c7b482b5001e3df412380051e36431c037806b221a3dc44a8811500363d9c0ea8a7f081610847b98f7907fa050c1ff84e91ec217cc543821e801f001478d81271eca001c7b48e2700223db415a80b1001d004635884a9209a1292007c0051e3641747b381271eca001c7b4800f023e3d840d1819d034a00bc7b78f631ef6448c03980672601003e0038f69012e3dec033801100e600247b1819d033e3d847b7800f061a01d204bc097034a3d8204bc1a11ec6069c7b780071ed20c348ab80758ec201d2033c48100ce3dca03ac0071ed2001478d905d0e7d00460028f1b20ba3d9c0038f6900a602843a881e121b600bc0088f60805f001c7b481a31ede0c14a064011800a3c6c82e8f67000e3da4029800f25ca067c1f48f6e801f001c9068f68800b001c7b480111ede068c0cf805f1ec23d8c00281e123dd00160028f7d00223dbc0d38f7b00be067c0cc8f650156003c7b980671ec601cc0038f6900a61cec8bb8f67005e0282033c48508fa3dfc04b8f74805f001c7b482bb056a00ba007c0111ede067c7b1807303323d9405581a71ef6068c7b092e500be00147be80071ed21204278905927763fe40f08f6d05761cec7b59177001e3d9a008c0051efa001c7b482c100ce3d840ce81a5032e3d8c7bd8f6500e602ac03a80111eda1ac41cc80990eea06e42d684a88133001c7b48053260620647ba848509023dfc7b98097877a4f92008c07500ce3d840cb8f65015606747b18073034a3dec0028f7d000e3da4122839b002206e42d684a9000e3da416080530d361aac4248f7f01761e42008c07500ce3d840cb8f65015606747b18073034a3dec0038f690582014c3ba877b10325c1c24085f300223dca03ac61300cf19540038f69061a0b04033815b1eca02ac3c34067800e3da43b190db0492001c7b4830d000a3df431293ef234602b47b3802f9ed63db4007c2a122c100160038f69049a003c0558f65032e06540cc8f611ec63dbc186865502b648643b181e1000a436c39d81e70be65e92009c6af0951003e00780071ed209340178f730bf2106400982c11ede017c1148061a1c6018a017c655005d017e0cc81a31eca04747b0402f805e3dd403b80071ed209340078e270bee3dfc02f8f7900c245a48bb805b1ee23d9c012800522de0ed482d86fd09f617cc30886dd042a4de4ae582bb1eda4bdc7b5406180ee001c7b487350e721d6c9808f6f0346067c7b091ef1ec5017e0038f69049a01847bd842d00c61cd439c875b26023dbc0d1819f1ec213b4127402f877a001c7b4824d0c524ad483785f3005e3dc4016842500be1cd487791151ed61764332861e805f476422c84a3264a0f62007c0071ed2093404c802f1efe01847bd848108fa3dcc7ba800f084a4ad47b884590d221292007c02f1efe02640308f7b09023dcc007873508fa3dd41de806300be04cc012802d1ee2476422c919b094501860038f69034a069c0cd8f6100c23dba017c099013e001c7b4848507ee3dec0d281a712be3dba007d0ef0eb6027c0038f69005e17cc88a821f04463dac00780671ec20c347b78199034e3d947bd918508fa13a41dd4067834a3dec23e8af2805f1d6c04c80071ed200bc7b780111ef606940cd8f6100c350647b2402f8332068c0cf81a71eca3d849728f7b230a11f427497791ee9004623e8728800f00bc0038f65024e065c3298f1a800f00bc00381ab00ce3c6c1358267023e3df47b68f61073a02c40d1819d034a3dbc1d18f631ef601cc0088f7708ee1aa4b8686bb113d0046017800700ce3c6c08f8f6104ce3db41358f7d04c6045400891b300d2006c0308f7f0d460f4441d8f7280c3001c0338f1b04c609ac017811523663dc409a8f79023e3d840d18f6f1ece01841078f7280cf04c401740618c32140c201402f800e07c43ad80751eda09a41338f7d1e36019c12b804f00c23dbc7bd873b0e721dec0868f6501560e640dc802f07e216b47b08f77033a3d8c03984a90d5e3dfc04b8485223504360cb828502b501d603a80b1015a03ee7b281271e35019e0f8875b00ce001c0d1819f04523d849728f73063e03ec7bf865125d501d603a839d072e08947b2407583e21d6c00380750f2a1e5c39c877b00c23c6c093826b04c63d947be8f670372076c0868f7283b716b40938f65058e08a47b783a303ca3dec2d981db2362))) (q (ReplayFast.packedGroup 6 0x243c1988b97066a28fc0e4927d17e62f5c37086d10daa1b4c31e870510a621643d887eb10021f6c02f80cb01c65c645e5405f97ae017c5dd80972a1e2f2a04bc57f2f5a06345d483c7033a123c0a680570869017e5eb858127aa06340448159033a44b40a88b8502d6059c2a38be300c20a3402f4075ad8a4a12036c6f717ee1bdc37f8c6880cf0a2c3374063888619ba030c023207e0f54bd6405f8cde0d9c21b855c80bb1abc1714059876210ea019d2f31a9a4fec6a8402f86562eaa012c51f0a56333a007c2b3001d0046016841f0065003e14982ce80130ed49f240078e361b44334400584e62302000c0071ed200147bb802f0002016478d81271eca00247bd81a5034e06847b08f6f1ec64b94160830d00e6003c87e848b0021003e0048f7b034a3d8402c8f1b024e3d940078f73022a04840348f7900364782004c0591e3600040028f77005e003c7b980071ed211dc012811521fe01a47b3801b007e0ffc7b885f3083a00249d3825e804b00147bb80591e36049c7b285b308ee00bc0038f6900a600947b081a3033a3dbc7b182c100e602843bd8399037100960028f7708ee016478d802f001e3dcc0038f6900ba067c7b782c1061a00942f98403256a13a47ba8077220d01760038f6900b23c6c02e82b51eda417c7b381d51ec600147bb81271eca16cc23b800f1ee60c248f7823d0ec61d9486d880f044217cc20192b509d23dd42a9859080bb3d8c03992e5000a3ddc23b802f000e3da418490fc80b300040028f77005e003c7b980071ed210a420f842b1ef23dc47be905b22de478c2f9860909d2140c7bd8f7f1ec2019c32a82c302024c1c4f68f6e800300147bb800108e63dd423b8f7b001e3dcc02c97d31ef101660038f69000a3ddc00084771ef6069c7b781a51ec20c340cd8f6503424b9401785b5024200461cc914e800300147bb802f002201847b280011e3601647b781a31ec2047c0d38f7b0b66067c9728f63000e3da418491ef229e1d8c1ce90db1eda417c7b381d5047a088202cc0051eee00bc00880011e3600240308f65001e3dcc0038f6900a60b04050877b004a3d840d28f7b0b660e640dc811500b2140c04c83fc80b31ebc7bc4025800e3da40028f77005e0024160800f1ee60c34080884f09d208e402c4009800a3ddc017800f1ee6001c7b4807700e6026c7ba8f63077a06740cf8f611ede462c080400180c23d940028f77005e001c7b4802500e600040048f63033a067c7b08f6f023a50549164025800a3ddc0178011000e3da40128f7d049a46741608f6f0346067c02f8f611ec6018c39a875b23dd00960308f65000a3ddc017800f1ee6001c7b480251efe182482d8f7100ba0b0415d8f6f1ed6069c02f86651ef65c2406c85b323ed01760028f77005e0044003919f1ed100960028f77005e003c7b980071ed2014c32a82c322361ce4b84805d1ee2009400183b507fa459c1ee84e9273a44042818f6080c300147bb802f000e3da40ec819703323c6c7b0917d1edd00be05780b301f500462f980111e36003c7b980051eee001c7b483ff08064ad400d83b5077e13a47ba846b00d201dc978811502123d849cb8f6f033e069c7b1856d1ef6154c68840118be6003c7b980071ed200441ff92b5076a3dd47b88077005a09248c64011800e3da4160821b04323dbc02f80610245003e0038f69001e3d840d18f6f058200147bb81971eca02cc0088f1b082611d403685ff005e3dfa036c2490e4900be0028f77001e3d840cb8f65016611d40ce8f6300e6001c7b4805303463dbc16088190fc606947bd85b300223c6c20984970892143c34d80a1101617cc2fc86991efa1c2c2c9865f0aa2154c11c8f75231a4da40168f708023001c7b48053000a3ddc0078f61032e3d940598475033a3d8c03981a31ede0b0488d9123223200440a1802f00d20c0c01f81131ee213a42039200802300147bb800f1ec2065c7b281a51ef616cc7bc85cf0022103c275894d021234aa008cf79001e1ebc7b0400f800a3ddc23a80071ed2014c0078f65016600442788f7b034e06847b78f6325ca0b041868073223643f48918115023a3c6c017c0071ed243fc0378f6704724fba008c0051eee003c7b280b308ea00447b7819f1ec600bc08f9306805f001c7b482b51eda00447b780051eee003c7b28475016648f478d80071ed2417c7b3823d061201b2008c0051eee003c7b28475016648f478d80071ed20b0408085f91efa41740c08f66801f00147bb8475000e3da40ec81950336066478d8f631ef63dbc05784f1108900160038f69001e3df4125802f00223db40028f1b000e3da403a8f6103463dbcb87905f1ecd01d604b80051e36049c01780111eda003c7be80071ed203cc184815120f23d9c0ea822100ea026600d8068812f00bc0088f6d001e3df40028f1b000e3da482f8f672e1e07547b781a31ec20c2410e822106f60b0c2f980751ee63dfc00d84030d5e46b4254402f800a3c6c0938f65000e3da4713878503c21ef404b8f61023e00bc8f783091ef63d8c07c80ff033e02dc27484f11ede0c647b982c107320de420183fd06fa0d4401083bf0e1e0be430a8f7e812f003c7be80051e36001c7b481a31ede02647bc80970be617e403a8f73003646bc2014099800e3da40d18f6f058206747b180051e3600447b6905f1ece) (q (ReplayFast.packedGroup 6 0xa242f081ec91c71a4c38d48e18b064a8246dc6eb0b0e1c5246ac5d511a70f3499948bfa652427244fc7b30f6a1fb43b88805213a05f42d895f4911f195c995487fa1424aaa3e9c7d310a521d69da9109139121ce25b809f0a821a0c31583b509bd21b62c196f290cf14ac84e486383325f12063c0c7033e4a52430c3ff253d213e2c382568f8f201c40287b710de1f1a0c2c59f0309211633986711ae921061b7815d21661dac82087930f8d20fe00f801b01dd20ee6488677193920ce3388673191d1f3e48087ce906319143278cb2905b29bc3218a6490570ffc9cf425782ba095a40cc0d518ad203e83996b90a192036aa989ba90170bcc07747e78412082c01141b981620b2cbc881b88fcb028c993410d821a258c06a890c8fab12dc95e47d38fd642723e8c7d12fb203440678bd08fa325ac46580d5122d1f3e5c5833b125d1f36b268bf48f930dbc3e3d6c92d811efe1b697808f7b53c4b3847bb8ce22f023dcca8b0ce22a323d7ccc517791eb69b687ad139a0d244de47ada6da0d0c19d89e88f572aa467f833917f91ea6533833d2a311e9e5f789c703622e623cbc49f0d751e3e19e8cc88a7b14f4a1b478b92b619c44ae4789983a548a3c2cdeb289e28523c1d32906011dd6a378b9c8ecb0d2448a4763a1425c723b0ccfd28ee2fea3afc4ff033a03c239fd4830e7d1d466598bab067a35223a5d45b24d21d023a4cbfb29ca37da3a0c36f20e11cfe67f898b06762ff239dd4e517f51ce6125856a818f031c0b84731896a1634279472986ea44ca392c6e7096a1614382962509e51c8ec038cae8e1f36046ee462b81ba0394011437b8c560dea381c51729451bf637695548d7b1044529443f887e244a229c6e508a51aa615182e08d4315f4b22468f8a865f9a346c2db05551a0e2a097be8ccf1bf4bae423d847a5c3a32fc70b2cf5196e2b892748437062410d4655896e5eda329d0b112fd194623c96268c4b15fca7a451b8dc63ff21b4c3690a35185e2ba8ab08c2b0cacb3f46138b02586a308c2f12b4d18363218aa48c0334a469d85891a6917de5b99506823f047c0dc45cf81d203ac02492b68b6b070c1d145958af217422c9d105224629e4916445f808a0edc22f83dc8b23029c9d6458f8da6504a055c0ab107e105c20784091e9902ae055858f0846106c7a9458fa01a10a47a540ab8156403a2c5c853095e4a922b6c5b70aaa121c21b92068abb12b493b45538b124e2a29ed2c32de514ce0ae93208a4f160ca73450f879a4232280d6510e0913ee16d838b074913be2c3938a89d712aca3f80ba899f1aec243938a892f069c9484481a67a1c1223ac54524e5113637d95b705de0e3c897443d895e42742ab80cb2c3d10ee8ec846887f315ecbfe43f783964d421fac3d91f250fc6200902487df07141f443ed8aee5bda1f4c5792a810f6e2ea862f0c0102ae055901e87a7012c4e8821282fb03540be43d187b20f7c02290688787512c1e18c2b067a31da1e1c3250656341a1e0cc2f2c610efe11e830926be1d849f743bd99b603544f543bb899e27921d8c5a7000d0dfe2d2927e86fb1a5c922437b8baa52bc43693be86f31a64334436986d2148c594436986d2149c2998d1c86d3252428c894a86ab15f426f434d8b8e128a18fc2eb06010c4e25a844d08aa155484a907e8623161c85c42f987020b561779294859f0e14b7c95c085931db485942c786ea2bc2091d2370cd60dac09142c385da211a15fc5a3057b15cc9a942bb8b460aa625f928e8543018c36b976c85330dbc8994293a39e19ba142c4b90507110cbe642638a6a122c2c5908484bf0e2cbe2425b8de21af43024257a1620956434824f8f622004b20835884975f2c0b8405988fe0162124c24904962a2a126cbab17460f3c5d2424b951209241e48a7e84934ff454442478d265092120c267046108a605693e3073a29ea112c6f70e3d088e128922e840f081c18c421f8a460facaa890b4843b5f2c98f421b8082024210cc6fd045642dcab7810b0db6069c28542158d2648da107cc0f18410816b708c2283fb161c96841f38cf619dc5a141f18b0e4c242ab41e78cde4dac15741e19b0237ba019c0332806078432186371be10786a0181e11bed079665c8c3b064a2ec20f0d4032cdd076e010828e83b3110c904418b8bc2018a0c0c1492269056e14582ae829f082cac04137896e12ecb734135af565b2c839937a8267041c17794aa82631a44b95412787ae4f4a091c28106ad0486023803d02a5047694485b70d7e420a089c01f003603a2086c0d313f6033c5e440d381a2034c4e140ff8b0a370a07dcda70b12372207ccdcb1b52376a06cc341122902ee36986db063902de1f58606815720fc20f8f5481433ca409b409f8a824a5a04bc4b5296501b62bf95a880bf1bfc37e805f18a21b843698b752dc2248c1a081c914aa49f4632806d012e15fc0718c35031a5eb432494bf033a0f1c42c814d0fb6015c21a848f187a04ac631867915b9025e37e85470dfe1bf402f8c510da62dd4491806d2dc20d0452a81c924fa319404b80cb0dfe1bf46288c47095a1b84631863d2631025e0e4809701330b5c1d5406d8a2614649398c4680bf1bf4369832b066e2f5c487805f0a2614649398bca80bf0cac03686fd00be2fba04bc1c902a256640ce806522c6062a02fc32b066e) (ReplayFast.packedGroup 6 0x48e09188bf18660ec6349844307610766349844303d60762619cc33117e048c6868c891a5e2a5a644cd15191234be34984a324c534362cc838b22e530ce45f8c330ea2343454bc679152d346634991730e361b4c0cf85669a1b1a4c25186b71c6a1aca644c67b162930ce09188bf15d31a4c2cc8d2f22e61b4c0cf976a917f048c2d388bf15d2048a45fc8bf1c66346245fc671117d2c467248caa917f048c45f8573161a1c2422182bb06fa151c01986590c952c362cc8ae98ae6110c94785690da6067c38f48bf9c663452091cdf102462c3469041239866048c0178d0d1be22c446448df115d222fc0178c331be2391473c48bf9a922c645d88ddb03fe22fa73ccbab06860cac1a0894f186e5d2c53f4c89824600bc6448c329cef19e458c4e458cf22b4e55c824715a532262c087090d920e2c4214ae995d23222686cd0d04be513269bc36b20e1116e16d86931cf21adc384845b07163914334491f86860cac48f4b0d8cf22c32588cd370cf22c42731c4372f5530ce6f88751186619e4b1b8b189be300bc6f88122842b1be43498e63042937c63498e790e1237c471a86b708b639da73cc6c91cbb1a4c73188429c770234aef8191086e56e271ac2d92c5219726f8c6931cf2116c3594d178bb25bba688c49f0d26343e35b801d209934362bc849f0a2634fa643cdf1196522fe45f831e975b2eb458bc6710cf22c5a5d6d7851a8d00be01797e3175a00bc3388baf06565f1c61c42c3858617949e6402f975a352401797c7186d0abe04682ae975b1d443388bad196d2f8e1988c38975b19c46a8867114a9253619e8bac83d307acb5c81e88aab48244a69730824738d40918d11190e34342aa8cab2c52346c68b86e51a2a1754257824718620bb4161885317c6160c90a84371cf12f8e349871b0df2343c28c95288aab346c1988c3107531a4c73241239c6a2f8c2aa86771a6e1a4c12381230dee1764bd5844720e60084abb41238d2635246a281230c5218e494d8a7e82471a4c6a28d49048e30dc37482ed1a42397425783a91a7a4d5c33d8853162a1ec442392630ba6121c09190871a590ea61238c371a920ea419a8a7e87531a4c16e9543071645cc2e283a88aab38ec33b85548d8b1b141ab4e798d2639de0038669034e391636888428aab2f8c71a8d211966352425786931cba39dc6a2935b2f5643147228583086e0dac3148555212e525a73bc67b162a39dc31486392e660b6453f4e5d9a92518c72e4e778d2612bc9ab88530f621fac40093cd08a215542c1871b0da21becb9893af186d399637d93671cc7069c38d4e5d8a3234f48898d2c9c930cf45d14e45927241cc1be4e3b8cee34da71ace331a3219c468a4e338ce619dc6a34e31834e4a3a717c28b2b22019a715c3d1211138a669296611a91389e2639743004537c619e8baa9bbb473c36e4ddbb00234926e5c6972e5525362ef8446929725344a540f18df203c40ce934c9b93147ca734dc387124c6a6d3c8132de5360e34b93589adf0f541aa4d4d811a160496b8195032134ee116966a9a6b2aa41a18a409a6710347f54d2f8b321c6a694c3cd1f91348e2c193c89a3b07241d54d09a1265c9211dc23b1c1d10f62c3843c99a310347e14cc58ae24a8a2a8c551088d32be04682b098f715bc3844c698baa5812628c4ad266530d69cc86d7251d30be28c907e98570a341b34b5596aa19ec6b84a8585ba18ee34c866a8c632a143188df30c8e353a318c63b0c623522542ca85155218bc55646bd8d7a3d6cb8f9020984b1624a734c2383860eaa589cb370a462c4a5fbc1c324dd2f8e33b8c8897935eac21b90388d7b4edc35e8f569753323c33d8aec95d319e45744b758afe139a5b0c3932f892ca651a834717192c9e2a18d22964b052c2e64af38ce22eba573c6711b412a0e54187bd0c8618f4568c32b18712a0e39d864913a32eac327c32b186d09361268bcd07922ef2326cbed13a22f8a325c6df289a3c42320c6411506192c6a3864f154d19063208d512f2a2aba320c64d0c9619045424ab19ba2161c6f14aa59f623f1c7c2924d1f39186e1da83ff236600fc1da83df0c365fbc1fe84b70a82508406e90bf004529462058a509537406c81284072059126eb8e80d50f050206040849a8e471c8c69847dd80e6444202cc7dd00b12a3e6f18db91b364b046fd4a8d8e0214349cf86db150d1d1e6738d0b0b1a33ba040c74701012a2681f84e4950f5424b7644e38c56138a53dc4b519a1131e26384c5004529e6a8d8cca94ef094c9f140c5818a5022532c71f0332172a4a0ca65196d1d963b2894106862e723b2c33d0ec929a64c98d070676301a533cdc107d637f2532cd5114ab0cf45d74a539bc236dc2c48df894670d0c5fd4a019a1259a470049fb8bc20a2433549ed85160ab24f5cd171aae0f346b749d197ee16345eb49c3ab2637924ddc5870b0a34ca4cfc5df0bc218aa4ccd0892c024a3a4bfc52f0a562c4a4b1c4a30d6d258625f850a92bf2d5c3388b6091fb23f4566495d95c62b2c19488fa92a3068c0cb916c929b13a4ae68d410a4225524a5d5cd12ea34c429b8db4929311b48c384689247248c499cd730cf62d5a491c6790cee2c9248ec51721025cb42174915aa0227a2489c2890bc25b6a487c4432489243628e84b50b0a463a481c2f32381240633f939883db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369684e899d1b5924ee6d2893aa0df2fbc2958bcca03f1ba43728c6a9b63021c0a74d9182de30a42b486db2d8930a60b7856a927f00641049716924f54cc6c840fb81f6161c6d84925924a249c316901e924b18e4492862d124f18e449f8927069230a25bccb790656532a5bccc29067a2de2835c1a70a21308619e8c209f43071c7d041218242084a49fc331066e24fa7c9cf93055541a631b86431b2d27ae1e489eaa0b331ac1958bf89ea734d4954492992520cacb1f492996f60d0c4944f4b8c9218e439d4279a3aa09e24b3c96727423d2c20e8f52945f150425b857d1ade2346315809e919f23441958337119d2346517834311a13a1e2a28e86a08b0dacb7d44c7898e05b492a5035a9fe0aac15686cf2416542a6c2c5230a5e361280fc331066e24f2806c3832a993ff61c5925e984f190c6134ff985b20ac48ea827e984f192439d4925984e0d244924feba7ce187a7e4c34117553f1e06a8cd68abf0e4c2af4fc389863e72103c207029901b623a806c9f83410437e4fb985ae44727d8d03f1f5d2426a6b89089f5f18aca034fa18b3617327c0c4b70a7e06127aec1c502992426484834917210346068890a99bf3e047ae8faf2e523ee2669c3871eed00960128cdf0a32334a7cec7012d2d3e560d88daa9f27542c1564f87807e054a7c2d63715e93dfe2c496f29efb1bec1c9935c9ef724fc1a18b9a95032c5433d8d148c8b0b649ed46398c8a18dc5408639190d191654086450c723a9a6e3c33d2b4532d619e8bda980b0e642dc4aa1867a3012540c6430c5a191431c894d929a32d24e1c19d063126466028343132118e61c386389277270c6e346a797de0d04550437f897e0dfa31cc6a7074a0b74322860d8c1a2a04306863914fd07ae0f5866c905b073c49d4645905a19144a9c387294d13960a690c709c919164a986449ef30e1ca2b4f77837e0e9a69ac4b90ae21ce4060856a946b12fc2d2929e92db5b7430e48dd822206a246bc96d06861932359c6910d65191640e86430c8a235c51a481d903a0d2c69a88dc903b20744884f758dbe40fcb454f738ac605327b8caab06822ffa7b7c5650e0e1b726c8d6551b2134b637f813289c315f469684df89c2137c1ea862a9a5b15f425d903f0c560f5c2734d218bba1b5c2ed862b09c1010e155804305592ca669685191a4120b64a9882d068e0cf4594864314813db600e82de87bb19541ee4831af6a1382416c83110591f56a9f819b1d010f761ee87d4808f0664023814c9ed705042e646218c3e18842ed83fc9ed31bfc1158d8692a71a9c11586ff0c52361a030c0e300c1250607096128f7b16349c946a780661a9c31e86431282254c1a187bc92831a9c31e86430c823b1c4a049fd93fa33927b3c543043129962ce8a649ecb0bccb754a33946626224b8c97106862f627b1c0650299037e06f8a889ec307bc6574f57a8f62f627aad537138d3cb637f82ef070244bca974f29a99e2ffa353c64100661a9c324875117560d0c763894e8d4f00cc32086a71e4333f419e8bfa8d4f2fec1a18ec713111a76353869d22153c7e1c38f1a8f0712b406a878309a53c6e08383189d8f0e1c08397529d6b0f1c4cc4ea799f60cf45fc4ea1893e32bc997956d2729362e1958d8a9d3b0e0c1b0425586ea5bc42c3815d04a927465268d491cee2744a6281e4949b27440f28a4d06560cd4ba68a34949b079452689d096d71a4494d4a4d96d60d04ba68a4c9d2f14fc3ea4e87839e3a02161c4af058525862cb89609d03127c2ca4e3baffe362a6a2c4450cd134ae30085870b1a34aa619c08d0b02063a4e8c9d12fc92bce1ba90410f2642942c1978102b24fb24e8c9d118660cac5794c3398662742618c2d72ede5342569d1fb2d7d125e16b9336850715cc14143f9892e0fe23ffc5811c75193e01591f28087010c108412385de048a191c19d0645048e0d08362805f351401787ff0c9e19e4569802f0ffe193c33b81231d02488c618832b17453a061c4934f033649b2327c02f0ffe2eac123864e9cf7169c9a74d459a92048c33b92231a351ffe01783a903c918e631c8d448aab1ffc2ad41e983d21552031c28100c539e637b96fc9a7b3524a748d3c8b9f5ebc2e74e358d2e38d2724c127004503c62d180f09c6b4f841fe89388e43066439041e59c6a079246bc34311ad06468a9819094ab29544a74e4581c615fc0e58545032617448958b749c6b5b8c60d832b1719018693d80609c67561c32d4df185024d0a6edc08d2cf1369e034827a826f1b5c09b4d11a27a09fa686c19f25a932de2bf80e30a8a072c391c5cb03420632091c1230e4632b683d95c8950319143168a8098731abc3904c338ce230e252ac34317551c8e656872314aa048c65c8b8d0656212c60d47238246295439186f90722210a391ccb714aa048c68887510e4651346198df11a8227cc5d88ddb259634343f585831b4d37c633c96371a5f1a4c933828b0db21b441b381a10e3530ce61990549a231d4433b8e491a3532de0918cb719722e341958c1b0b42544a65bc123196e2ec42d08d0daa26270265bca5502461d4465b86791a2258da65bca9715d23226145855498671b3cb314be3851653fa58bc2ef071e4a5252ac12314aa19c458b8cb71aa20a2cada8be294ab048c6a48d4719665e1414583312b6a30da45fca55196d) (ReplayFast.packedGroup 6 0x30ba419c8331075079e14481e69bdb37b435580aa89031b9c24050eb8bb21a5cb404b5b8a824a623e5c5d90f95288e3498b5a933b288c4ce8a20a1cb405c3398d6686270c4c2db50e387161c72870c6750ce2289a86dc5d51035400e33b8c429ea354446cd47b98f723d427fbc67118ed3d46553867315151ee633b87b8949f19dc5274f438da25cc47fb866899a316846c14967969a400a0c8c191073a33420c8cf431ea2259a044c0890321299e5338d508abf1bec2af48dd8b520e4c46e50d7833e06640c750978d7a00ba247c48f212d43560d3949aa1a719dc6bf4e29a06638a23acc7591bf542fe6de8d9f0a2a379a85bc62f1bcd035e14480d68a5b366c2968de2a0d32bc44dc815d168d40f62d3927e8083046c020815aa02f378433b8d6aa02316742a184c094a32944540500584c2099435a4f598eee358a6a2d1cf1eb2008a64ec1a71e35159e0cf81a70acd2d6e8e78d4500450b4637d8a8905a204141c9831c95df19c433c8b5a95db1b4c0ca976a8c6731b43198c6a8f7f2bb4338867915dd0a863df82a120792bb657686751939400e6f0867516953fde1478021088d08960cf822481e315c407841e98d2607a27dfc67f27c12b86338867915c13cee32189d091f33cec47c4b05960a19d433c8cfc960b2c143388b0085430a040ac82a09f5b561c7a94f2b897e57b26b1cd750cf62d6269ecd3d0a763fda0f9c1f31ac52bde33b867915ed33467958fbf083e33427a4c44306f130d62c1867f1869257e4c583cd12d51c3e387895e9e8f19ec4fa4f45a56a0ffc01090b693d740cc834863713d52d3633c8671169936fe7a28dbf1e913d168018f45082e401279dcfad0ce223d26f4c19d034a4fb26dfc42308123d1a4dbc6710cf226da262c16b0aea1314222856a9b671b6c6d94c7f9e7641ec6fb4c1f8bbe3d62607d7b90296064a107cc1f041e0dd46078c7e94fb25fc33c89f193e229f4bf84b1d9b7e37a254dc5171b352946491852f152d26ee52895951376405c207901094a3294454d4a97a17e19dc33c8b1c95032a5c5404a5194a24054208900e9377106c20490209297252c4dd50cfa476604283dc6710cee35ea819d03320f6366a862c8451bf142fe596867b1aa942de2ef969ea0f70f241e68d72a0670f2c1e68d5a892340cc24848098cf22022492c92521953cee33986711ae51e2e3c586731e7541ae8688470988319c46204d35ab0e34d2803c6572d961764bd586912d8d3fde4c594e913013fbe00f8571088a1ce27a4cf49081a401a7edd8211315375e21f802296ab35ac2958d5896471b5436d81a320d52c8659186750ce619c45904b2396aa19dc33c8b229b7f03ec6eb85851b7d37a607d8de891f33eb447c470f8cea19e46fb41e19b02078438785851b893eb633a867913113a5e1e583cd16390f7629f8e97076a0f727afc1c7074d3d6e13f860f04e93d660ed8f4f888219ba288c1a70745141e288813d0a0d3d362068fda9e4f3d3c793842d0842109c7a64dedacba4d249dc8dec8edf283c6e88c9f0ede366a7a8c41f08263fda7a7cf271e9e108c20d8f5a9e9f3d4421490168a635a14598853111f53d0623492b50d793cd61e6928a9e4f3cd4793841d083e3d7a793cf59084a40b2248cd511a3612446a04f25837e49f2569c6912f562b4cb654d178d22345a791c6910f95252e1848f231f5a3c9c79240ff9296573407f4f3f8806409279ec28f0c753ce6a6e866e9e6f4cdc2544f35a03640542158f4e8fbb01241ef40b381661f72699c2d322e2016a1e2c403078926ee69989ba9e6708dc13d4d43a0f60e9a695cf351e6e101c79949bb9e723cf2300cd2b0c0226ec6a14f3b8cee262279ccf39080e3cea699cd33083e104c7f44d339a663fba4b3cf3f080e3d0235ec9670d793eb620f840d1f5937b69a493aa8a4b36e46e8858d1bf503fe07f85370a3a25d207fc9830a4a36d207cc0ff01f136ce36c83c49b5312346bd4027804e457207ccdb31bda163407c40ff9b5203fc07c491d879224724b0c7010a86042c4b050b3893e5bfa23ac0e308e942c621f9612a0ef1b943738ce29b0b00bc5d9469584a2096213cc2d90456195c13c82b08c431bec11586950cae188266ec85526ad300633b8b6c85871fac16147ffa13a4f3406587fe978f150c5d3c1c51d010d562a084b706a92e9665e93cd1981146628c852f0a462f1a28ccba70a322e925bad077178e147c5e54b299b0a2ca253dccdd14f50a1e14394fe88eb072c2bd8193010e4b5c23a854526aa2dd20fcd57d180207e455b50a795ae427456d48e991d20d0c55b50978926359a693c02f1a4d42561f587249f4315141fc4a658ade3e82091c38d024518c637c8a648c1b183431847318dda1cc2392c51f0e49421e28f90869a77177469d5061893e4182593c59f164d29de0158a76887f15cc21f4d4b805e352a350c4bb0d412de6380976284b3013c87a421f8c6e087a114c2590451088e0158222850b15cc142421d897e08723fec0b10ff90406160810096572de4b9e497fad365a744bf8535165524de29d8936988b14bc2918c44a11f066c9ad49378a4624da2c8c0710b21333e847835c94f729ec667507d866a41f23ffc3c70ffd420e071857f031936beace8daea0fb53cc5bd507b8346055283cc0d5133941de295851917ad36b60ab80bf02a9)) (q (ReplayFast.packedGroup 6 0x2c8483b82dd13411156847927c86f718e4319436386c618e45418363180244ba1b1cc0106c611541bd8de514221a3429a8d4a8d1b2ffc7ac884505ae37e49ed876d05564e1c6508df50502374c175935702ba333a1bdc36318020dec6b3883306c60dec34682d7177a4d2c42982ab27b61ec414089f7191d1a363468b20906714d468a468d86f60d8c16e8bbd06861da41959749187d0dee600836306f61a3487286730a6a351a346c37b0d1a0b5c4198c0106c611549a5885129a24f6c91d895b045609d2419c37b10661a36590837ba98a0b7460083630d1a0dea41dcac5068623d2346cd3d0d1a14d45d5832b2e9230da346cd3d17de0cacba48c6286f730041b18455269619ec4d9885b1696205c58a8dab2b2e06b42c185870b1223d45a18b390a8238ca1b1c83b06c61a344fa82d706f614e429a8677128e5d244e8437b941a300441d868d08aa256433b8d6b1a26148c6ae837b2b1925665068c010cee2562419c6591065283641d90b286f74a1c341858307ca0dec7638d6893eb2c8441dd4c50d1a20ec29a8a80907719dc55d82dd18022564195974918791a365aa868d107653141b1483b9eb21a364fa934b10a61ec43468b2105ae4f6c155883b050227dea8a91ec93eb1a34a6289f492b30d0c4ac49f585ba43f44d0d74915a91db632b8b6a8d1b115460095712696216c3dd8677102e2eec9c38bb921764aaa22ac68d13ee11543b690b290670b5ca8e476d8c720cac6138c3688ab27dc60089f114a227dc600868d16424394a6882d727b601e41558833050211549a590c488ab214c42d876d0f621fac40b91ed06d60e8c0d585bd08aa35544d089f488ab19cc22a8a0d2e3a36624fbc9f716ab18e479d49f798021a344fb86770ce22d524fbca5118021a3459082d716420d8c33b8671202e4f6c9a58d5913ee324442980d50f3a1faca468c8d8bde0c7a528d0b30d1b44a416e974918021a348978f7f298a27761958c3f0cf62b7a346cc01225244bc7bf868d1802513428989dd02162944b5d926f2476086c0a949dd9802362a346d1312a9e433c600912f1efe19dcac5870510a61db43d887eb226a1a34b5d954d24de0a0403c836b035647b44ee89a1191944d633c867715022a5c4d68e972e3944c6a628ad4a25f0b7431496ae9eff3004a008f7f17de2ffc5de8bab2696123433d885b158a205c9e2926ea25344bc894878b86861e2a897d129068653143b45129a1663dfc893d4c5143d3dfea628aba9a6b151469a933e98033dfc60087b98f7242ce3dd90b2a24b0354bad4f7f98023dfc1a0911f106d3dfe88f8a1f223e2aea600cc01092e2c8499c8c009a230f347bf4c01a24a30043dc8c01224a1eec40e4c01a24a30046888b21224b447c83b90fd143d448633d8ac4a23f071c9374d1185ae447c6888274a23f48eca684f4780ca03ba4d9cf47136543f61a18768a19f0b7432b979c957719e433b8aba98b7566cab54c198ce2296251bd0fd146d300660c8c0118b61ee61a087b898b730646008a590ce255aa494c671125124fe16b94d1127e433a600cc5b092e55ec490cc010cee2482859cbfb0ce62ef2490c90706562482600c3370686300262dcb211833531460c883706820cd45b6867716ed233ea2e88cf0696517a60cd3392165276e572832b03fe30646278c5b13b60bac3c14ad58cf219dcb368ad4a16741dcabd4fef89723fba7e1c5792165131e00b84c6861b007c7e1406da13e01b2160c30d05813d3e2ef8f4e9adf12ec6b74ddb80a25cfa53cc5811bb5227e3d48a788b27035444f45538dda154a160c2c10b25087e373821e8b9f15c42e792a8a22f121c35d50778ed219dc33c97649afb10347764d5f833e063a41dc67110751eee33b87ba86c719dc3388d7c82370a2c08d83630082006c6628b6f0db253f49494b6f888e019a579c36b0cfe5c524add04121ca19cc41d8c6d15e631b45b78dce8a43256c4fa85211abd40de5a588f51366148459c4a8b934e148455f4a1f958a19ec5de4837943e2a2a404c5432a711da641b88090ed13dfe29796089ef71a0c307962e9b8f06ac0af4d05867a591a5cdc5751a0924de6e38f7a9217148c29d8937067a242a538ca7106822e6a054d037067a02a2463d2b7198a18ac2a644e3896e150427140e98aee4c2c07443238df60bbc1c78322821b2eec7bf89be81a713649e680d3021a231a1dec3bd174134162d19352996b1b9c3728cb520ed2a865508d04a22b042c2a18152a2230d0455b50eda9b65a948768a74a21f2af483f8abea18755bc8618230a217099c0aa507d838e5d1a7cec57f2af11d7e0e7810b20fa150c966453f8ebe06da0afc15702be0532074d3250caa12dc29f81131f3a03a2607c149181d440e82d97bca0fb073c2a1810b02a126469a593571321270e96c952f2626270a46fc1bf2e8d036606c88de96df0dd4b78495792ae2dba52cd07d14b128fe5da93cd1771132e26595e9147d43f619a8b6c98735bfc2d08c3894b329641958a448a2314442e5492d925a53ba054d6490a6a5752040c0a901011f962d085cd1a7e07142a5439ba2b21f920dcc2b7073606e287dd683067a14621b1c11b008a056a191c32306c543de29793cc95ab19dc33c8ad4943f19dc33c8a1e8a431484ad950f59ab601ec59850f18c522b4c3204a8b944e19ec54550eda902) (q (ReplayFast.packedGroup 6 0x220c4fbc2d721e6497a441c88315c125a62bc82dd093e1adc69f867f038e144ca2190ca92af255c1958968939f110c6c84883865620d242ecc4513a11946295934b10a6216c42e879d0fd6205c3e289cf067a20345b38885110606c41b785bd219619441cf49cf96d230344e780d5191a5c724fac335065622f24f2c84b058126fe8658c3510c912765d08b81172e09545ca436185164f6c0ad8f4f0116572c24e836092c717543964527972e2e445ca852713790ef667c8cdb077a4b2c6744947893e53e4a9e493d893e1a4468749198baa2432483cabd08a22b0244ccab9157a0f34887489783de5d12427c5790e121b3c345484b8ae6110c84d86cd2f9921160e3926d034e0fa241ac67110690216aa18084906b19e456447d997a652145f047bd838e3f0a3dcc49f0f53110c7154767a4ba539a399c49f14c91b1622180671c5e1b5c718468b870649922d1c9cb17d22fcc12a97bb2de22bcc5c4458b93522b7456b8adb0a4f14ac433932102ea4aaa22acbe9179e11461e690f687bb32ac2c58cbd079a2e92160c677183a0b0433b913106563102160c677183a19dc5b68337120e1eec5fb8aba843b477cbaf4179886e4d12078c45502f21ebc06bc4510cf619cc06b817908aa03c410e82c107ba05e422a884b27b60a2c79082d92b6a0d1c55543dd99fa2c046978d0085830bbc31c817908aa0b0419e834721662b143228a40858333845808cf124ca147c2c49042843b03c422886390ce6035c0bc8455043a0b0419e8bd921662ffc5f787a70dce1bec349851f0a4e1c6a160c6e3067a2f645f787a7128d08764f28ce119fa2e646788c830dce147c382885310b61fac400881720f25c9466a8ceb0ae20b046808d190b060872160c589043903c6228867b0ce6035c0bc80f1058227dc85442c181ae19cc33d845101e205e4160833d1efa2ffa160c0d70ce619ec22880f10c7205e422a833d29062f645c3836f1756148c9a5886510a616343f58be52c0e34d45e640f18c7205e422a89e519c233f45808b991efa27dc6809483068229bc16c888f196633ec29183eb2a4a214c42887eb0fea41e43988cd51a6a33aa06bc0f1067a05e422a83dd17de271c07882c10cf62b1408d8b8708a22d845ff836f2906213c06b445182f21154a2c40d781ae2f921eec2c102f21154a2c83dd29050b060bc80f108aa0cf42288bef0f4e41bc160912101e20cf40bc834714821154a2c8639175624646d58ea719ba2052228c0f1067a05e41a38a4108aa516427c85a2858319cc5fd421dab7e32ca08ec2272c5d03c622a81790582168ca2c86390d064a1c1f2858307ba33c4659848d2b7e14d484288151a021f64078842f19d6114408e40d78a8212dc2b892a9256e087441880dd01ae53722d1c45502f2520a160c45502f22e644f28cd5068624f406a9459068218e453782c109f21d9c678867319fa32cc48c83c919f65074a4644f98a8613e4b17822b0a1113e62a186db03090b0622a81790cf62c0210cc693222505e610c84550cee05e44228639015226840d7802f05820cf44df8bbb176e06c437394e70e0a160c2c2885b1772205c2b885bd092634645e042c188aa211431c867702f208640d787a90ce22bdc664826385b2096e3498962835f02a409681150f5208e40d7833d137e2f145dd8bb703621b8c61241af93c2226444b8cc3171e32fc6558ccd04c65494373858910b2214486088652192539c84288250fea0b14bcf81af223620d434583eb04b60b0427c4219908a19dc2d1817908aa04b42a092870d061ea410c83ff034e128c0cd8021003655bcbb4809104d6090415886bb1641168e4228b6108aa05e465886770f52211431c85a3067a2ed45e28bbb17464d2c3dd8abb10a627d416c87b10fd62e0c155957306de0a0436245a393c232f46618b8f1956333406a83cd0e664d2a0bcc8451efa115433b812d149e15140bc88450c721ee419e8bc517462edc37185230e0a168c4288fad170641043de8bb88f73115433b812d149e15140bc87a9108a18e45c78cbf19561b9c291870510a219c457b8cc90c8a31f47d6891905d61ee49648cc6949f05e422a8677108a18e44d0c9a1067a32f465f8d11195526865da8ba31a222eda2cec9e1197a2e3c65f9125199905e622a8677025a21141ee84550cee05e42c5833d13422ed22c5ccbd0a5e32aa0bcc4550cee21140968543021625843d486390b1616740bc904b2021162e527833d176a2f145dc8ba30b164d2a527c9e1197a2e3c6668cc1149303543e9c7d3269528dea7b8b96941b0fac80743dd87ba1a0a284c10b252a283441f81a707fe1422506c10b252a06640a845a382362aea112c6fb0d2e08ac3e540f181e2168c112940a93ef0bbc0ad9265093a4f6a425cf5910962c824facabb0c8a42ca4d0c52f1745256e2ec968a92b319c41e14905920a0cac610490597260cc45b8484588aa19dc3c447b9998212d465f445588aa1ee442289050682449a482c4550f72115448249478b12372249fc2db2e912416a628836908b115442294c50f7123d647a83410656293a47ac677146d211622a8abb068220da319ca5d0682292222ac3631ffa0d8c22a83630c665f441238b208d1b14d4b2b437b920a0cac1bd4633927e18cc34648338656304a346c9dd143d18ce3198ffd06c5115622a8b208c67) (ReplayFast.packedGroup 6 0x216c3f58825102e0ea44b7832312120f34a42971d01a213624b7c21704d618141f597771e62104c2de43238a9a35bc2008945126e578c48583230d8a219a191c8d70b56408ca338ff283231394066c323019a195c1158191139e15e428cc80b0c7243ec47a88530fd6041c18c858f0ace19c428c8455175d23d6a929486901708ac1c94191864603342a3822b020e23d418c883f1379033619190fb0c72196465a82d913ae0ea4066849f128e19fc20187d904ca09ac42581c510160fa418b85831eba4324065883f0fba06449de8da48323349c0c88cda90170b640e282b107d2022c0d3810712de202c18e496f820e3d723ecc1c5193a0fa2066c3230cb2275c066826504d632d431c90fb07521c1442987eb10a2151c32287d90da60c5c0aa8153032a20fc3ee976d0b560ef480c85ef1fc10ef665a864d163a0cf42ea83bd14f61cb464047d98a8e1f641798105228e36b23ecc3a9047232d431c90fb0e0a214c3f5879d0a8e04541818107080605540a9819b032a0664065883f0fba27bc18e8cdf25fe0b9c300864d060237b46df833d0bde40741de40cd93b61b4c19190fb0cb2275c1d48cb50c721c14428904110a61fac2a380cd020a0c641b581a7251e23d4065896f067a193438a87d91b0925be1de8a7b10ca134c4b749db9eca0c8c32c80cd8a8e0b64066827500ca03bc47ac10711ea0542066c54704e25024066815e93af0c8c4e7c639134319dc4d043238646195c4e5d223037924b62a28d6f125a26f60cc8107045655240aa895780ca584a496c22b2276534c1788fae92531b7c25c843f0c2218ac7244595893e1514a9f819b0b29013604580e507ae01321e2c3d508820f12481d03f12420bcc08280dd208e240a490d03f0dbe008c6ee83d50882100c6d948f583320c62441c57d1e9e0f5422082a508dd137e2be84de87270e4c78d4323a446196407882090416099485e8639035e1bec01783231eca19dc5dd8bb7177e0fac5118725177106be33b81ae86470cf40548cb50c721bec1918f650e0a19dc42989e1197e330c63e8a2310025c9466047bb8ce21d922aec7bb067a2fcc5ee855d179d1eee67a8cd70aba33923c7c4bf1d6913363f5879d103e17c4a5d82fd099a211a319c0250ce214645ee8b9d17e6272c5e7907f03620f1c2de9767090e42245f44519867a279c672907919ad139633b812c804b009419e8b748997341451b41bd8ce219dc3c787ba81b7176434881bd0b02036a0e0d395038202342c092d7125a063a262c4c5183d05a636b91cf02d25db206fc2090416037c3f340db8ca2036c49443b18aea58d471341659e7605920e6c08d29a216040df961082cb07340b2892082cf35bcb484165839a0b040b288cf037e059a0e6c1cd058205944ac88f4839b059416081c924de30640b3c581011a063c0cf942a82cb2b5416081651106160482b81671e4a233a0b3c0e3039257ec0c6819d09c905961608165039a4a441fc836b0a26220c28c83e907625c6c3194165858206fc0b240db82ce036c0c6416585821604b80888324fa0e9c0d384cb12ae18cc1b58d0d02ca4d2c43280cb10a6161cae287eb065619e485349a98cb23d024acc2d71a3924b606095a492534f84335828d0045194607096208c6316044e741658b02110c0b285688b1735f477c4519839a0fa416e81a72271127601094d8858719dc6bc42c19e760b0491182c3298e2564161849d078208545268d1112090b0e16092230586162c195849d05821944a0085790a2618c428c465194822f4a161c2c3195a1942161c85d0585168e2be870887635fe42d188ce858719442c5832b058620d43388ffd14b10b0e2c5832b0ca20b0422d83b10dd219e43828abd156a2b0416188528ca3162c195849d0ce219e460494c51599162e2c58cad0ca1219e2218f528b17162c42ed2230581162e2c5865110ba0b0433c88670ce2317c5708c65182a312c4eb8a5916f6057492f85931a6d219e22d8add159e2b5c55989a915b60354433825f0fd2342456c485d8ca20b042b987090d925bf23dec2eb2661194624e86710cf231e4a628ae48b1712742c58651039e4cdcae48633092e0b745704651995a24b22d1c1cf1f85162e160849d0b16488c526852f10ba483c627458b8582488c24e82c10b1618cc3de8c188b17168c24e849715c2073c1608e810f7a150c2c545a38582127449687bd1251162e4ed8b7e893b168c4f2870b16e627d410285870b160cac19889bd093a194429a8b8c8ca34324432867f06d619e4b8a8ab68b170b0491189e50b462dcc4fa82050b0e292c11c94c70a5642449a58865086e162c1b582911c5e19424fac5a313ea144ca2082c10ce22e9c1e149f5a696214c3f589e50b462dcc1608579288219c41e1849f149a11440e294c70a8a17422d1c2c1244627d42d18c1893eb293c2d189f512af255c29584ca93eb279452785a3269653144fa858b90b6205c42988010fd619e42c54a4f8b460b044678c19039e3a041f485130b0621941b594a6948314bc52645a38b460b04806888305ae0a2c9ed8f4f04163a722d1ca411c76293c4f28a412696220c428904114a20cac33885a294a34d2c429880113ca19c460a8c6518be312c29989d6949f27945208a4d298a293c71d934a949f216c40b885310021fac33c858b0656241a520c2c112d2)))) (q (q (ReplayFast.packedGroup 6 0x4424041416d81d203240128cb50c721c140de808d0ce2157207dc0c9139d03a607482d90192009404586392e6603ec2a3816d088610fc0d7827f1fc601942f783df203506be21f8209098e1f9a0b6c639004a23d442987eb10a2022c2d5902f077a04361778be281f7009447a885b102e19dc2ce833d176e04345e240e98192009465a86390e0a214c42d87eb102e18cc0de40c9a44218e413881af0afa032425c976d08861b140b6824a819318e413880a911ea21448208859104a1f6c0d780e905b208e408a808b05220c0c2d580c9009a09fc13b8057042e089c481903f062e0c5426f814902964f4c07d86b90cfe06e4168833d0c9a402a168ccb50bce180c5508cf30dfa338a0dccfbd1f9e3f4c7f28fdf0b6606e207dc3c70b56121c92984350c022a92064c2710b5618e405488f510a241044298801103e06bc07482d9196a022c0f782090416220c81f87e70c56584c08280c927a605641e385f10d86175455080fb20021c542ab839719d909c607482d901165cca074c63901d2488c0d740e981d20bc40f6c227041207b2074c0e901e2013481f84df0afa00bc13880230d420f540a484a913510136032804c84e30bcc2af40e9837a15f410586fb12421b7c17980dd05a1022e138808b068a115488f80e884e311540458271266e0b6c330427188aa022c13880e908cb24f4066445581d2022c22a8f790689115604580e90c72115427184650cba2d8449f8527ad5229b4a6d8cb114ea0f349a5885310b6207c3f58801102e1764348939908a255cca4686c3019617c417f8d4d147a149a271c10b0a821a0c32e8f7b07f60bc4b0984e30c563e1a22ac08b01d218e422a893f0b1f5aa4b5284679a22536a232c08b051203a222ac08b01d21b7c2d1828887970dac27581278bb227ec9f08f750c56049a144c93f019909c6045865c81d3022c33040d98ce203641a583431489033633b889e8117033404582890cae03a488f818585b218e449b85d50dca13942bc849f128e19fc0c282b11a7e475428982750e0a085cb024185926e1b942ea95e30c7207bc7c089090a5e0f34828870481d3195c2a1830d06ae03a413880f1209e06121abc543039625bcbb4826b2c5d09c6105826504e258bc88a896f01dd0a261448323870e497a144c659011603347b387ba81a7043caa4408b81163de404580cd022219641c397528117033431c8323079632c41ab95e31212153c1e687bb0cae0b6449b830d0baa4d5c429881f0fd617c40f78caf05620aac069808b0512375a1abc0cd0e0204cc066832308aa0b641ab8265195e09ac32b83cb08ca1b343679295034e06649a3815f107e0ffa232c357019a0c8c22a82d904ca0ac404582270796119494a8a87034e1b5c2ef9433268d119622a8357019a0c8c16c8265056211941e58cb10cae2d84500821704d632bc49289e50c724d2c428904110a61fac045810b04720a44179830f2c2642c40b889ef27c2057c33f819b0e12119c4ac83cd279a13642c782ff17cd25666c997bb1b19249665886392a420f34550935710a621643f5882509a2136422984ab01960f940af819b2541163e7ec8fcd1f663f5c7d18fd1056e0e5c0398dda86af2804066832308aa195c5b082d9079632c431c95c32ade58bc1b582e7124a0ac4155808b05022564a9083cd0b1e1f5c3ed87b110b20d5c85a8ca4924b58bc367905512492806066832308aa195c5b082d9079632c465d894d13cb2794105826512b127962ea86392696216441286e302160ac40458959042e089c229860307ca19fc9f0802321aa06da4acc6392ade58bc1b596131f7e432a492c70104ca09c4ab78f6512491156066810b079632c419186390cb208acaa482e70d9e202c82a87090ae60f741dd86710bde11543f8885b12b1115622a833d05fe136466b43bb8ce20eec4298959a69628021ddc79d0fd6115419e83011f8e0eea1eec671117d0f2e911832392b232c419180cd0c7206f432b89e506ff0b0c38288530fd619dc1bf8b1107960f7419e8a3e8b1f042cab7858f04ea015c0d3929f07ca10c24fac67716220f2c2f886c30baa13446ab42c38dc61b9416149e596c203321e5c3cb079a53524acc323019a427c2724323819a1c04078826504e21394ab78f6506462496a04819902bd0c8e0858541250e066c0aa40cd819a27d47dc89f5124a033419189e512b21eea4fac0cd124a02344ac854d13ea5344104820b02ce07324fac9592b9a033449286392bc6488448483cd0f76195c16c8cb5126e32bc38285d503de4142492c0cd124a278616b88de92b303344ac8581011a27844f3c2d72e8207246af49e192b203344de90fb13b627844f2c2d91d4127864ac80cd011a160432c89d78456275a4edc9bd13b60234224811504720a442a390551c7e0e6c70f49db84e609c465749d7820e435c18c49bd81c629e24acc0cd12b224921e5c3cd079632f24b7c6cf241524964e78323a442033606682d70646242e1c383a3032e5d4a476c22b186215346b786ff04561f9c1c3968886473de432c4191832e0eaa068c2d72e91033606680d10cae1eea068c0cd2bc6242c31c8659196a24dc2ea819101a2251c33f8f7d128a4d2c49290c910b20dac2c1882507d2180c10b88ec81a3064406689370baa196465a95e312161eb431c81d10a9a132c382885310b2) (q (ReplayFast.packedGroup 6 0x214c08a806d0cf2179c55f8f8515862b1c09bd03107d6087c24a8605276210c2036c33d196e02a407183c70bd201b466284ab0da604dc33c8f84826f200410481370ada19e42c28abe826f2f5c09b8bf084132f545f38137a15a087c2c195ff0c99018607186a10dfe08ac32b81372dce3d942ee806083a300940dec835030b0cf458241278cae361a06cc02515760cf457b4025804a5314093832301b1049e4a9802481df439c035803f08e1034e129839a8117085cb1e4025811600941a280ef024e034c10582790f75049e09380ef004a0d140c287ba824f03bc3808025068a022c09381bc81a708ac3338da72c26034c3f341bd804a132c4988535068a022c31c89370baa42d4429881f037a24241e686710be21d940f78ff8837b00940b3c677244604b2077c0ef02ce00941a2808b05b21e5c2724167804a1eea077c025068a022c07786ff024f08ac6c387ba81df009407784cb068a022c31c89370baa4d5c429881f0fd615344988677025a059c48487bb079a0b64a4285f11ec2049a0b3c4cb126e03bc4988677025a15341a28d6f080240941f586710eca0b640938db102ce0824657412783a25ddc7e240ef8996574428f8539293d00960458639004a03bc093810b037a150cb54822129b614bc1e68f1120360a243ee804900420fec5464289a18e054a110c6550aee2de41168872837b049c07780250c7206f406682210752149a110c0ef0c7229b40458025024e5aa429a81bd29b603341448853269629d40b6822085130f3429a881f0fd619c4ab984d90d8617c417f87748443088449c869709fa4d62110d6a9037a536c1e68a6d0a6a042c31c8f112036176487589392d2a186c2b18152837b1b7c25b86110cee28bc44f412781de00940de846501de06f4012808b2c5229d4b5286e70c7229b428f85890e0a432443288510cfe0dac3fa84eb0442536c0938288844318e4373870510a21fd437f84ad2e4212041f280f312d906f607796a5004a022c31c82212d5206f423385790dfe15146b78d212b7a08b4270422181de5a9431c96a908ce009431c80ef2d4a1b9c536851f037a1c1442887f52082022c1108a750dfa1624899867f0795088671a81bc81df0094077808b1ed103be01286ff04563d9404580ef0cce1f9c06340ef804a1bfc1158f65011603bc11081cb08ea06f432893e72d1e47648b395de844303bc012822b037a15e428c892d037903be01286ff04563d94045863901de06f411085470c964152110c6ff026e01b4030916f2c9503be01286ff04563d942f9808b052218e418180a9037a272c2a3864b056e3fd411c827b1fc601940ea80ef04423e6c3c0877d21b90ade11586ff011618e40f7820b0fce4f9c7f5968f243e0b9c85886710d2e0eec45f427f8faa03c20d7c4c1034e16fc3679294804b00940d7854304e3167c26041af835e092cb528025011618e4b5484030a460fac812854529b60f347be90ec835f009404581af05b21e5c31c89a1217a00920d7ccb5004a022c31c81af2d4a5aa4291870510a61fac0de824b07d609c4a6d83cd185d09c62a28d6f07e1092e538833d068e290a0d7c1bd0c7206bc87d824b11ea214c3f583dd04e219c4a4289fc84e319c47d4424b9efa00920d7c1af03db082c02641af804a03162a28d6f1f62584c0f64025818a00940d781b9811a16040dbd0d703524a520d7c025018a427c658863916c20dfa0d4c6cf20a905b60b68651032a184a0b6d09f0b52092c2549394818f58bc4ab827a818b009431c80c514da033407d94db0a565aa41e68b6114ea4d2c429881f0fd61144ab984d90d8617c417f90c306d626fcab240c5804a1c040998639011600940b681af037209c45b082d90216031413f82770556019410b8227056e19fc33182cb036e0c5c94a90b1018e06a42c190c915421b9463490b4862f18e41b581a7061e432c1258a872a420c561e68ef0836f06640cd814b2a8d0316012810b02da06bc5b086390372082c06282b70cfe06dc0a689732ade58bc1b58b2321960f945508cbb0dca42d43e083da836f009408582b70cfe066494a956f017606dc858821712e611047a782a50c720b2c0cd92a104960f942358487124a4d2c42c88510fb62094820842f08a60f344ac42cb997625343718c69269509c60128271035e0b2c0858699056e0c547b142b793f64f840db802309860ada18ac10b0332066cb6e80bb25420b4695a83788597022c012816d059620fc3ee81b90c720b440a4883f0fba12a41ff86bd07b90b467f185ef20350b2e1658639004a05b40d781b904e2082c0f7810b0ce222fc168814d12e658bc17390b107750b46105810b03321a649f081b6859700940b6820b0216031641f80c5058706dc15bc1a710c109c60d7802502da0afc22680c7056e0b0c085827102962372161c2bf089a031c83188dc856f16a4260427190c60532125d16707be0ee495041b9804a05b465841af804a05b431c80f103de32c45b082c30e0a214c40f87eb13e905b607480fb8afa4c2a074c0f101074a1c2a081a7033655bc4b99768804b0094041863914da5a9428f8cb50e0a214c3f594db290a5aa2064c3c70dbe3f8c2f884db2a59020e0129223019900960458639019203a40b680fb05b202342c0844902e6009411c829121ae151c7ff8f832012029c1cb82b70596) (ReplayFast.packedGroup 6 0x8ac7b287e7009a025c4ad4271804a41ea116d223045907f60d881fc84af19e48344253804a1c3a125c1050d060fec315422d804a248a10fc4b70a82440c5ad421398162fd45cf8bdf05322e2a0e8cc0b17be588c5f54137a16e350204bc1072095018636f86dd0bc2240a012c025012e19e41098679026e025c03080250c725f1c47e81d1068620d44b48aba83a31da44b488f8826f025c03080250cf204dc0e888fd043e0d0c1238834843f091c47c4137843e0d0c09b41d1804a025c33c821300c218e49a588530fd6074441a8abb2a9e2ae411689072ca626fa116cc1f1586239431c934b10b6205c9108a8b134e12dc85c822d2d99074631c934b10a2214c3718025012e19e4109806106861da447c82dd2a9e1db447388f711d6175439684ab04960744477424b91ce307c47986392696216c40b9221117608b4478858704ae4974955422d8afa18e49a5885b102e26fc4cc886706d60f5c29f854c843f23cc29a88ea8427084c472834b1431084e1a08343119906f61159548826f14e4561409780c2009431c81bd012e073c109820d01e215e433c81371d0e1d7c399821f145a0e2461c9748843f2c3c9a5827f10a61fac44c421380c2025c0e780250426144c129857924fa2c82109c061012e00940de82710c72084c10f824b04f208b210fc6790ce23df43bb827916c5084e03080971efa00940de82710c722584144934b10a61fac1098733043d0a2633c86710eee2d8c21f87b884f3073c16e83e9034e2692138c5450aee094e0e785111e3e041c8854097837a0184012809704a619e4be38a2d12fe19e401286392696214c400827105f209e413f8ac1157a269c5618533156909fe1a08a21144a29244cb42798c720094138820d01e209d625f85a5251d09c69a588530fd619e444c8341133a288406a899684a706f40128097041a036691180f0812f009433c809712fe018401280d905f207e4103424b8cee19e455d8a97163e29244d6422d8cf219c44db8835168a2924597421f8cee19e455d8a9716163a5c0c541d1879a062a06cc0970cf206f408a8061004a18e410f822d03a24d2c06c88532a9e1fac109422d8cf219c431c942507124d3c33f819b07463c7c2af82dd042e08ac1738b3b168a2bbc37384b521b5087e04b8679037a018401286391cf607449a588530fd65d2c109c6790ce226dc41a8b3b20f22cba0e8cb33167e344458d40978cf2009407480972c862c4a04bc02501d219e433881bd022a018431c938703a2084c9a580d905de553c59d8097168903669a58853100219e406c821f05ba08b45a08b3715d61634b82422d8dc62cd4113c76710c9087e33c8671169a1efc59d97251689084e33c867116c62d445a48b3f0eda1c9458d83eb16bd081e78f8387020e5d2411590532dba2a1206cc9b1135621ec4d7887901b107e62d4934e83a31bec1678389269e066c1d18f1f020e157c1138261040e0bcc07880e51a8906f60308387263504de33c8671106a0d0451440d9a696216c40b885120821b8c89985890dfa0ddca7385b72ee655a2036c57f0392038c0c68f9d21ce5b62030c061004a01b433c88e880db009419e83490e310186012806100da19e48888a1c80db0094036806181b200940308137178e06f209bc06101d204dc012863919622d8433c8f85156e2be458483cd2696062c4294137826e009403080e901b218e45b081d083bb202c15f41d199620cf433c89a715862b340d886e32696539c42d8587102e2bf425f81dc826f018406c802501d218e408e8cb10cf206f47c28137156e2be41e6818b10a64d2c9ab8b092c522c0a0c5c81f0fd6134426c86c3272104de33c802501d218e419e8b61159a4d2c42987eb120e18c44df836f156904762a18f6704e10416178811c81d303a407d8a2f05e208b4b1740e9a13e03a2054c67f07b5018631c80a900c2163a064c4c50f5102a603090fb004a18e41298cb50e0a214c3f590fb0cf23e1444c833d15f2521457d4061804a02a410681d100c203242a2827e819302a4b5286e70c725aa4291870500c203640128a6d020a092c32e85d507d6087c392867f2c7229b442d881710a6207c10684b90cf207749cc899903f21b6436880c8820b02a453696a50dce18e438288531002074401280d9020a19e45e48afc820b1bfc2be84b912520bcc0828567063902a60e880d90b2a094c01286390cf23e140548afd026e0cf457f8b03212a2bea09bcac71586425455f40a98cf2094c65a863901521c1442d881710a6207c03080d9022a009418184b903160f1c0ee8b030baa04dc2f841dd867a2b0c4d3886d251d062e0e8806101b2009466280e504f209d410981dd031509e6113843f118d09d62be92b7198a052413d82750d6241aa129c1d101b71bfc115812680c30364012863901c61a840e88061041a5a94b54806d03f2036c125865d080208861f58fdc81b71bfc06d8209af56476468b406d867a0d1c45e406181b2074465b80a901c6045401286390606018465a870510a6207c03681370cf22bd45818afb04122bfa09bc0a9196a1c1442c88250fb619e42f385ef15ea2c0c57d813715fd01b665b80a9196a1c14429881f01c60cf40368679157e3e145618ac7041317541f585f10e4a0f1c6628afc80db0cf465b80a9196a1c1442d881710a21fd442c88250fb6))) (q (ReplayFast.packedGroup 6 0x4d04420807913da322a07ec0252fd10056012804d026e031c13b83cd02fa1754317801517ea37bc37586771ada06e44258a092a96035415f84d6802b018413b8025026e031c0be862f0baa0f342948677045a00545cf8bc3037227340d8884b17d621fc9e6401582fa0094030813704ee031c02683cd0baa18bc294822d0dd619dc16c8047022a0c0c07e82b704721fbc3f888210be209c410081f5043612c425988a1114600541a742b7a79a5c740dc884b140d086e16c81ef05f60bfc65782ab0562136414080790fd21fcc3c9877312f252c432289de81fb062c4348813021613a408a802506060f644538ccb114a03f42f888230fe24f34b8e8d6513f215d49a98583180a1c5207ec1ef05fe03f41588f891f4a086c1ce8f9e845b0b648698c0b1a1606e450b81b12e3a03543f787f310421dcc2f89517030505f613b83cd004a018409b80c7008e379c6818c031bfe14a433b8d770372284c0d8971d0fe61fac3b9881302fa5bcc95581590b064c146ea40c780c204dc0238277004a031c1e68e76818f009473b802507120ee431785d502161c0401285290cf2248c5658b0716ca062c3758869018e0bbc94a836b11b61c541168b46818f2bc47a282eb06de4ccc6918714808f042c115865716f2199cab78065008e031a13bc13716c209da13ec65704f909de026802500c2365466c8d25026e368c15b82bd1c520d9c1058d9f04ee1bac38a886f0372205c4ff96f30362106c2dd42bd804a013403081371b460adc6ca8bd119b2349434d823906ce0a441058d9f0baa18bc37586771ab606e44ff81b104ee1c54434887110de207c3d887c5102e17c41cf85bb03de0bec0fa87550c8a25e464a42b786d60b54b5042778b06161c15e8d8e84170b64115865716f2082c13b4137809a0094a268137056e0f340178cb9176235046988d530dda17ac2f785e506910ade0268061004a0f140268061026e00947148cd906ee36546928d89289a151c2c486ed01b6367c31783eb077504de03083a9026d02a61f586f120fe42343f78583104a02a438d4137804a0134030837f077a151ca2682d907960c5c2ea82b717ea350409b8db51bde062c256940507d61f5c3fb8827086210bc27b83db0c0a02bc3438786856f0184012804d06fe0ef4a2682b7197234c46a9907f0fd21fac820881305950ade012804d00c20dfc1de8547289a0b641e583170baa18bc33b82b71ac2339c5ef8dc50316197c40982cf14065c74b7987ef0fe2160c6c08821251e12ac13842cfa89a151c2c089db1e221c2215bc62f0baa12b4a02907f059e1fbc3f882b718150c5ea268de71a06353c6de8dff0e0641fc43787eb10260c5a1e5c115047217cc37f822b0cae09f47b2806527ce188c8b381071fda3fec7d58319056a47e40cf8fb6877b0ef41e2c3a91b450ef66ca8cd91a4a3624a2685470b121bb406d8d9f0c5e0fac33b8d5b07770e4c4ff81b1258a0dacb5082ef24c90e4e2c0808d13b60a24812437f809a0184a26802506fe0e4c37d8621005e0e24317867915962cf4349818b07d61bc438d87f70b065c821c9c02501b60e4c1dcc679169d0e4e1c48e770cf22cf41678b64871319e45ae437f809a0dde01283678cf22cc21a5d5df0882250453c4349899a204c43482ca863b12a484443179b7a42fc1658dfe861f0354a5d406180c20134012867105cd09fe3f3827e85cf3e9c6d042d1895a5cba167c5290dd60fac2c4908c859716246029132857f1fbc3f882b7904209c2144d1d922de11ba13fc27704f601949f38feb2b7a188c00983b5087509e6085827905a25ef213cc5df105509c62f882fb0d8d01863388271009a00946838c071bd636846a8852900c21964019818b10d21c3c0fe82791c022c5c15d8ca702da376450a93cd02ba03543f9877328b509e6131836b06de4a541778ca684c737f437588db0e2a3764116c583057907f66fe8deb1aa2368429485471b82406c1f59673204901860128deb1aa201346d0852904e208ac0f6880b2c5e570c70086cf0352329c84d8a150f0a3764257806083db08ac37f8d511b8208943e590811c0219fc7e087e881fb08040fa82fb266612c425991e501f9053e29484ad0b1242b2093ce29289a07c480a40dd9faa3f5c2098d2a809b42f402640c583da0312026c04d2e9601340688252809b08b4026812701ba03ec4cf814f09760f1206ec22d244209c4026802505b2037407286df029e12ec0fe86fb10863774187839283fb03940fe80832e2d07f6065810d1fde078433b8ccb1ada27e46bf8d65192606c442041f1892237ac6d48d50829f0374072862b0fce584c4894127a44608ac37f812704e10136911822d029e098c026414fa44609c204bc2ef071e4992026d223009901860ae81f0809b08b40268061043e488401282d9012e33140fe814f05de0a2c1b389ed033a4f3c91d814c83fb082c08d814f8cee35846b68bc31a36324c6bb8d6505d6246204bd77d23be025c8e7802329ba019c3348fef0cfe19dc6b08ccb1ada27e46bf8d1b1aca501428e81fc812f01140a7406185b21bfc11586571eca09dc3f386a12d5d0136116827100c21a842be93d30db612f43f3804d12262a22030c025045a09c42be86a1013e025c32c803308020f5cb0980610b560784814867114cd018625c8f490da2018204bc6df0dfe) (q (ReplayFast.packedGroup 6 0x38c00a80252f5a19848ef81f1094208447cb82ff1fbd05c600a802502e2095e33894e082e3094c00a80252f8e05c4338907b155e37ac50a8e011b4251cc46181fb194e0c7c3cd87a321261fc49658dc10a6609d46ec4171804a094c06780152f8e19c483d8aaf118607ec1428ca705d615f47008a151bd637640ae858704ae1e6c18080cb013e19842d58fe51f76508c0b842578afa424cb0e91550cfe37044fd93e111a1091e1c08f2d1385086e28a8782842b2cc406a89b8837f191c5d840cf802a0d140df94c5019e0094b2f41f98c52183437f96cb20a6361a067c1bf002a0d147bc81f8812f033c04b41f9802a00940f6833f11fd07b633c8a2a83d706acaa241c1a72a4cbc1e38437293906fe01281bf0ce2301c19f8992837f00540128671155d06ce8ec937a835f4b041cc90aa82cf12dc308887281170dac04541118cfe243a026c38702220c6200ac04d002a059c0c1c2dd20f904de0ae8bea825b05748384097812e0c7c0f782b1055601e4140818324d247b204bc79b0f461e4c3b891ed03060a0403c82ac802b025c0268015004a04b40b38cd301d61f440d7883d0a9e04da0d7c7d101d620f42a78e57213620f43e880eb0a9e1db4186954f02e23e2ca62954f04ad059e026802506461c3a05dc83d0a9e02ea096c04d19a6005404b93d90a9203ac01287d11cae04b484d81379c520fd2096c097002a0134012812d026e49f483d927d039a1c3a09bc1bf025b15249ec80eb0fa204b42d597d1048e1c3a096d34f03c23e62089c1130d41025e911809681ff00cc32c854d01fe40ba04bc04d002a00949c380972a5e0654ad84097870e55341c3812d026e5f1404b4137870e497c34c81eb088e00842ef8f3c825b0e1cba98111034a4d3c2d581e1094207c407f854d2055028625c8de90a9a173c418819b00d2028205dc0330cb23e6a04bc6590066153407f84a103e240b2026c015004a025c0f6804d043202ea026c097004a00540b3804d026e036c0d995ab095e251402695e3079a086c31786eb0baa19dc09686790af2127c0d782d9128e0704384867f01d61f4472784d70fde1fa43f88821208209c497d8397173d07b604b8f7d002a251401281ed043609dc0b3804d036656ac2c686f12bc60da41f5850e8367005433b884b0259025e012801503da059c0d9821505de07e41c78701004a025c421870e83f32514026821b03f219e433b81af025a4a4c93286c502b20dacad588db22824c8210ac015004a09dc22682ef004a00544a28677025a19e40d7929324ca1b140ac836b2c4656aa0d9c2b70366009400a821501750ade0d986fb004a00540b381ed04364f6413b804d2bc602a61e680a88367009400a81ed02ce086c4a286eb056e01342ea81f92bc620f405d8677079a04b433c884b2b5612bc0d9933305d62e7a15bc7cf1909059e00a8166849f057485c80cf257656b20d9c5870f9e0dbc38a886910de1ec4127881702ba1eb415b81b30a6e4aaa15bc91711f647b416c8df084ef2f7c4ba833b19cd086e4c78d030676300a0fecd6f2d220f5c07384e683f31f3467b41ed81b604da0d7c8fb15960cec5834137804a005405dc67114d101364b5966519b1005600a804d26720054026849704a5013600a8f7d0176043409b80bb05de013401281af071a4a520d7c367035e19e458c862f16b906beb2f867916322cf45ae83cd095a5014a4285d5057d04de69680bb802a3df409b80bb05b200540f6804d004a07e40fe86290d761e5c35a867f0436150c0d7421bafd218bc10d41fd81760054026802503fa2f1c71481fd002a01341ec84f906ae3bc490541fd804a013400a813703da02ec0fc81fd19722ec46458d531a9e34c454c836f05d6175433b84ad1a36211c4a38869265907f6012804d002a04dc0f680bb03f207f44a3867f0fb2098e10b83cd0436175413186c10c06209c40f87eb0be2521417d8bde84c708b46e2865f109655fc40d422d8a2e0b4210dcd031b7a37fc651836f280a4cd4a4241fd879a434c33b865f1ac235dc5e18c93095a145c2ea966683f333646d18d9f17a232541b786eb0baa0bac33b8d5b093e251c33f92fb10d2211c4258b272afd02ee05d8f7d002902ee01297e3026e07b40fc8025002a01340fe810b0a8641ec2bc82790db602ec284808d21ad07f61e68a3b095a501484086710fd2301c65389631bf907e6026802515cd07b606d880b004a5f8c012804d002a2b9c1e6822b1ece1bfc3e5867f0ce2329c6838dc11c020dbc84086ed266904de00a8f7d004a597c012804d002a094c8038367026e062e5e389228193127c06441379cee04dc33c8b3c826f12b4a028679290a2d743de8af0824f08ac3ec4015802a5d2c00a804d024e07e409b8671004a2b9c01982f9021637f46038deb1aa20b9c6538e010baa19dc294818b05d61bac6bd88692666098c257836b1bb25b747a4417d8392194209bcec70029049e0268025026e19c40934137804a01343388deb004a2b9c17381ec824f00cc32c82e703f903f625083d90a8e049a00ac13716c20052063c6771785018633b8d76802b04dc13b8701009a0094063801519722ec46a08d5300c238a40dc89f3036203544258d390b0e21040998c8a80c300940308137002a354c6a08bb11972031c16c827701fa06e44f981b101aa212c69c84af0b0e) (ReplayFast.packedGroup 6 0x33c098c04d002a0ea46fb40cf802a2aa40678131002a37440af851d13e236e40828a2f1245057e00a8dfb0b0e01346fb8cff03a2283c491858101b637cca8180c11b7204cc01182ef252a0dac9628715035606fc4344023a13e041400a8dfb2a061d6400b8c1f258a008c0d5806501c2057a060d6930ff603020e8c0151bf6161c67f96f3102a204406d87f9208237cca8196930e2a36e41b582d50eb104c600a94ec819f013406780152e9637da067c04d002a37444c58dfb1bee14dc2c3954f193e334c1278a0e809b04c40268341002a033a0dfc7eb100210f20d9cbfd067e262a0b3c16726150136026869b12cd05c600a80e91039013602690e082d70054a4180e9029f54ac66a413399fe2ff45078d9b0676427c4c5404d809a1a6c00a81310cea42a458241318d361c3a026d7c7002a0134067c67515890136067813104560132098c69b002a04c408282f9051e04cc28989f1096e09e2099c1330cea2d62099c69b0066124c3878b210c7642147a783ff0dae2382098c69b0e1e0d0c47c40cf802a124c067851d0cea2d645ab85890c724212095c98d068637ea087c5290b121c0c0a7938510de1fdc3fc849509161bf489987eb102a1a1c96585b901aa43a2067c6751671033633a8b2c818321bc3fc88150595005e00b801f021e130c16140639556161c54e4025a9ba11b200ac0631efa04ac01280150182018c0678131019a03040128015148e2ec4323813317a2033c031812b026205ac2bc849f127a251c33f81c50ba21734086854304c63272099c12b02d6009400a80cf00c60304098813282d70094060928c8263073c937928c82570094b2f80c1825600540608063026219dc44f8579127a19743cb801d0e1104ce2ca80cc8263009400a80c104ad04ae012801502e20306031882d019d020e170974880c700540128063010606fc523408380c6020c00a812b2c521832041c0cf010604cc00a80630c820054314860d0dfe5b2c0d997aa8107020c060813104a60054067806304621902098c0250106018c0988083002a0094974816b14ea29b42c486ed0182018c0678a7314c60dbc17586770bc64c5c44f84ad137a2a520b5c01503e2020e06080cf039256c4041412b802a1902060c0cf025604cc0958015018229d4012891500c605c4098801514da4ba41778025042629ca095c015019e018c0958641004a030448a8a750c52183434896cb1a7607ec140813114e6298c17589790f661e7c18f867701aa227c5178a948257009400a80c114ea245453692e903f604ac14c80cc82630ce43238cb88183020c00a82468107018c00a8641298a005403181f90c81018e03183a90106086c00a8063019e00940f380c105de074417795c302620a2c94996b3219a05ac13841d1a52649940ac816b06d60742060c0150182079c0678277043608c40314277804a03040418b9f002a29d45c5836f03ce086c53680cf0cee2f0c04689bd17be2f440d792c7019606ac9ea41e78182005453a80250106086c06789cd03ce0bbc13b81338e0204ca13bcb9f14da2f7c109c28b24ca496c1b588712265079e01280c1002a29b40418a75171627345cf81e717a2084c13b8bea84270dbc2c3853302ba1f1a0f3c02501820054536808314ea079c5cf8b8b06de273406792870a82138c0d0821324463eb2109cbeb034e05747da41e7973e2e2c1b789cd03622f7c10986ed0b124b1c43492c517a2200433b85132e4a2f0c4338bea8107018c1d480830182005453a821b00c6033c01281e705de04c4145929324ca05640b5836b2ace588c97495c32d664334138c0210bc20abc5b741e78106030400a821b00c6033c0f38231819a02342c090d702164a74ab782f105e60d2c1188a792f560384a6e41e78106030400a8a7514da018c067802525d21bb40f3833914c609c417588690f6225e414096cb155a175442384ad096a2a5454f80e30c2d079e060801525d200940418a75043629b40678677113e26f466c851503ce0704997844319dd079e2438f351971020e10d810d004a0054060891514ea29b40fd80830cee227c42581e70672321466c831b19de0c7ca48853283cf29cc5318a95153e06c406a8587108104ae0f38339190a04ac66c41e794e6298c54a836f27fd020e00a80cf0182086c53a8a6d0cee227c2be82991096020c04f835510e6267c0f34299804a005448a92e905320ce464282ad050a33ba156c2eb0dda057425a91432e4a19fc4018807105e1edc2e99726853316243768a7314c609c40d8836f10d24b1440085132e4a219c54f41fb94da245453a81fb05fe29cc531874b02ba2a7c13bc84b0199086e012821b2cbd09c6539829914c5094e012801502e1086e00a80c103e300940b8c67914560ce458340c180c6009406094c52cbd03066698063019e005401294c507725f1c06082472cee19e449189b916ca2bc4598821502e20c7c5ae87a10f361e8c2ea86eb1042424c39688170be214cc25583c7099226645a34171ad96414c78f412b85d6086a060d2231245021e37f820880c700949468063002a009412b406382e2033c0e495b1019e094c0b880871b86072400a80250ce241ec5578deb1c023684653808d0b0205f496b81fb05d6063c06580c1060205648e7879b21261e4c990835d00c63762043c1c91f3a420c09580872092))))) (q (q (q (ReplayFast.packedGroup 6 0x42c00089610a8600f40268639002a02147be8087039605440b58c8701123ca4065852f0fa5021e082810b0a862f1c09080f0808f00f4026801500fa00f40268015008e321c043867b0f5d021e0268015007a3d5c29186e7000202140318639024e3a9c38288510fea16540a7938d0b060fba042c03d009a00547908675008d020e3738523297e21443fa8859104a18e41f594bd0d0213dc0458606807b018c00080830ebe020c0008063009a00f47be8cd3039e083407883e90b0600547438b29093e56c431c8f71219219fc0438084807b0054041804d007a19d409840838002018c7be81cf2b62081a031c04d002a520c00a804d103a00040c1804d002a28cc00a8675107501360268001002a0384031875f0045018e03186ff0002013407080150046073cad882090105038600a87aa80c70134106801517fa2d5c6dc8aa90cba37cc3068d4903ee100c110404d809a000400a806317fa0054a76818b0e1d03262bb887280c70054026800100c603845fe80151b7253b438780e901923df46fd40c99a920fac3788d9b0a2e04446e880c912450446256858d0e6242343fb83c71c522004a1e921c802f005400b40e18002018c026801517fa3914a764063802a0134000870f17fa36e45078d4929da018c6cd80e101d337cc093892281c3145c06a84ad09a61fa43fa90ad0b060fbc4914063802a01345fe94ed00021654491404d8e1e060c000403d944e0d04562402383662aa2000c03d000200540118fc914fd011e8548b00807b008c000801517560cf41a18cb3129e5d2c0008bac8047000400a8d48802f0daca1387588003005401180010d4e0004011801528d6000400b82dd004600545f783432e92260200bc001009a00546f040018046005402680171e420ea40004017af8e00060118015002e3dc400b8023002a01f40118017002a000441b8341143d00060008017002a008c40e82f902e200f429a8cd30c724d2c42d881710a620043f58015008e2e1c4e3853304ea2f92023c34114c2268c067971d0f1e2a7201eca9306822f3200bc001004614d431c804d002a00f4a418f2902164d2c428885b2082205c031804701d2005c2ba93530b0656fc432939b0f5e0dac33f96dd2731005e00a9483008e3a9c31c85351e524d2c42d881710a24104070801705de4a541b588db011333ac19e8be4802f011c0828017011103863d781f30b0e56fa044c5811a8a038404440e98002008c00a803d2906013431c8f2902d6018c023853500da12fc07482ef2b864a541b58e31219603c433f826123421ad2074c001002a008c31c85351e5205ac03684bf2696216c40b948301d2005c7a280d9268e1ebc2c195be81b315cc221873880db3d549a5885b102e01b43d3811080db0cf406a87d319d5018e0c28bfa807b000403182dd00da195c11590cf04fa00f45bc90fe80db334c036801500c6553c000802301b20d8c0f78d630a6a18e49a5885310b62a5c5d489b30f3a1fac40088171e8a14cc0f984bf268e160cadf830f17790366036801500c60b7400080d92e9204aa06cc2dd004614d431c86e301b212fc21f83ff268e160c11340d98c724d2c42d881710a2410416e80152e920362036c0630002008c29a80e9002a04ac31c899110b6205c428904105ba4e1c036927d068606ac088d2ab17c903660368343138e0c445f2406d92f6261c955925d11b5018e0008023009a00545fd834313120be41034001800204440118063002a1bfc03e82470411018e00a8001004601f429a86390cba01b42a38f1100c6426c1ec901b04920d0412640638b5640bc031834117d901f603e834706822e62036c0230002005440e820d00da0362000c11101b6044401185350c72005428d870510b606bc0008f29029e1c0c7ab40018a8e14d416e81bf002a18e4382885b102e5d24000812b82562ffa0dfc2dd11bd000607588c9206e3e4414e8295053e3e347c79675000106be9c380230c7214d428d870510a21fd400a81af1d4e3ca449d94e710ca0e64670969319d506be011851b022214d431c801505ba553c0af95fb11ae140493e415f8e0a214c400815f1276089a0afcdbb14223284b928dd282632a9c1a08bfa8223013401186390a6a5614382885b102e00546fc8db714a61c0cadf8d99244635c2011c0151bc6008c0af801517fa008c19c833f026200545ab9797036633fc08884bf05f2327c0b38d9b13e206bc1758b5701aa19ec24d831f1ae60f1c3d188171331059e36f857102cd044600a8dfb16ae22c44598db9037e366c381810f0cf621bc6f98d7302221bf20dfc01516ae12e433d82831ae504c6011813102bf00545fe83392f8e33fa098c015004608e41068bfd16ae3744bcb81b31bf60ce42c38cff0262366c4f8815f05f2327c06781af99a6283a067c0d5019d057e2d585471fc104c600a8b570cf6488c6b940cfa50214ca011c01517fa04c400a8aa9019e005401185130a3a14dc4f892a91b72262c2b8824b2615008e00a804d1bee37ec9c38d9b037e33fca76815f1b7212fc01182ef252a38c44914023802a37ec023950319fe1d647a292a10b064b1449181b10046283a0afc1af05fa057a0dfc0151b3601346fb954f193e0bac0af8db90eda553c7a28a3482bf12b4376870310de1b1c37e85d31202248a050c5710142262a067c01517fa) (q (ReplayFast.packedGroup 6 0x1b61938c66808f1824201402388e6112c4264015afba23ea000c001002a011c000801512a6008a026c4932709011e03e87aa807b161c851909c804720740114017ab76147c34f90848003005400b803d008e0004b72857b12de1cfc2a198052529000601e80470002005c00a94c50099011e03680470c7200f400b8001002a020c39f946b0ea2427c10581b90a6a02dc75387af26ae12341e4885310b2216c3f587db102e136421a8dab0196015c6e3408380da2784000406d8106011c00a8001007a005c39f820b1d4e3d54a3586390ea214d49ab885310b61fac40b806d0f5e3e54adf8b990b064a1c05b83c92e3901b600a803d0106011c31c8001002e1cfc105946b0ea214d45b080fb1e5202dc425806c81070c8c0004047808e00f400080151bc6020c01e8015002e1cfc0828d49000206e46b9848d02e604cca31820b1b621c0408680850d262e6c38d8dd10b06583a042c78d0eb2540c9c584ef0b060ec46e8408385b2237a023c03d002a378c507804719fe06c45fe873f002e00046a480831ae6021405b89f11c52022a042c0151a9235cc246820b02ce1a0c9438541043e37448398583061a032c07282930b760a2c40982c9193d020e00a803d0002005c39f820b1bc633fc0d88bfd01f62d8405b89f10f1a0354031884b1ba1018e03192aa808f000401e82d9002a49bca2b954f193e2ff4ba48a0f06d606ac04b898a807b000401e80471f72005c00a811d0e7d011e00b803d008e0054026c73f0a863d9c08280c9061a07140424047809a00f6023803d002a020c0628f20808f005c0238105145e00f4000801513e202840438f2128d6321c249816d002a51ac2c0810b0c723ca484281a90b06161c0de93530111028600b8047020a28bc01e801513e218e40418f2128d6321c05b8f55092602843c681dd1016022475384af0dca530498c885b01aa205c3d385bc814302dca35806d1e564212041c083008f00f400a8a33008e1e2c85940478002005439f82d72f8e011c91181cc808f00540958639008e1b8c39f8a551a7a124c86094bf0b0e216c40b85bd03560e8c1b589bf140a06b44bd408b8ec63e5201ecc7f007a005439f801701161604000808d036d022e00a803d002e1cfc0828a2f016e2ff43b08a0f01aa33fc6f18a0f036235244f884930b7a515440981590fd6134c84e84ab2eda3742042c10b2ed23d1c0a84063a142427201ecc7f00020b5cba48001002e488c0e69223002a378c4c58a0f035a14b446182750edd005e031803d0c72005404280a1002e022c7be878c81171ebc3a885232696214c3f59607217a053a00bc03d002a005c04280a10002018c3a885230dce520c31c8127128e02ec33f8f7d07d61e349a58859104a181c10b87d880c700f431c8015010a028404580630f5e030400a80170f1a1bec01e80a10dce18e428f870510b6205c6a595bf0b06238a060c6e70a3e1c1442d88170b12565c3a84063807a005400b8085014218e404580010522112403186e70a3e1c1442d881710a2410434d95bb2916162489982cb2ee60b14842889d113619f4bcf4085802e5314000403d807a3df400a80c10f1a005400b8db90dda030401e8d4901b637cc1f590bd016e02140888dd11096100c81983d91dce31ea060c017000200f400a8bfd05b2125c88e926f28ae553c4c58a0f03560dac04b8c9e807b005400b8001298a00f4031c3a90f1900f600b80db002e00545fe80011b72531439f8df31a9200546f194c519fe045445888b30a3a043c0608d9b270e374200bc063007a000400b8497002a1d8463f80c58ce61eba05bc14f1b35018e00a80170942018c3a887610142022c24780b70f1a089405087510cb200cc05d83eb0806408205bc6ed0b12430463f408381a2000200bc0171efa02dc01e8001002e15e40468015092e1d440508475010a045411c89d7010502de00a803d0002005c24b8761022a08e405b80c5002a000424b80a110161e3437686ff04563d943a88085021a1f2c083867f20960c6406c836b0e2621a443587eb10aa52fc5fe8a0f1b3655fc06a84d2818b00543a880a1010a3df4041408596522a6a041c0150f1a1d8405d80a10ea200040868015060602140a784ad010502165fe8cff1b36327c2568084816f000401e80c5002f0054000803d002e021c2c0808d05121d4404580a10a3a276c05b854701c21bfc11586231eca176c13f40e1802a028404587510a3a00cc1c983eb01773a9c6f940b7937a0002043c581011a279a042c3eb0d0218d4376946d06de21a443587b10ff220a43a091ed09ee464c05b4017802a018c3a8808b01421d8424992230a8e021400b8225010d005e249851d0e161bb42c485532182005a042c51d0cb200cc04283eb1e7d02867ab8db8811751ac6f140859b2e021467d40879bca28446dd8bff1a02367424993ca810b282c9e58bf880c70004068803d802a1cfc01e804d80020b5c83e404797de26041a18de2807b00f4000801513c21cfa01ec03d002a1cfa01ed7c7007a00540958c7f002a18e45198daf2696216c40b90e50ce6148201ec03d00020b5c07580151192242c05d403d82260004476840105ae5f1c00a803d0c72573428d8a5512e2153432c902507d6377c461828502bd00f600088ed002a0284be385ab03c203fa000c015009a00f403e8063008e) (ReplayFast.packedGroup 6 0x26e04e809b2ee906d60f2807300ee22b40bf88a924b222dc060887704ae225404a88ab05f2224c40184af2c6617544594095915e079410d807700e622b40bf88a924b2200440988070ee6200c3fc87ed095e03041ca8095001a0274038851522861bb4a5c907f29265d9c39884f5080e222c93881b50ef2446488283f3239217ecb19425780ee01cc0f288ad02fe22a492c88070f6e082a10dc07700e6079445788ad02fe22a492c88070f6e160c2c28587115622dcafc8895041750bc445417f83ca22b4039807700e2222c10588b7244221f410d817f0aaa1dac25a90930f2622ac2ac942f0df2160cae08894843722bc0f288ad041622dc03b81ab043640e412f88aa8437082c45b888b100e1edca1795c91129082e0f288af111622b403980772506161c40388050f6e21bca1788950002224c37796f10e220dac33f971501650796459884b0cee229a0b4c001112502ce059888081a3229c33b88b2816719e4459405f80be086c0008165058202cc9108112816700bc29a800102ca19dc1e680b304ae041415d8247279a1fc442d9529011658a4338813280bf00040b280d10c8600040b280d104a6017c089821b0a5619dc9a5825710a61fac228884b048d034600081e48167190c688405f80020b040fc909f02ca094c08a821b020a017c28f85892b764d2c432867f10b6205c05980d12b7e095c93d808902d2091a044c51f2696216c40b85892b7e21443fa95bb10ca0b14371873101125a4c86083e70fbd02ce28f934b10b6205c42887f510a62004add858910ca0b1437184ab0972082c24084f3048e120c8aa908701664aaa02fc00105820594316863d0116017c0d442cb8cee095a164ce551c9e1a9472d40c185920ca419b80c0859304540f0428385060f8a163d223026b044433b810d820e04d45fe40d181a2043209bc13717150b0e8af82b0857f0b6c16b866081bb0374695841f1e990af600e86ba856f2cf40b28b38855f07246a1429f96ee03544ea4299805e14d4ac78224852b0b5c5a9429384a20542142c7dd029909fe030800102ca022a13ecadf02ca2b8a13cc67104ef000463742338c1e08ca13ac92f0002246c138c32b0315036606c818a8153145c054426380022032044c6e7011107660dc81d884af000460e4135800253aa061c0c3281102ee09a80ba84a700041e0424f8002571a126c0012bc1092e0d68c06849300044c24247800217da118d1c71e7108be0158694845b0004aeb422b80021cea0d7c1af155d089e98b88690bca4a9a112cbab000230dc1958d48844308145fa800102ca2fba0c1c7eb1002060a102c0010409087e3388bee843700040b28204842f0dd4b11421380020c9c63b420b89020c1c4324209993600045c2832b182107ee0fd96f515d22c3425242079c4607f677e840d1de107ee0cc859915da1c7a0f3c1e715c5035e22480d683f300040b2809683ef074404b407ba1ea01ecc0c41f3864e2faa0f1c2e90459043e0878b7c8367078c0d941f180ee11ec0b341e780fa31ba0dcc4430ae61c242b986cd1851030608a81b90181078e08a80c08373045404b89f717fa000408a81b883c3025c0e88097000206da0eec84b18c1074600081652af5030600088cf0666000446780c0837f000411741b98cf225720dbcc6f0cf22b8ca628ff68367000446789170c2a24aa0d7c00114b106b65fd8133826606a600083c282d305a49cc418b812e000448b81651221061621b8066830712bc3ff417189564a3a0b6c001188e2f2c1958d9480db2fd40368aa282d71714251416790921ff43c8415fada616aa011d80f2306008a0a8c29b0735053e72c8708826b00040b28c5a826700040b2413182320e6a093c11507350186045806119460e0c0938c030002053c6394121ae2a38bcbd8942d0d3101866f98133180601840008c730652263cafd813080c3284c6018061024e00046398131092e0482030c1351b3e01846ea815d024e00046398de71806164c838836b029f497c098413580c23754093800118e642f46f382551bfe488c6bb84fb0ce637f2030cdf310960182099c6711bf904c61938aac825729acb784127871237ca090c329131d04760008c5a82270004a63411180021e22087c9d901aa3132086d4a91765005e2c4869d002d042e000957a820f0004a2c4105800224145ef95fd18b103fe0a484dd2b4903ee24c92ea81d700043a440e983924ac2073c001046d039663b816518d903861068eaf01bf5e6406f97972cee2b2a06fcaa92f2e2d5a06dc00113a10366000891f000230ec194895481a30004068833d138103460008c1b065632e2065cbaf1aa2000456840c9896a163490a40c5893a111a021c28b05b6010c17a868a8183296cb3e8a468177000452540b7858e2b8a03ac0012a09017e5aa80010d225eac2bf80bb0182017c80382d90d7201d42208caf08b2037a03ac6df2416128a02fc5d9017658a405b81652f5610dc34886df2416025c84f91d911ea18744bb88530da6017c400807516e62414a5683c08183176456980bb82ca02ea05bc165016e02ee32b8a4a816f144c2ec86912f565b2c05d80c1016e1892060c57f01ce20c495486d3026902ee2bf81fd016f078cb5f40a1a082236a04bc001065d022e0008b2a8113147ca7d4085a5261b64033408385b6447203ec1ff16f9))) (q (ReplayFast.packedGroup 6 0x52643178314861f107c77842f188563baa165c04922cd032e06581e10d621ab427486cb05964ad433442cb80c21b2c0f1823703a219a211bcebb1e1a17fc77b41e39c1e38642ff8e2483a3036c36f841f08263b9c01a83b70fba394a065c1d10a86032a0f0c2cb03c2078c13482f10a86000406d86cb0dbe08dc81d802114360ffc35e80130cd50bc60f182dd012d0b2e1208267235507860f081e3800208d20f0c2dd012e07468da95e4812b161c04a41638b0e12bc98b40fd85ea30aa038c16300e1031e06380fc819b033459786791b31033633880cc82db14bc17840c782da031c3388007035105b601786930b421c6a063c007020d00be01780c7000e078c37d94790cee547a063c02f17fa00bc0f180c6805f0134364904d005e001c1658106805f013437c830f005e15e424f87e4805f01340fd86f90dee0c3c36886930cd25de437d973120760784abf806102da00bc71483d907d63fa484090130bfa1fa4379900303a10c3e63f81e3809a1b2482641e18df201343648db90cee41346b041d198de078c6dc416d83a205b41b38d9a83a301340b68bd10df631341938a9502260ca40f0416d800e044a026c04d01fb001c065c05f020d013602680cb0d92426a065c0cb01fa1bdc03081d10df21b4434986692ef2151c1ec802f1c52283207ec6f901f9032e37c8d610cee36e2041c6771ac9013602686f9061e1bdc03086fb010637ac63b8dc11bee376417485d5121a032a041c16d0df255fc18786f700c2074437d86e10da21a4cb988547005e19a481d84372ef20c641f580831fe2409c63383171bc50c6662c8db905d22352041c3eb010642647f88dd118c20c5e2fe83cd05d24cca0b6c30f0dee018437d86f902da36246268d8f1b360ba42ea890d005d013637c830f0dee018437d804d02da36246268d8f05d2366c2ea890d1a49013637c8c750ce2378c3388dd10dee01840e88585009a036a187d2db17fa597c5e881d10dee01843688bfd0baa1be45ef84ad0df62df4370869324ce2e2c17688d3005d0c360db8aa883a31be4a26412d83860702003c00707163dda003c0071ffa02ea003c0070002059405d81d1039e49f414c40078002059400380bb05ba0a62003c00102ca00bc346800102ca595c0968001000e059435d8299835a0876115832b0619001e0008e7902ca407c09682990e0a216c40b8007005e121c2de81ab271202ec1d1836b043a0cac93e80e5061b19d413e4299ae6600ca12dc497017504b673c812c844b1684bcd412d8c52196432e81d1267200040b2812d04be0a62096c007005e0b74be78165203e0e941b5821d1066001c01782dd2f9e059480f83a506d608741958c5d18d64d5c4288793025a275210ecb7717ca271c1108b870a6a0bb40ae97230e0905fe1c5954c800f169c003979b0da640f2003d79b000e087492f817e843b001c65686d10da64a3c078825b03f64d3c0b286f91b06217c202821d27da089210ec20d032a129c1d1826f04da087484b40078df2360c38b80072ef2111436886d3251e03c4656825b03f64d3c0b29387044b47fc11285470cb212844dd425b83f65cc497b825a838303040e042fd8d56399217dc5350a52363a179cbdb00c200041958c54835b20d4562867503590bc629a816c82cf1b2c83a400b8016059a177c00b23cd080e0058202845f002c11742e780164d8216ac00b0ff90966005825885a3002cb8642cf80164e9a162c00b278d0aee00593ba84f3002c39742758016441a138c00b2201095e005872a84ab002c3a9424f8016437a126ca5f029a0052113c5d91e45086ebea8060842715bc2cb8808841737ec5078de304aa327a0f9c37505da1bbc25685892266145411341b7841607cc19a832d036e2e7a105c239000207cc05d8b7c83e708e412681b7847202ec0f994c5126a08e405d8001064e06da0f9c2390176060c0f98327264507ce11c80bb04f107960da80c103c3125c00a4121870a372c09041cd865631720e0c1e104e200520daca9f000207cc63041838496084c0d7417f80ea06cc0e183a700e905a608680d9879a044a068c65701670b74045409d8dde511a04dce571c0a04947234015931657dc7ed809d1306026c4a1818b016607bc00a82db1096116c9ed8caf244625f44ca8275119625ac41e80ce8167488c0c580b304ea0bac06c809d12d6153c41e80d1183e257c24d88cb0b021c2475594991dd9034604e809b128606cc41e896b016609d44c1818b1096116c0e6897d132a033c46540b38136250c80681b2813b026c4a18fdb1316211447f409b849e062a04ac1830382204c93c400b8002026c04a800b067a221204dc00b0662025604a800100160594448832b11110256443800b00020cac44640838b0a40e425a86f107d61474ad74077ada2025a005c1691116002c19288a280e71174049407185160e441b2400d800240ea005c0b3001642f4454800d0f6a082c44a884f01a10036006887d00e601c43b8927111150036459800d0ce222d2006c0b30106002e039807700e2079445680c110ee05fc4549259100e1dcc12b889500160e144459271263621f2005c88b00ee01cc0f288af115a05fc4549259100a21bc45b821b018221dc12b8895012a22ac17c88930dde1c4433f96f106d6200c2579633036a5c54006800b110219e404d85d71071) (q (ReplayFast.packedGroup 6 0x1c1c36f8411081e3c442a3814907ee053c074803500ff0fac045403f81b601b438386df1c7a01fc71b83d9051211b471c83b708260f7c01f8e0280ff036c20e841f1c8609cc701406f800a0a4406d87070dbe038403f82430e9a439c03780ef1c6e38f4714841b01e2303c71f42438522001407081f7046f0c5470641f781b601b438386df03ee38f4209841f1c7238dc14483d883ef090c06d841303320c54752419980da1c1c8ec8f1d08d24f5c049407f81b601fc7858e4321ce1f0c7118f1d061d038614888c101c20b8435788c100f701b436581bb2abd0016148807900f60014460828505c21abcaaf80e18c1a0382002c07b000a0664330865d00da1b2400091fb044d0666148807b00fe038605d80e080ff18a432086b30c1901ee00280790522036c03687070dbe07dc03f8199004a0a241ec807b04620bc470b4231884a107470e407b8dbe1c1c0368079052200140fb807f0332009414483d923b2036c03d8421083a38a478380f10a960524b3c407b85221c1c36f8eeb1dd2109c0e0844f1dda303c0a480f113f201ec728402581b61c1c36f8ef7083a10ac77380251c31066631480db00da1b2c36486df050a08c477384250842386477c82670a8e188c019906113d501fe0fb807900fe06641428efd052e0f1c11b428580da1c1c14491d908065eac252423780da1c1c35884a5051211bc33288b8833301b438386cb0d9209cc1338efd0512100c25286910c3d01fe0fb807901b601b438386df00fe3c2c77e828907b23bc420f8e290836388c07882851e2101fe0fb807901b601b438386df04d209cc03f84710332387470b841b0382115c7148e1f022203c42a380e907ed066606d806d0d964ecc8ec80a3808e19a203fc07900da1c1c36f83d908920a242368e191d4a3ae41db80a3018245dc3ee87350e6e394c877874300fe08f474781991dc107de11c807901b601b438386df07ca08dc02b80a3083210342098417052e1f0c7758f071d5209a41ec854b1d7611b408a91770e6a43bc33281f6852f01b438386df052e1ac417188b90026071c252866525660e9c237854b03460e0c14c429784623bc211bc05507ca01e406d806d0e0e1b7c11b8297057e00c416f8e230462099c7788ebf08120ebc0ea80c103820bbe7888547029217040a1814f1e2a39d405c82e589e20bba16fc7070dbe09cc35882e31172070400984a5267619940d1838308de0a667ae81db0fb90a5e1f280db0e0e1b7c13682731c3a101c70b83d908da0edc3ee8e05006a0fac33280d1117109b606d87070dbe3c2c7118407004a3bc211bc07901b61c1c36f840b082208dc7758e1d004b0f648e38a1b007e009211bc0db082a102c31483e500f201b438386cb0d921b7c1188e171d463bb413385470302171c3118eb71ca2064c74685f902f61dfa118c6cb0dbe0f6450d8459051e19a402e801307063d7a002c07901b601b438386cb0dbe00141ec828904da08dc20c8a1b052e00fc11842979c220a5c706423780f2001411b870700da1b7c1ec82890522036c365866b1e9e19bc1ef8459007e1f0c356870e846f0704000870700da1b7c1ec828901b61b2c3358f4f0cde1f741ef84592cf200fc16087c30d5a08ae33a822a800b01e406d806d0e0e08dc14c828904da102c002429980da1b2c14c826d23b219ba002c23700f2036c383840d053211c415f82971d96001470842bf9d5e0014706429981b61024206829100da1c1c36f8e2901e20a6414b8eab050a383214cc06d0e0e1b7c7648e11050b303c2a5426d9d4a0a5c76242379d460a5c76141f79d7608dc9ba8f0c83db037c75541af924e3d42084c3071859025e10281050b12094a036c10903ee01b40db80bb04922aa404b80db079a06bc71190c71de106be08481b7017607b455440978002025c36590f080db000404b86cb053243c414c824901b606dc05d8aa9079a042413683a10382000427486df057e0f941428035138a01b4b5684d90fde1f6c33c842f1456124c00e81ae850b025c15f83fb0532092406d81b701762aa41e6826d02120e8402b81c10dbe23040d182851de10afe14c826d0382042404b87070d960afc46081a72a1a202400942bf8532036c0db80bb1552042402b87c303db0afc0f64299821207de0e081f705ae0b74000870f00be0a62136c1c1294e0422121c0bb01be3aa2077c70701dd079e1ba8b86821300040d9801d0211078622c83d88213043408486792c55032e7b682e4812f025c32c8097019606ce08681338ce206a2065c25f036607840658061012e079c12981a90d0204ca0f3c1e705ae1c3a0fbc7070a8660220f3c6710305078604b80328367032c0db8aa9021a0b5c04b870e8197032c000827f20b1032e04b80cb06f61b2c36f80c7012e18ec0d986651e32003475f85ff256a3bf20d9c6df018e025c365837881971b7c06380970c5a032c099c6991e31032e04b86df018e000409981650d02094a04bc097019609cc32e40cb812e007406582df12a20704a5381a704864f42065c2dd019604260fb810d0d1e017a065c1e1012e032c13682dd003a01840e0810d0212036c3178eaf1d7e39d418481e681971b2436796b4812f032c04b80cb05ba06ca065c01d01960b74106865d0c1a3abc18ac0bb01bd032e06581e1003a1b7c0898075021a022c13d885f01b6) (ReplayFast.packedGroup 6 0xdc01d8269146100ee01b80230076388a01bc00501b601b401b80590806017477e800100de0b5c15b83eb04fe2d4a037c0db00da01fc082405d80561ab432c4059806e008c002805904e6195c707800103660b5c13e8309060a381c0d18e1480b300dc01180db00da1b2c36486df0c4656f47118ebf00360ed40348ef100a6016416b816880b3000400282e304fa070c18483a7034639d2029c06d0d92089a01bc02300da1b2c364803700a656f44628e2280a728c401540378056008c03686c90806197477e8e2321ce09b435780130196089434c402b804601b401b802b0cba18347118f1900d6006400d824108023afc77e85ff01760182015c0370046036c36f805304d24c34133802b1c4602cc0008a1b1e65014e01b806d080600dc00280db00a600cc393801d00c2190c5a9405380a609cc01b80051dfa3c6475f85ff011609fc14a4053806e008c03686cb0cd247640f180531c46034432c4053804601b48ec8e1901b61b7c208807303c2387201bc06d0d9201ec01b82690f9500de03686c90f9601ec330801d006e00ee0008688806f0834011823680571b2c03681ba804700ac383806d00460a248ec8037054600ea01bc02b00da4764383802305123c7423483fd00f200dc42f8052804700ac011806d23b21b2c05140238dbe0f64036802b23b2015c06d80f10312045405e85470b5a01642528023085608c4775405980da00ac01fd1d92f56100a01bc02b00da1b2c364803711820ff42018021007e129435781bf0c3d00fe015806d006e23048ec86df01b645bc0c480bd0a8e487438382890d5200ee365866e806f01b401591d90e0e00dc0778288806f00dc01d806d0056476402b800501b61b7c1ec80f11e4e04542a385ad0046190400e975880473c1478580231de100de01d806d0056476436f844907b200dc00e86411e0a3c2c2258ef0806f1b7c22483d9041a07dc03c8036807701b401591d90cc25eac32e4037862a0dca015c00501b601b436f8037007600fc77b93b3085610a41ec8efd1df2112433085470d36007435685ad041a3bfc75281f708f200ac040403f807600dc00280db00da1b7c2098417083210347858f071dd619842a583d9003a0454224820d03ee034c754403b806e23040db8058806f001411c805904de09a401f8ea51d7203040e0803b0d62196445c85f3002612940e284491d1e0e6c53b80371c721cd415190ef03ae3b1201dc23900b209bc01f8ea504d23ae40ea80c10056001406d806d0dbe3bdc9d98429015e0f648e38ef900b611242a387350e6e0e6c3ad90ef0efa38e411e90dd1c5a3b8472983d1034600ec41f81871cda3a3c73f8309064100fe11c805904d209bc00280db00da1b7c2098417081a01747548eeb1d76070478383d90182151c224839b007e38b41e885ad0182015c38386df038a3a4c2e693a5048605cc41f405d8472016413780050d62129422480c1073600dc16b81b280b3015c00280db00da1b7c01c83d90892016477e87c3082e118c7888e43024e152a02cc6df07b2112400280db00da10ac21684191df23bdc2a58463022a0e6c71c403980ae02cc0fe400581b601b436586c90dbe0a44002885f041a417ca4c826f04c256f420080dc800b0a44036800500de08e403e8039006e0ff48ec916f0806006c2f980531c06383470b8e1b0126112402e8269008e383c712937500b21e0202ec0db00da1b2c36486cf0dbe1b3471185ed0842387c2a385c12d6e3dbc71082e31cf23d2c292405380da00dc1fe801b22de08e406d86df00a601740788115031202f42a385c7038e109472181991d31071e36f806d01b6062405e85470b8e03c408a8e371d1a066604796b702e60b8c1ca915c831310b42118ef081e3036c03686df06d2152c05eceed084a3c4202ec06d07fa011c9f092f880a700b40158ea2806f00e411c80db00da1c1c36f805304d21ac445c805d0026071c25283a70b5a4acc0d181a70706067c2a5814d183e04543ee80371c72380c2068e36806f1b7c2528c1f0fba5f0406d86cb294a4344b4f817303a600dc70c8ea51d1e193c736403781e2383470b8e211c0e38241d78037017a0b92078c40d1d6e3a8c9d28e8c80a7014c89580dd840e02ce03991fd1c3101ce20584191c2d014e7218e390832380a01cc6cb0d9209cc13380ab0c46014c01c8e4300660b743578727011500e601c807280a71b24365862300a600cc357866880a7036c03687070dbe3abc7218ebf1dfa3c1489591d500a6075406083b31de2102401b82ee8157099c139806d0d961b241fe91d90806008400d861f00d21abc02e80131cf24cec9018383051d01f60378005052201b4383803f015601f413982672f7203c475d8f0b0d961b2477b86230bf202cc019407d81560014037803f0522036c0cc8e1d1dee106420b8f0b1e0e09a403e40ab800a01bc01f829101b603840cc8e9100de0a44002803f01c206640e08269015601f636f806d0a8e01bc1488005007e06640e080db0e0e00040c490d1230e037412194710b9a04340a082c1129601f2121c5c32b9d06260e083f701d219e408640ab81b61c1c0559187303a0abc0c485d12d3250ec10240e180da1c1c8ea89b52f720384078d1d901df3c7423440e184ce09cc06d86cb0d92188c0708efd00660b74045862f0219038613980db00da)))) (q (q (ReplayFast.packedGroup 6 0x108c20b8ee680230974128806f0c1e3aba001c01d0dbe01fc00180a300220f640cb802680533bb47288517025d009e0028ecf03821c1c36f8e8d073a009c728813d0b9608b47764027821a03040db80010dbe00a48ae817300f1004601880110006070400286df093e08b401388d91dad009e36f80110062127c116807f0006028c0e080c1036e065c05580bf027a3bb474a84630ac60e7471f8173004d02ae0088003038200c424f86df032e23640ab40a3804a00140c84003800a036c00181c1184600fa02dc0ad1a6500fe36f816880270a6c09840038062004403f86c90d9a004c28593d1007e13a4002805b1d9e02b406081b7000239ac86c8eb700ba3bcc15c848504e2000c12c405b80264f440e080050dbe416c1da94990fba3d6c0a681c300e900fe06d80050dbe3b640db80c1007e112402d8eef1e3a0ed4a4c8e4102a23ab202dc0c1036e001476c80ad0d361b7c016842500b63c5439e86ab0f323c5c15c82d3072a05a201fc0050dbe0f641a680ab1ddd004e03f80110062004c0518f0f007e3bec36f80db0a8e103424f83d91ddd028e009807f017a3bec8b780a31ddd004e03f80af002602cc73680bd882e036a059d16f1cd6028e21180da802702bc0e0807f002200c436f80a31ce6004c06d8547081a127c1ec8e6a815f01fc0088031000a028c27684f1038200040098ed71df2436475e80fb22921ad2009c6df0a8e121c00287070dbe1b3424f93370b8e036c1ec80130222044c0868ee71d9e3a3448e840323b20e74321935b0aca1d1a051c01d020901fe38386c90dbe1b34710807f1c0e028c70f850b09da023ca2685cb039e0412051c011014600c400286df0a8e127c2e383d91c2e02ae1d58012814701fc00893d10146150c0e040a381b613a470386df0a9e04540518e0b028e128c70284492d7a1d743a180ab1c2e070c0b440ab800a384c36f8f1d076a526470193b51c19028e06d80050dbe06ac1d5814d022604341e682cb1c2d024e0028e130dbe023c274812f1c0a02fcb0a92ed1c060ac4706829b0a62036a047c6df06d101fe7108707038201fc70f808f09d204bc702807d0272382c2e585b10409023e03f81c11c421c1c364808f1c0a01f40d18c990e3e025a047c07f303e070203fc1c10002001438386df027a050470283ab228a04340ce818d00f30b0418d401180f2004403f84e9011e381c70f81c1006a04f4702408f8382001401886bb0d6e004403f808f09d201e40498f07027a00d472a409381b6001401886bb0d6e004403f808f09d201e436486cd0826107c04980090a0e00d472940939dda140c00f408f9ce24f4406d8009083e39aa03fc01100f200c400286b70d761c1c36f804700fe381c70f854b1ed6151a03fc0db0e0e1b7c0b0854b0a8e17340a08e71082639b2008c005006201fc35d86b70022011c03c86df0382023c7108e1f01263862047c1c1000a1aec35b804701b61b7c04784131e0e3c24049c54709e24ce4082408f83821c1c36f8ef90a8e07142e6401f9dce3bac2098e16802300c400286bb00fe195c11c80f327a24ad4047801f00621a6c0028ed51c260044769401f8dbe1c1c002803100fe1aec32b80f327a24ad435b800908d2023c71480c727ca0eb400d801f004213a406d823900a21a6c0498e1d1c42386c03d844b01460ad40738e0e814711dc127825504f21f8421c86790b0e35d2049c6df083e3c24780847d01ce3aec15d8115023203b472a408f800a00c403f86b70d7603cc9e893e50036007c010800909d2195c7758e171d9e3bbc23b808f0576039c75b408f8dbe045408c80ed1ca101fe01880050d76197400286910d6d01e638386c90dbe1b3428985c900f203cc285944c80f7001403f407980f201ea03fca91016a384a03dc7070a26172401886df1c3a01ec03f8e5480f71c1c28985c9000a1adc35d86c90dbe1b3406d883d289a3b74004850680f31c1c28985c90dbe01ec7108e0700f20204702807d1079020636f807f825e13a4a26407d800a04e41d5407b8852036a03cc5af040901ce14f8c4880df01bc0398e0d048a3a6a039c251047501be0028e131d3e08fc759406d800a34740474069ad463aa202ec6190e8a4baa02cc6df0a9e152c2e093d080a700147688ee11d1e215c71c404b800a384c2118ece80931c1c06d818922de5fbc2748049025e053a01dc0051e6d00de1d581b2806300740d9402b8096001436f820d093a08441f084630585009636f810d0226008e1e680da803b0014a6140138dbe043408983cf02210016383806d01b6008c01580370c5200ec002801307fa45bc00e8e1704621abc252828904f60a9c42f401d8076004c00e80ab05ae00ac357803701b606a431f810c803b417c009806d22de100c8ec83e5000a00dc01180db0e0e1b7c234801d2fee3aa42f68e2900a63d2a00ec06d00260ff400d806920be45bc002803701b61c1c36f8427083a3bb475b8ea30a8e05240a581430b9a394473581a7077e3b7a009c005007600dc314802b00461b2c36486230066007435780131c323bdc0708024802700dc019803b05ba01ba002c03b006e00ac011800501b601b436f916b04ce098470c80b31c1a104420a83d9238e030470e8e1f0892118c00985c71c0616b4705803124623cbc0b985631c0900ee01b802b0c1a1a4432040378056) (q (ReplayFast.packedGroup 6 0x52c1d5810d00be036c01f81430002002402e8eb71d9e3a34735839d061230b2005c1c10006001436486df0d9a002ca26822d074a0eac0d3813f0a15002e005805f003a0432005c0051dae0704001800b00ca0004007801d00220034b15829d1d55004600181c10016019406d86df007e0434776867107b20f7c78e81a9011a118c77c883f057a395c3a7803507d60182007c0050382000c005806501b61b2c36486df1c7e003c158905d12e63c4400e803f021a3bb431791670c460182007c0051dae0004001800d1d560a6c565962b05fe0eac8368e56801b036c36f885f07be3bb400e803e801706dc00180050dbe439c88680bb05625ab40f6400980061b7cbfa40038006002c0d280088017003c00580db001a105c21184290062007c24f8ef68013003c00580db001a144c0018031001217140088155011d004600580db001a108c36f800f0062002424f83d91cd6000c025842d00921aac77982b9024a02b428986c909d2165c4078ee908fe0aec13a822f1d6e0c0c75190050465002600286bb0d6e002476e400f8016036c00685130dbe000c20b800f107a054c00580db001a10b436485130dbe51343668003082e003c286804902da20f401881b7045a0554b5681c9107e50ca007c0810dbe20f4a2685050026394a006c00b00621b7c007800d1c0e024c008849f01023814009c07d045900460068e070016036c00180310dbe0f6470b84091c3247d44b297aa801b0034007c00b01b600c400286bb0d6e3874207841b1c32002470b400d81e6002c28981c102aa000c36f85c5236a5132005c0db00060014005800d1c2e60ac01f400d8016000c00681a51c0d003636f83d90016387c0138e1900aa00147098011002600840158463008a38b470e83df00f600b400782b50566383c0068e10801f383470d84730472001470980310d3600e40238e11001e1e64173404780061b3cb6281da807308e4018869b0522093a016c6df008a0f7c1ec80130472471c001885f04ca02341528e0f0182069c2b18e111c2a485c702402b8042002c008801304721b7c1ec800500621b2c01580a50d6d00ae70186df07b211240028e1300621a6c38386ab08da0edca4c8e0d10ea0acc3328e108043002c36f83d91c3e009c70c8055000a384c00180310d361aec711845908c6386c70181a708f6029c1688e148027183432e8e228023002c00981b70021004e2f986df07b20014709803108c6011471686bb0d6e38741ef8e1b0cae182c03d8473093a383c1678e0c80231b7c1ec8449001600c400280112932223c24e40119c06001470980310d36383443a82b90d223892005c003000a1b7c0058021004e3b5c77683d91e3a0ed482d91eb089238fc3ee94991ce6395c00880131d55009e00180258062001427e802b0b821aec02386b68043002c06d8003000a1b7c20f802700423b5c27e85c10a8d008600580db083e009c2128003006202b4010849f00563c443558f13057200e42828e73004a4ad430787871d790096001800b01b6107c01380310042127c01584251e2200e42828e7309d21aac78982b9015a00b434d86df1e0600941ca80530cba0ffc11c805b022a0464a6f809a80a711fc00185f30c1e3af4080804f834e3b9201cc0310d56000c24f87070d921b3420191d90cae057c87182fd2a0900ae36f84fd0a8d009e0018031000a1aec35b8f0709fa011a010c6df01b640cc0638425005a000c00580310d3605ac0138f111d2a1aac0108f12804f1c1c36697d309fa17040af400b81b6000c018869b000a1b7c00583d90072007c20f802d081a3bdc768816b0d563a3c77f8021857208a200fc0db0dbe0f6401380032e6a007a005c0db00061b7c00580270042107c2068ef70b82153c002840d1da200c401c841f1dee1aac77f82b9022a1a6c0db8005081a3b44016805b072a00fa010c0db004e00e436f80030062001400f8ecf1dce170405686ab0a8e153c77984e909fe045415c84831cd64c1c0d08e7c8017112400180050dbe002c77c8ed100421704231854f1c720454015839b05220a6c1e98ea480570014768823904a200ac7524021800a3b4436f8707000600c435d86b71dee013c2a3854f09d213fc08a8e6d00a611b477a804508e60f7c010806905763ae2034c60b01cd014e36f854709d2074477b404f800a3b4436f80db0006170c747804f1dea0edc71687dd293238e47298069034e05ec1288052809f000c2e18e8f0b5a3bdc01880051da202b4224804f0d3611cc83387e305aa069c770400b8dbe013c06d80030062104c20c806f00f2127c2e1807f07a23c0423d800b01463aa2005ce93000a3b5400180310d36127411c800a81473a4c0028ed5009e000c018869b04a2002e00581a71dc501fe74980051daa000c36f83b71c5a1f74a4c8e3d1caa3aa40d3812902f6088c77140798dbe036c209841900de112400180050a8e153c27f811500f23b54738807f1e020edc71694991c7a0a4c754407f81b6104c0028ed500621adc35d811509d21b7c383843708f611b402283df0042028c305807e8147001476a811509d2039c03fc2bb1d7501e606d8413083201bc23180030dbe153c2a384ff238e1c1c0d0819b2d0e3dca037c00300621c1c36486cd1e0e3c4424f845900de057c0d2850c80df00c435580030d92069c38e40278b16) (ReplayFast.packedGroup 6 0xb740098165298a02ec5bb80db00324ce40854019958a088416e800717fe1db45fc8637216a214442d9041102e19ec5de801900124aac92e96f0803306e40f389be802714ec29a818b266e0882004c0090002091c009816518b9004e00081652cb100266e8808300064154004401180064152007c67f0d02086a004c009048d003614384e080130004004400b80064132004c009001a19c46e84009801237641608dce80130024005800d140e31846e88d8f05d203540078dcd0cf22d1c06d82fb079a5c7424d81b50fe607bc04c877303d65aea007c1e52cb50036006800880170024005800d85820732005cdd12446020a004cbeb05822f92002c28d05ea53f407e400381b6000c28986df003a08b408985172fd60412001c003001a004c00580050012000c35b80db001a1b7c36581c1027e0eac01f8eed014a0f62004c00d0006001400880db001e00240e0813f02860eac01f8eec8023003400180110027050c0e040118016000c00286cb0d923c4c00c8ed6801b002c00180050d961b240068f131dae004400980199e2200cc351861d0c3e00244b98eed1d5617b407540138022036c0068e73000a3b5c0058f1300061b3c330800f0cb209ac0de80091d7a3bb40e08309007e00ec07286a51e0d004606d800b001a3c4c0028ed7057239cc001869b0d6a1adc82e8eab003208e41358ebd0382507c03291230f2a272471f81031dda00fc1ca82cd00d90036008800b000a004c00686b5003e002caaf80050d6a000c38386df01b600cc78c8e751db63c2c77e82b908f2014435280b5080e3bc41ec91c723ae112407f8e99029e045c05c82791d0a0b1200fc5c10951003600980110016000c00287070dbe036c007869b0d6e41740c0973500b200640a5823904d6019493e801f07be008422e8193001a00fc751402180161b2c334401f80164f82007c00b001d004e01280118382002c00280130d6a0044001801f02963c4c76b8f110d4600ec0d4401f8016001435a803680270704001905d003209ac0058005022a019400f80131d3e3ac47558e611d5a3a6c72682b920ca0c2424280271d05007e00586c90e36000c00287070d9a05140a483ab0a163c3c2e580968027000c008905d00320194135823901b6007c0818013029639cc7768e571d7a0c2401f839521f1004e008800320ba0064032801f02060454009826b01b6002c364871b000a0eac010808b007e094c7798eb71cd63944746868505720c24013c0b10405007e001905d0032004c32c869b04d608e400580050e0e1b7c00f90650756064c00683d922ce44dc9e88546801b036c010800d007e38da010c005007e3b3a006c00b000a003415c8d1f1d81003643a844901ae003200fc00320ba006400986590d3608e400580051e263b5c7398f0f1c7e0ae424280510b21006606d800321ce01ac8638019000a0ac400081b70176092452d8aa901be06fc69440138006004400586cb0d921b3c13581bd0cae189c0e083e50012129401d800300ae18a4008848701b610cc3ed885900161b2438d86df007e044c1298eb71cd65f0c9a5830903b900460058003000a1adc008801309d207040a58149075600d416481a88023004400580050d6e1b2438d87070d961b3c3668f131dae142c2e48f0f1e0e3be435280f923b23dba008c00b07ca4f44008955f003e3c4c7398f0f1e2213c42fa82f2803f0f949e8801380061c1c36f854b164a151a008c3e50016001435b800f80061b24330826b02cd002e33f800300ae001438386df0002070406d800b266e00fc0868113001e031c29782530c860b049a590c9039621642c187db2d9e1732007c1c100060014005933701b600fc38380110396004c0a4813b0ba2172c0d3800f020606840c740138016070400881cb000a4cdc00180db007e1c1c92080130286007c2e681031a1a003a00fc1c1001600440e589e28027002c0e0801103961c1c391401180161b7c00281c1266e044c001807500ca036c00086c90d9a00448e391670ac6004c832813f0a1a041428b8e571df239cc08784f1060e013c787401380221b7c00181c1000a002c99b807500ca0f7c1db80010e0e007c18d810f13a600842e581a700263b32010c6df000a0704005933702260c9408680db007e19fc36485130a86041483f87e92082532460580a906fa018200fc6df00060704002800b266e01d4032801107be0eb48e3856322ce00340008113021a036c01f85ad1c9e392c72980b1073a01546168b9f13d20ba400f85130a86050c24d81051c8e08040fa80f7023e1dec12b401f800a07040059337021a3a04099401180161b7c00281c1266e044c001807500ca036c01f87071d9e0044746839d063639440c0813b0b96069c007401181b60044001400d8006070403a80650dbe044c06d803f07b248ec71b800d1d1a0046832906d005100360028ecf0006070403a80650dbe0e7418d89e91ca205dca288e7c80171b7c0058547000607040a1800d27a2160c002814b0756043406d82050ce206a402f807500ca00fc2898001034e5f14129800f07be0edc00f8ecd1cce3a241cc80111859007e0d48075036e00040098c2d114200447368e691cde07c472f4013872e0e7474540118006001451c8307061609ac267400f800200147678e8d1cd63b7c1ce8108801b00140e080030016))) (q (ReplayFast.packedGroup 6 0x26c005828b2069026ea6282d900e9011e33b8046800f001cbfd400d800e0032002c0070009026600381dc812f001cb564093800e0932047c0070305022e00381368113001c05b4061800e0182043c007042902160038c7e8107001c3874081800e248a03fc007091101f60038dc080f7001c64b4079800e2f7a03bc007190901ce0038d5a80df001c621406d800e2f0a035c0071ac101a60038cca80cb001c6b64063800e27e202fc007142901760038b9e80b7001c5c54059800e2df202bc00717a101560038b3080a7001c5a74051800e2c1a027c00716c9012e0038dea8093001c7004047800e35fa022c0071951010e0038c92807f001c578403d800e329a01dc007182d00e60038c94806f001c6054035800e2b8a019c00718ed00c600389e8805f001c4ef402d800e2cf2015c007159500a600389cc804f001c52d4021800e368200fc583002b0aa400440078002001a007c565001100360009588800b0014009802119fe00140e092cf000a008467f8bfd0382073c5078d9b002a00cc0174005838200a46f18bfd000a327c6fd800f1b72007c004800d055a283a006cde3001e36e400f8009004e00349108d9a801b001464f8bfd005237ec28a80cf001a283a013c01f0012378c0148dfb001e36e42c48005193e008467f800118de085c394820b02b221bc0e490831866205c6cd81af062635ca00fc00f1b72378c5fe8005193e00a46fd801f141e4e1c6cd93ff06ea09da007c029000a0004637800f0416002400ac84b002900968a89780802b008467f8923298a31fa007c005193e00a46fd8c6f06ea1bbc6f18bfd05d6007c84f80091b36058cb7884af0ba621a43d8880123da4d1414084370cdd001600281b90059001600a802b004233fc17c8c6f001200a46fd8031000a2ac400780270049003e6cd84af0052378c5fe82e91bf61bbc6fb870f0516003c38888691002211c9a285d3030900c6015802119fe150c0e792b3004233fc0198579126500ae0188a0f005600a46fd8db90dda008467f870f124606e4012800b24460024292836b1bc606bcb118a8f02ea4b12018c00d00572ff46dc802119fe00a40008c6f05d200c42928035005642f45078d9b01ea00cc4c5403580120a2c0148dfb0dda378c01a867f0cda10dc93385d3019100d625a86fd228621a40ac880102f20212018c6c5005900be004870f1246127c1f485791d02160c2898819086e2522014c10d00621c3c014802f1bc60704019c497061900be018802f109631fa017cbfd193e0bac01880090066283c0ae8c7f2446366c0178593208a0d62019c031002231fa018c17f061900b60108cff003e00b449182db05163e4a00ac0c1002900b638786c518fd00ae0db8fb9155100360088922800b37ec558802b18de1bbc002800d102241048528af30e2100164918005145d00ae0919286801b37ec5588de3001213a49108001141e31bc06d820b005600b44c59583001a0bd4517402d8a6e0c42015c0db1ae604d424685bb035631fc93e804280530e14096926d0241009e1c18cfe804b55341864021872a0432001c00303d1007e00192b8803b000c0ef401980061c2200bc5730011004e001920a800f004c02f82c1000e005c03b801300be005c0fd80db0c860b0400381130a5e0f340fc8253039619dc9a588530fd6044431889bf2456083c33c84ad0eae533426a401781b6004c32180070012005c06381130a5e11443f8885b2696094a00bc85d0027041c003c1650216007c00c80070b360fb2003c025002600741958165000e31c46318c530b12005c07283410042295a00ec01f003212e400e8573013e0d541ea8282804b007c00c84b9003a144c6b792b705064aa200cc01f02ca036c00c816d04262ca200cc0130656007c0b28019003a004c56f834114ae009c16e80250b0615cc2218569033e16d2013c165045500960b280130682295c00e801f00421ccc631402185ba001c0b28c7100420dac2da40218dc621949c58629222d007e0b2801f0026001c06d80090042009c0b680252aea1b8c2c390c100523124072807300c642ec08e40298656004a013c019003a004c0e780290a863a040134029803a073c00f8165004200640098b2900520cac03940298af200240b28027093e0fa42c18949086e315ca9d402782ca0872010d2230039007e00980db003e427c7d080bb2bf60084004832b02ca001c63880e518a6318c324808880433e740718cc508be03a432d401f8176004c0b280072aea0594afd80db1e96000cafd80db003e00742c0817d039200649a588530fd620049058967019a10f400484c507be0c7200fc51307f205b200ec165003227740094019802600640b2832b187e19cc010401982ca042c5fb80130032007400f80db02da001c0b28025065631c40728c49053e1b8c3248493218200f498c858302e20022012c16528d1007e0b28019002651a40b280db003e1b8c9c380090b0e4304010d4c501d5007e00381652aea004a00ec01302ca02ec085832b2bf6021c61f867301c900660b2825b0215004e001816501b62ddc37480bb00262fec00c94bf10a61fac00e801f092e482c85e8c7b0316271c5e6899b0011007e0b28bfb16ee1ba400c94bf05ae216c40b821f092642bc2de401d802606b200cc53b0a6a14bc0c58221259e2f32009c0bb01b6) (q (ReplayFast.packedGroup 5 0x6e00b846c800f06cc0038013051638bc93283650db61b5417b802b003606540ce8057006e3d3c00e8092806f3e4c2a882d90939006e1b0815b0032006c01b402b8366001c932801300560d84020402b80ba030a00dc09100361542013c043014a0204014805d004e01ac043402780ba00ac04180510032005c02e8029000201a40138a7d095e0ba400184d30fe655343d2836b060200140ff85ef009e04ac02940278032005c014800100de0c54013406f80ba1e8c3f8909d036e025a028c00100a201a6035803480a3001433c805100510176911808501360202013c301036e0ba4013403180c21bc402e908c801b00340184051864a0142032c0010069010e0088013010100ae0358054802701c4009804300560062021c04300220a2c1b280070109010e02180110109011e02d80948087056402394c50022028c032806900860dc4b16806e808f0014008804680df4884039406da12641042ec804b00fa01b421b866906fa19fc37e804880db012c81c807c80bb0fac06d405b8a52036a004c56b00110166221800880af05bc00440378ac20022015c575001100a603c809d005602a4005805d000600dc014822100de000403a805905b250dc43487b100da016c150805680db001c4f6801908c238ba014c029000a19dc008806c80af0024031824b0116015c04ed4c5005700ac035c6790009015e02d8057100e1edc896806a80af016c02e809f05020274336843724b20b1c02b409f80b60dbc031824b06b61edc43880a7013e1c542c38221001602a6002867700d9027e35f870d013d029e1b7944525f61afc0308e630ab5027633f809d00d5027e2ab8807100a1edc43787c880f3018c125406f8b06161c2c48009055201e2035c00100b1018e3388004809b03548554043800201ba006c32504c5000e0028003008619e40064003800232b400140438002018a001c06300060764040400380c61a4c0218f430005010e021804c80c7018c02182d9262a01ac026ce5d24460132035c04309450036006802a80c758a411a809f2c520184349820d062a39743688669256a183432e8fdd1f9617fc7f340438d26010c7e185a10e41010e00280a5298a3df466880610baa004c10c80a303f60024036806b191201a4031806f096a010c17486f502ba0db43d98358814b002c04040a38cee0012003c0072446069c05192212a16046a051c0070516488c4f6815b29fe0b6436c835f0cde4fb40624007800e026ea628134800f004400280db03720024145809b298a5b2c030862f0baa0364051836103de17c441187f128a6001cb6a40a3a98a044a003c0070441027ea6280748137) (ReplayFast.packedGroup 4 0x5d000204d40008081298a0212000c0290026003c00494c5000e0d44001800100fe002c0028205022608b40088023001a5c7406793ff0fd20264082904121160052009c00f0012531400182528013002c003800f0006001433c8055009e25fc029802300265eac03085d50dd6006400b801b18a24ccc01684ab002a00242c1815900020d440448035004a194a00dc2ed00c9006637584af0b0e4f34999960d0fd20d4c0504013886e527402c40078016001433c8007004e00fa003c001001e53140038013002200ba009c003001e531400380390412016c01d80050046011403f812b00ee00dc00f853c801f001403180210106008c0d9800b00520074007803d0026000402f803305d2126c44b808e801f018c00280830366002c00e804b0052008401180030092006402f8047011a016400d84870062012c02483750dde003c00f938a80330bacb8e849b0fd2000404781ef0f2600cc16b97b305020aaa001c063000606a40018063000a0084005801d0046006412f802a806f001c03d804500ee00e410481b1009a00a2007c059002e012403e804b03e600f40338e2f0dae069c0074031800200ca015c04b00fa161483f87e900da00c200ec04b00b6008200cc0170031)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40118 : (runProg 6 (evenMask 217) (s40118,get4 s40118 0) p40118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h79 h90 h94 h100 h114 h117 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40118 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7730,(R u1 Z4 1)⟩,⟨Z884,Z5022,Z884,Z884⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5409 u90 90),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2634,(R Z5872 u124 124),Z2634,Z2634⟩⟩,⟨⟨Z270,(R Z4247 u124 124),Z270,Z270⟩,⟨Z1023,(R Z5133 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z5513,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2830,Z6286,Z2830,Z2830⟩⟩,⟨⟨(R Z519 u15 15),(R Z4785 u90 90),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5241 u114 114),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2223,(R Z5642 u114 114),Z2223,Z2223⟩,⟨(R u121 Z3060 121),Z6654,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4883 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1580,(R Z5327 u90 90),Z1580,Z1580⟩,⟨(R u126 Z2394 126),Z5753,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,Z7031,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,Z7825,(R u65 Z33 65)⟩,⟨Z941,Z5063,Z941,Z941⟩,⟨Z1832,Z5434,Z1832,Z1832⟩,⟨Z2662,Z6018,Z2662,Z2662⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4461 u124 124),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1103,(R Z5172 u114 114),Z1103,Z1103⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5576 u114 114),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2884,Z6366,Z2884,Z2884⟩⟩,⟨⟨Z553,Z4802,Z553,Z553⟩,⟨(R Z1392 u92 92),(R Z5262 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2249,(R (R Z5666 u100 100) u114 114),Z2249,Z2249⟩,⟨(R (R Z3261 u125 125) u128 128),Z6749,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4912,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1640,(R Z5351 u90 90),Z1640,Z1640⟩,⟨(R u79 Z2437 79),(R Z5786 u124 124),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3568,Z7198,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,(R (R Z5082 u90 90) u114 114),Z974,Z974⟩,⟨(R u117 Z1903 117),Z5461,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2679,Z6090,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z418 65),(R Z4739 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),(R Z5200 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),Z5600,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),Z6446,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z579,Z4835,Z579,Z579⟩,⟨(R u28 Z1409 28),Z5285,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2272,(R (R Z5691 u100 100) u124 124),Z2272,Z2272⟩,⟨Z3372,Z6832,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z788 79),(R Z4943 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u65 Z1701 65),(R Z5370 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2485,(R Z5814 u124 124),Z2485,Z2485⟩,⟨Z3613,Z7463,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z165,Z3868,Z165,Z165⟩,⟨Z997,(R Z5109 u114 114),Z997,Z997⟩,⟨Z1959,(R Z5486 u124 124),Z1959,Z1959⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6178,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z477,(R Z4766 u124 124),Z477,Z477⟩,⟨(R (R Z1231 u72 72) u87 87),Z5219,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2185,(R Z5619 u114 114),Z2185,Z2185⟩,⟨Z3018,Z6574,Z3018,Z3018⟩⟩,⟨⟨(R Z621 u15 15),Z4859,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5310 u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2330,(R Z5723 u124 124),Z2330,Z2330⟩,⟨Z3427,Z6884,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z847 65),Z4980,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1763 u114 114),(R Z5389 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5840 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3670,Z7561,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,Z7792,(R u1 Z12 1)⟩,⟨Z891,(R Z5040 u124 124),Z891,Z891⟩,⟨Z1820,(R Z5416 u90 90),Z1820,Z1820⟩,⟨Z2645,Z5966,Z2645,Z2645⟩⟩,⟨⟨Z291,(R (R Z4291 u90 90) u114 114),Z291,Z291⟩,⟨(R u117 Z1056 117),Z5138,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2031,(R (R Z5526 u100 100) u114 114),Z2031,Z2031⟩,⟨(R Z2846 u53 53),Z6306,(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4789 u90 90),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u28 Z1349 28),Z5246,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2237,Z5651,Z2237,Z2237⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z6678,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z689,(R Z4891 u114 114),Z689,Z689⟩,⟨Z1586,(R Z5337 u90 90),Z1586,Z1586⟩,⟨Z2407,(R Z5759 u124 124),Z2407,Z2407⟩,⟨Z3506,Z7045,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,Z7830,(R u1 Z37 1)⟩,⟨Z947,Z5070,Z947,Z947⟩,⟨Z1836,Z5438,Z1836,Z1836⟩,⟨Z2666,Z6034,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z338 7),(R Z4583 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1123 u94 94),(R (R Z5181 u114 114) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5586 u124 124),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2897,Z6382,Z2897,Z2897⟩⟩,⟨⟨Z557,Z4810,Z557,Z557⟩,⟨(R u28 Z1397 28),Z5268,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2253,(R Z5672 u100 100),Z2253,Z2253⟩,⟨Z3322,Z6760,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z754 79),Z4922,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5356 u90 90) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u79 Z2446 79),Z5793,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3583,Z7267,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z978 28),(R Z5087 u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1924,(R Z5467 u114 114),Z1924,Z1924⟩,⟨Z2683,Z6106,Z2683,Z2683⟩⟩,⟨⟨Z436,(R Z4745 u114 114),Z436,Z436⟩,⟨Z1195,(R Z5205 u90 90),Z1195,Z1195⟩,⟨Z2138,Z5605,Z2138,Z2138⟩,⟨(R u121 Z2949 121),Z6478,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z587,(R Z4839 u100 100),Z587,Z587⟩,⟨(R u28 Z1413 28),Z5291,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2291 u124 124),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3382,Z6852,Z3382,Z3382⟩⟩,⟨⟨Z796,(R Z4947 u90 90),Z796,Z796⟩,⟨Z1723,(R Z5374 u90 90),Z1723,Z1723⟩,⟨(R Z2501 u128 128),Z5818,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3633,Z7493,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z3882,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1003,Z5117,Z1003,Z1003⟩,⟨(R Z1971 u118 118),Z5493,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6198,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z487 u90 90),Z4771,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u57 Z1239 57),(R Z5223 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z5624,Z2189,Z2189⟩,⟨(R u57 Z3022 57),Z6606,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,Z4865,Z632,Z632⟩,⟨(R Z1499 u125 125),(R Z5314 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2345 u125 125),Z5733,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3443,Z6888,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z854 65),(R Z4989 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,(R Z5394 u90 90),Z1771,Z1771⟩,⟨Z2570,Z5846,Z2570,Z2570⟩,⟨Z3707,Z7605,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,Z7801,(R u1 Z16 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z5046 u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1824,Z5424,Z1824,Z1824⟩,⟨Z2651,Z5982,Z2651,Z2651⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4347 u114 114),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1076,Z5148,Z1076,Z1076⟩,⟨Z2044,Z5539,Z2044,Z2044⟩,⟨(R u117 Z2852 117),Z6326,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4793 u90 90) u114 114),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1381,(R Z5250 u100 100),Z1381,Z1381⟩,⟨Z2241,(R Z5655 u100 100),Z2241,Z2241⟩,⟨(R (R Z3232 u61 61) u64 64),Z6694,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4897,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u79 Z1595 79),(R Z5342 u90 90),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2423 u15 15),(R Z5768 u114 114),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3545,Z7124,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z966 u67 67) u87 87),(R Z5074 u90 90),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1842,(R Z5443 u100 100),Z1842,Z1842⟩,⟨Z2670,Z6050,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4685 u114 114) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5192 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2091 57),(R Z5591 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2923,Z6398,Z2923,Z2923⟩⟩,⟨⟨(R u28 Z563 28),(R Z4826 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1401 28),(R Z5275 u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2257,(R (R Z5678 u100 100) u124 124),Z2257,Z2257⟩,⟨Z3328,Z6789,Z3328,Z3328⟩⟩,⟨⟨Z774,Z4930,Z774,Z774⟩,⟨(R u1 Z1666 1),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z5797,Z2461,Z2461⟩,⟨Z3591,Z7290,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,Z5092,Z982,Z982⟩,⟨(R u54 Z1930 54),Z5474,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2689,Z6138,Z2689,Z2689⟩⟩,⟨⟨Z453,Z4753,Z453,Z453⟩,⟨Z1206,Z5209,Z1206,Z1206⟩,⟨(R (R Z2157 u46 46) u58 58),Z5609,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z6506,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4844 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1447,Z5297,Z1447,Z1447⟩,⟨Z2295,(R (R Z5705 u100 100) u124 124),Z2295,Z2295⟩,⟨Z3388,Z6861,Z3388,Z3388⟩⟩,⟨⟨(R Z810 u72 72),(R Z4954 u100 100),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1735,(R (R Z5380 u90 90) u124 124),Z1735,Z1735⟩,⟨(R Z2506 u128 128),(R (R Z5826 u114 114) u124 124),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3647,Z7531,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1012,Z5122,Z1012,Z1012⟩,⟨(R Z1976 u118 118),(R Z5498 u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6214,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R Z492 u90 90),Z4776,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u121 Z1276 121),(R Z5233 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z5632 u114 114),Z2207,Z2207⟩,⟨(R u57 Z3032 57),Z6622,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4870 u114 114),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1560,(R Z5318 u90 90),Z1560,Z1560⟩,⟨(R u126 Z2380 126),(R Z5740 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩,⟨⟨Z869,(R Z4999 u100 100),Z869,Z869⟩,⟨Z1787,(R Z5398 u90 90),Z1787,Z1787⟩,⟨(R Z2584 u58 58),(R Z5854 u114 114),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3713,Z7614,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7812,(R u65 Z22 65)⟩,⟨Z924,(R Z5057 u90 90),Z924,Z924⟩,⟨Z1828,Z5430,Z1828,Z1828⟩,⟨Z2658,Z6002,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),Z4427,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u54 Z1083 54),(R Z5163 u124 124),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2053,Z5558,Z2053,Z2053⟩,⟨(R (R Z2876 u87 87) u103 103),Z6342,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨Z548,(R Z4798 u90 90),Z548,Z548⟩,⟨(R Z1388 u92 92),(R (R Z5256 u100 100) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2245,(R Z5660 u100 100),Z2245,Z2245⟩,⟨Z3257,Z6710,Z3257,Z3257⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4905 u90 90),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u28 Z1612 28),(R (R Z5346 u90 90) u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2430,(R Z5776 u114 114),Z2430,Z2430⟩,⟨Z3550,Z7167,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,(R Z5078 u90 90),Z970,Z970⟩,⟨Z1893,(R Z5451 u100 100),Z1893,Z1893⟩,⟨Z2675,Z6074,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z389 1),Z4733,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R (R Z5196 u90 90) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R (R Z5596 u100 100) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2929 u128 128),Z6422,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z573,Z4830,Z573,Z573⟩,⟨(R u28 Z1405 28),(R Z5279 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2261,(R (R Z5685 u100 100) u124 124),Z2261,Z2261⟩,⟨Z3353,Z6810,Z3353,Z3353⟩⟩,⟨⟨(R Z783 u15 15),(R Z4935 u124 124),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u65 Z1694 65),(R Z5365 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5805 u114 114) u124 124),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3606,Z7392,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z160,Z3862,Z160,Z160⟩,⟨(R u28 Z987 28),Z5099,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1951,(R Z5479 u124 124),Z1951,Z1951⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6162,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z461,Z4758,Z461,Z461⟩,⟨Z1221,Z5213,Z1221,Z1221⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5615 u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6522,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,Z4852,Z599,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5302 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5714,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,Z6874,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),(R Z4964 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5384 u90 90) u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5835 u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3654,Z7543,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z247,Z4053,Z247,Z247⟩,⟨Z1019,(R Z5128 u100 100),Z1019,Z1019⟩,⟨(R u7 Z1987 7),Z5507,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6238,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R Z514 u15 15),Z4781,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1282 u90 90),Z5237,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2214,Z5637,Z2214,Z2214⟩,⟨(R u121 Z3056 121),Z6638,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z657,Z4876,Z657,Z657⟩,⟨(R Z1574 u15 15),(R Z5322 u90 90),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u126 Z2388 126),Z5746,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,Z6897,Z3471,Z3471⟩⟩,⟨⟨Z877,(R Z5010 u124 124),Z877,Z877⟩,⟨Z1791,(R (R Z5403 u90 90) u114 114),Z1791,Z1791⟩,⟨Z2623,(R Z5861 u114 114),Z2623,Z2623⟩,⟨Z3719,Z7707,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7769,(R u1 Z5 1)⟩,⟨Z885,(R Z5027 u124 124),Z885,Z885⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z5410 u90 90) u124 124),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2635,Z5954,Z2635,Z2635⟩⟩,⟨⟨Z271,(R Z4253 u90 90),Z271,Z271⟩,⟨Z1044,(R Z5135 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z5515 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2833,Z6294,Z2833,Z2833⟩⟩,⟨⟨(R u79 Z520 79),(R Z4786 u90 90),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1341,Z5242,Z1341,Z1341⟩,⟨Z2224,(R Z5645 u124 124),Z2224,Z2224⟩,⟨(R u28 Z3091 28),Z6658,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4887 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u79 Z1582 79),(R Z5329 u90 90),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2401,Z5754,Z2401,Z2401⟩,⟨Z3501,Z7032,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3782,Z7827,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z942,Z5064,Z942,Z942⟩,⟨Z1833,Z5435,Z1833,Z1833⟩,⟨Z2663,Z6022,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z335 7),(R Z4463 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,(R Z5176 u124 124),Z1105,Z1105⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5579 u124 124),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2885,Z6370,Z2885,Z2885⟩⟩,⟨⟨(R u28 Z554 28),Z4806,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1393,Z5265,Z1393,Z1393⟩,⟨Z2250,(R Z5669 u100 100),Z2250,Z2250⟩,⟨(R Z3263 u125 125),Z6756,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z4915 u114 114),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5352 u90 90) u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2439,(R Z5788 u124 124),Z2439,Z2439⟩,⟨Z3569,Z7207,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z975 28),(R Z5083 u90 90),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u117 Z1905 117),(R Z5462 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2680,Z6094,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z421 65),Z4741,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),(R Z5201 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z5601,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),Z6462,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z581,(R Z4836 u124 124),Z581,Z581⟩,⟨(R u28 Z1410 28),(R Z5286 u114 114),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2275,(R Z5692 u100 100),Z2275,Z2275⟩,⟨Z3373,Z6834,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z790 79),(R Z4944 u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u65 Z1703 65),(R (R Z5371 u90 90) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,Z5815,Z2487,Z2487⟩,⟨Z3618,Z7469,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z166,Z3875,Z166,Z166⟩,⟨Z999,(R Z5113 u124 124),Z999,Z999⟩,⟨Z1963,(R Z5488 u114 114),Z1963,Z1963⟩,⟨(R u117 Z2758 117),Z6182,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z479,Z4767,Z479,Z479⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5220 u124 124),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2186,Z5620,Z2186,Z2186⟩,⟨(R u57 Z3019 57),Z6582,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u79 Z628 79),Z4860,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5311,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2336,(R Z5726 u114 114),Z2336,Z2336⟩,⟨Z3428,Z6885,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),Z4982,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5390 u90 90),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u54 Z2561 54),(R (R Z5841 u114 114) u124 124),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3689,Z7562,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,Z7794,(R u1 Z13 1)⟩,⟨Z902,(R Z5042 u114 114),Z902,Z902⟩,⟨Z1821,(R (R Z5417 u90 90) u124 124),Z1821,Z1821⟩,⟨Z2646,Z5970,Z2646,Z2646⟩⟩,⟨⟨Z292,(R (R Z4307 u90 90) u124 124),Z292,Z292⟩,⟨(R u117 Z1058 117),(R Z5142 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2035,(R (R Z5530 u100 100) u124 124),Z2035,Z2035⟩,⟨(R Z2848 u53 53),Z6314,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z529,(R Z4790 u90 90),Z529,Z529⟩,⟨(R u28 Z1351 28),(R Z5247 u100 100),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2238,(R Z5652 u124 124),Z2238,Z2238⟩,⟨Z3211,Z6682,Z3211,Z3211⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4892 u114 114) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u79 Z1589 79),(R (R Z5338 u90 90) u124 124),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2409,Z5761,Z2409,Z2409⟩,⟨Z3517,Z7064,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,Z7843,(R u1 Z38 1)⟩,⟨Z952,(R Z5071 u124 124),Z952,Z952⟩,⟨Z1837,Z5440,Z1837,Z1837⟩,⟨Z2667,Z6038,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z339 7),(R Z4615 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5182 u114 114),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2083,(R Z5587 u100 100),Z2083,Z2083⟩,⟨Z2910,Z6386,Z2910,Z2910⟩⟩,⟨⟨(R u28 Z558 28),(R Z4811 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1398 28),Z5270,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2254,(R Z5673 u100 100),Z2254,Z2254⟩,⟨Z3323,Z6785,Z3323,Z3323⟩⟩,⟨⟨Z758,Z4923,Z758,Z758⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z5357 u90 90) u100 100) u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2448 u103 103),(R Z5794 u124 124),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3585,Z7268,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3839,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z979 28),Z5089,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1925,Z5470,Z1925,Z1925⟩,⟨Z2684,Z6110,Z2684,Z2684⟩⟩,⟨⟨Z440,(R Z4749 u124 124),Z440,Z440⟩,⟨Z1203,(R (R Z5206 u90 90) u124 124),Z1203,Z1203⟩,⟨Z2140,(R Z5606 u124 124),Z2140,Z2140⟩,⟨(R u121 Z2951 121),Z6486,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z590,(R Z4840 u100 100),Z590,Z590⟩,⟨(R u28 Z1414 28),(R Z5292 u114 114),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5697 u100 100) u114 114),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3384,Z6856,Z3384,Z3384⟩⟩,⟨⟨Z797,(R Z4949 u90 90),Z797,Z797⟩,⟨Z1724,(R Z5375 u90 90),Z1724,Z1724⟩,⟨(R Z2503 u128 128),Z5820,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3642,Z7499,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z3883,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1006,Z5118,Z1006,Z1006⟩,⟨(R Z1973 u118 118),(R Z5494 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6202,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4772 u100 100),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u57 Z1242 57),Z5228,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z5626 u114 114),Z2194,Z2194⟩,⟨(R u57 Z3029 57),Z6610,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z635,(R Z4866 u124 124),Z635,Z635⟩,⟨Z1553,(R (R Z5315 u90 90) u100 100),Z1553,Z1553⟩,⟨(R Z2346 u125 125),Z5735,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3451,Z6889,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z856 65),Z4990,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R (R Z5395 u90 90) u124 124),Z1773,Z1773⟩,⟨(R u54 Z2572 54),(R Z5850 u124 124),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3708,Z7607,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,Z7802,(R u1 Z17 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5049 u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1825,(R Z5425 u114 114),Z1825,Z1825⟩,⟨Z2655,Z5986,Z2655,Z2655⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4363 u124 124),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1077,(R Z5151 u114 114),Z1077,Z1077⟩,⟨Z2047,(R Z5540 u124 124),Z2047,Z2047⟩,⟨(R u117 Z2853 117),Z6330,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4794 u90 90),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1384,(R Z5251 u100 100),Z1384,Z1384⟩,⟨Z2242,(R Z5656 u100 100),Z2242,Z2242⟩,⟨(R (R Z3233 u61 61) u64 64),Z6698,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4901 u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u79 Z1598 79),(R Z5343 u90 90),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2425 u15 15),Z5769,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3546,Z7148,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u67 67),(R Z5075 u90 90),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1843,(R Z5444 u100 100),Z1843,Z1843⟩,⟨Z2671,Z6054,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4687 u114 114) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R Z5193 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),(R (R Z5592 u100 100) u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6406,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z564,Z4827,Z564,Z564⟩,⟨(R u28 Z1402 28),Z5276,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2258,(R Z5679 u100 100),Z2258,Z2258⟩,⟨Z3337,Z6798,Z3337,Z3337⟩⟩,⟨⟨Z777,(R Z4931 u114 114),Z777,Z777⟩,⟨(R u1 Z1672 1),(R (R Z5362 u90 90) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z5799,Z2463,Z2463⟩,⟨Z3593,Z7312,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z984 28),Z5093,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1931,(R Z5475 u114 114),Z1931,Z1931⟩,⟨Z2690,Z6142,Z2690,Z2690⟩⟩,⟨⟨Z456,Z4754,Z456,Z456⟩,⟨Z1207,(R Z5210 u100 100),Z1207,Z1207⟩,⟨(R (R Z2159 u46 46) u58 58),Z5610,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z6510,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4846 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1459,(R Z5298 u114 114),Z1459,Z1459⟩,⟨Z2310,(R (R Z5707 u100 100) u124 124),Z2310,Z2310⟩,⟨Z3390,Z6864,Z3390,Z3390⟩⟩,⟨⟨Z811,Z4957,Z811,Z811⟩,⟨Z1736,(R Z5381 u90 90),Z1736,Z1736⟩,⟨Z2507,(R Z5827 u114 114),Z2507,Z2507⟩,⟨Z3649,Z7537,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3997,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1015,(R Z5125 u124 124),Z1015,Z1015⟩,⟨(R u7 Z1981 7),(R Z5501 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6218,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z493,Z4777,Z493,Z493⟩,⟨(R u121 Z1277 121),Z5234,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z5633,Z2210,Z2210⟩,⟨(R u57 Z3033 57),Z6626,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,Z4873,Z652,Z652⟩,⟨Z1564,(R Z5319 u90 90),Z1564,Z1564⟩,⟨(R u126 Z2382 126),(R (R Z5741 u114 114) u124 124),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,Z6894,Z3458,Z3458⟩⟩,⟨⟨Z871,(R (R Z5000 u100 100) u124 124),Z871,Z871⟩,⟨Z1788,(R Z5400 u90 90),Z1788,Z1788⟩,⟨Z2613,(R (R Z5855 u114 114) u124 124),Z2613,Z2613⟩,⟨Z3715,Z7627,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,Z7813,(R u65 Z23 65)⟩,⟨Z935,Z5058,Z935,Z935⟩,⟨Z1829,(R Z5431 u100 100),Z1829,Z1829⟩,⟨Z2659,Z6006,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),(R Z4445 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,Z5164,Z1088,Z1088⟩,⟨Z2054,(R Z5570 u124 124),Z2054,Z2054⟩,⟨Z2878,Z6350,Z2878,Z2878⟩⟩,⟨⟨(R u28 Z549 28),Z4799,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1389 u92 92),(R Z5257 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2246,(R (R Z5661 u100 100) u124 124),Z2246,Z2246⟩,⟨(R (R Z3258 u125 125) u128 128),Z6713,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4906,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1614,(R Z5347 u90 90),Z1614,Z1614⟩,⟨(R u79 Z2431 79),(R (R Z5777 u114 114) u124 124),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3563,Z7168,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3822,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R Z5079 u90 90),Z971,Z971⟩,⟨(R Z1894 u53 53),(R (R Z5452 u100 100) u124 124),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2676,Z6078,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z392 1),Z4734,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z5197 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z5597 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6430,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z574,Z4831,Z574,Z574⟩,⟨(R u28 Z1406 28),Z5282,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2262,(R Z5686 u100 100),Z2262,Z2262⟩,⟨Z3355,Z6811,Z3355,Z3355⟩⟩,⟨⟨Z784,(R Z4937 u90 90),Z784,Z784⟩,⟨(R u65 Z1695 65),(R Z5366 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5806 u114 114),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3609,Z7395,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z162,Z3863,Z162,Z162⟩,⟨(R u28 Z988 28),(R Z5100 u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1952,Z5480,Z1952,Z1952⟩,⟨(R (R Z2714 u114 114) u124 124),Z6166,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨Z467,Z4759,Z467,Z467⟩,⟨Z1223,Z5214,Z1223,Z1223⟩,⟨Z2164,Z5616,Z2164,Z2164⟩,⟨(R u121 Z2963 121),Z6526,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z605,(R Z4853 u114 114),Z605,Z605⟩,⟨(R (R Z1471 u30 30) u61 61),Z5304,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5715 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,Z6876,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),Z4965,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),(R Z5385 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2547 121),Z5836,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,Z7547,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z267,Z4055,Z267,Z267⟩,⟨(R Z1020 u92 92),(R Z5129 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1990 7),(R Z5508 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6246,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4782 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u28 Z1290 28),Z5238,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2217,(R Z5638 u114 114),Z2217,Z2217⟩,⟨(R u121 Z3057 121),Z6642,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z663,(R Z4877 u114 114),Z663,Z663⟩,⟨(R Z1576 u15 15),(R Z5324 u90 90),(R Z1576 u15 15),(R Z1576 u15 15)⟩,⟨(R u126 Z2390 126),(R Z5750 u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,Z6898,Z3472,Z3472⟩⟩,⟨⟨Z879,Z5013,Z879,Z879⟩,⟨Z1805,(R (R Z5405 u90 90) u114 114),Z1805,Z1805⟩,⟨Z2625,(R (R Z5862 u114 114) u124 124),Z2625,Z2625⟩,⟨Z3722,Z7708,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z7772,(R u1 Z6 1)⟩,⟨Z887,(R Z5030 u114 114),Z887,Z887⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5411 u90 90),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2637,Z5958,Z2637,Z2637⟩⟩,⟨⟨Z272,(R Z4255 u90 90),Z272,Z272⟩,⟨(R Z1046 u53 53),(R (R Z5136 u100 100) u124 124),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),(R Z5519 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2842,Z6298,Z2842,Z2842⟩⟩,⟨⟨Z522,(R (R Z4787 u90 90) u100 100),Z522,Z522⟩,⟨(R u28 Z1346 28),Z5244,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2233,Z5646,Z2233,Z2233⟩,⟨(R (R Z3092 u58 58) u64 64),Z6666,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z680,Z4888,Z680,Z680⟩,⟨Z1583,(R Z5333 u90 90),Z1583,Z1583⟩,⟨Z2402,(R Z5755 u114 114),Z2402,Z2402⟩,⟨Z3503,Z7034,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3784,Z7828,Z35⟩,⟨Z943,Z5065,Z943,Z943⟩,⟨Z1834,Z5436,Z1834,Z1834⟩,⟨Z2664,Z6026,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z336 7),(R Z4545 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,(R Z5178 u114 114),Z1108,Z1108⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5580,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2888,Z6374,Z2888,Z2888⟩⟩,⟨⟨Z555,(R Z4807 u114 114),Z555,Z555⟩,⟨(R u28 Z1395 28),(R Z5266 u124 124),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2251,(R (R Z5670 u100 100) u124 124),Z2251,Z2251⟩,⟨Z3318,Z6757,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z4919 u124 124),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5353 u90 90) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u79 Z2440 79),(R Z5790 u114 114),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3570,Z7240,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,(R Z5085 u90 90),Z976,Z976⟩,⟨(R u117 Z1914 117),Z5464,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2681,Z6098,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z422 65),Z4742,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),(R (R Z5202 u90 90) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z5602 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z6466,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z583,Z4837,Z583,Z583⟩,⟨(R u28 Z1411 28),Z5289,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2281,(R (R Z5693 u100 100) u114 114),Z2281,Z2281⟩,⟨Z3375,Z6848,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z791 79),(R Z4945 u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1706,(R Z5372 u90 90),Z1706,Z1706⟩,⟨Z2489,(R Z5816 u124 124),Z2489,Z2489⟩,⟨Z3619,Z7484,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z181,Z3880,Z181,Z181⟩,⟨Z1000,(R Z5115 u100 100),Z1000,Z1000⟩,⟨Z1965,Z5491,Z1965,Z1965⟩,⟨(R u117 Z2761 117),Z6186,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z481,(R Z4768 u90 90),Z481,Z481⟩,⟨(R (R Z1233 u72 72) u87 87),Z5221,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2187,Z5622,Z2187,Z2187⟩,⟨(R u57 Z3020 57),Z6586,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u79 Z629 79),Z4861,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5312 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2342 u125 125),(R Z5730 u124 124),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3430,Z6886,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),(R Z4985 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R Z5391 u90 90) u114 114),Z1765,Z1765⟩,⟨(R u54 Z2566 54),(R Z5842 u114 114),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3691,Z7564,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,Z7798,(R u1 Z14 1)⟩,⟨(R (R Z912 u90 90) u114 114),(R Z5044 u114 114),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1822,Z5418,Z1822,Z1822⟩,⟨Z2648,Z5974,Z2648,Z2648⟩⟩,⟨⟨Z293,Z4319,Z293,Z293⟩,⟨(R u117 Z1067 117),Z5145,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2041,Z5532,Z2041,Z2041⟩,⟨Z2850,Z6318,Z2850,Z2850⟩⟩,⟨⟨(R u79 Z531 79),(R Z4791 u90 90),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1358,(R Z5248 u100 100),Z1358,Z1358⟩,⟨Z2239,(R Z5653 u100 100),Z2239,Z2239⟩,⟨Z3228,Z6686,Z3228,Z3228⟩⟩,⟨⟨(R Z701 u94 94),(R Z4893 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u79 Z1591 79),(R (R Z5340 u90 90) u100 100),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2413,Z5763,Z2413,Z2413⟩,⟨Z3519,Z7091,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,Z7844,(R u1 Z39 1)⟩,⟨Z958,Z5072,Z958,Z958⟩,⟨Z1838,(R Z5441 u124 124),Z1838,Z1838⟩,⟨Z2668,Z6042,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z340 7),(R Z4643 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5185 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R Z5588 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2911,Z6390,Z2911,Z2911⟩⟩,⟨⟨(R u28 Z560 28),Z4812,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1399 28),(R Z5271 u114 114),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2255,(R (R Z5674 u100 100) u114 114),Z2255,Z2255⟩,⟨Z3325,Z6786,Z3325,Z3325⟩⟩,⟨⟨Z771,Z4926,Z771,Z771⟩,⟨Z1659,(R (R Z5358 u90 90) u100 100),Z1659,Z1659⟩,⟨Z2454,Z5795,Z2454,Z2454⟩,⟨Z3586,Z7273,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z87,Z3840,Z87,Z87⟩,⟨Z980,(R Z5090 u100 100),Z980,Z980⟩,⟨(R u54 Z1927 54),(R Z5471 u124 124),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2685,Z6114,Z2685,Z2685⟩⟩,⟨⟨Z450,Z4751,Z450,Z450⟩,⟨Z1204,(R Z5207 u90 90),Z1204,Z1204⟩,⟨Z2145,Z5607,Z2145,Z2145⟩,⟨(R u121 Z2952 121),Z6498,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4842 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1415 28),Z5295,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5699 u100 100),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3385,Z6858,Z3385,Z3385⟩⟩,⟨⟨Z800,(R (R Z4950 u90 90) u124 124),Z800,Z800⟩,⟨Z1726,(R (R Z5376 u90 90) u114 114),Z1726,Z1726⟩,⟨(R Z2504 u128 128),(R Z5821 u124 124),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3644,Z7514,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3884,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z1008,Z5120,Z1008,Z1008⟩,⟨(R Z1974 u118 118),(R Z5496 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6206,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z490 u90 90),Z4773,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u57 Z1248 57),(R Z5229 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z5627,Z2196,Z2196⟩,⟨(R u57 Z3030 57),Z6614,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4868,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1554,(R Z5316 u90 90),Z1554,Z1554⟩,⟨(R Z2347 u125 125),(R Z5736 u124 124),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3452,Z6890,Z3452,Z3452⟩⟩,⟨⟨Z859,(R Z4995 u100 100),Z859,Z859⟩,⟨Z1779,(R Z5396 u90 90),Z1779,Z1779⟩,⟨Z2576,Z5851,Z2576,Z2576⟩,⟨Z3710,Z7608,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z7808,(R u1 Z18 1)⟩,⟨(R (R Z916 u90 90) u114 114),(R Z5054 u124 124),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1826,Z5428,Z1826,Z1826⟩,⟨Z2656,Z5994,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z302 7),(R Z4415 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u54 Z1080 54),(R Z5155 u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2048,(R Z5549 u124 124),Z2048,Z2048⟩,⟨Z2856,Z6334,Z2856,Z2856⟩⟩,⟨⟨Z546,(R Z4796 u90 90),Z546,Z546⟩,⟨Z1385,(R (R Z5252 u100 100) u114 114),Z1385,Z1385⟩,⟨Z2243,(R (R Z5657 u100 100) u114 114),Z2243,Z2243⟩,⟨(R (R Z3234 u61 61) u64 64),Z6702,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4903 u124 124),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1606,(R Z5344 u90 90),Z1606,Z1606⟩,⟨(R Z2426 u15 15),(R Z5772 u124 124),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3547,Z7158,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z968 u67 67) u87 87),(R (R Z5076 u90 90) u100 100),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z1844,(R Z5447 u100 100),Z1844,Z1844⟩,⟨Z2672,Z6066,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z344 7),(R Z4723 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5194 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R Z5593 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6414,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u28 Z565 28),Z4828,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1403 28),Z5277,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2259,(R Z5680 u100 100),Z2259,Z2259⟩,⟨Z3351,Z6799,Z3351,Z3351⟩⟩,⟨⟨(R Z779 u15 15),Z4932,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u65 Z1689 65),(R Z5363 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z5800 u124 124),Z2472,Z2472⟩,⟨Z3595,Z7368,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z985 28),Z5095,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u54 Z1936 54),Z5476,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2691,Z6150,Z2691,Z2691⟩⟩,⟨⟨Z459,Z4755,Z459,Z459⟩,⟨Z1208,Z5211,Z1208,Z1208⟩,⟨(R Z2160 u58 58),(R Z5611 u114 114),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2957 121),Z6514,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4847 u100 100) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1461,(R Z5300 u114 114),Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5711 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,Z6865,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R Z4960 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R Z5382 u90 90),Z1743,Z1743⟩,⟨(R u57 Z2509 57),(R Z5830 u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,Z7539,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3999,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1017 u92 92),Z5126,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1984 7),Z5502,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6226,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z503,(R Z4778 u114 114),Z503,Z503⟩,⟨(R u121 Z1279 121),(R Z5235 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z5635,Z2212,Z2212⟩,⟨(R u57 Z3034 57),Z6630,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z653,(R Z4874 u124 124),Z653,Z653⟩,⟨Z1566,(R Z5320 u90 90),Z1566,Z1566⟩,⟨(R u126 Z2384 126),(R Z5742 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,Z6895,Z3469,Z3469⟩⟩,⟨⟨Z873,(R Z5006 u114 114),Z873,Z873⟩,⟨Z1789,(R (R Z5401 u90 90) u124 124),Z1789,Z1789⟩,⟨Z2619,(R Z5856 u114 114),Z2619,Z2619⟩,⟨Z3716,Z7628,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,Z7814,(R u65 Z31 65)⟩,⟨Z938,Z5060,Z938,Z938⟩,⟨Z1830,Z5432,Z1830,Z1830⟩,⟨Z2660,Z6010,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z310 7),(R Z4447 u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u54 Z1089 54),(R Z5166 u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2055,(R Z5574 u114 114),Z2055,Z2055⟩,⟨(R u54 Z2879 54),Z6354,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z551,Z4800,Z551,Z551⟩,⟨(R Z1390 u92 92),Z5258,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2247,(R Z5663 u100 100),Z2247,Z2247⟩,⟨(R (R Z3259 u125 125) u128 128),Z6731,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4908,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u28 Z1623 28),(R Z5349 u90 90),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2433,(R Z5778 u114 114),Z2433,Z2433⟩,⟨Z3564,Z7170,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z972 28),(R Z5080 u90 90),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1897 u53 53),Z5457,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2677,Z6082,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z398 1),(R Z4735 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R Z5198 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z5598,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z6434,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z576,(R Z4832 u114 114),Z576,Z576⟩,⟨(R u28 Z1407 28),(R Z5283 u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2267,(R (R Z5687 u100 100) u114 114),Z2267,Z2267⟩,⟨Z3357,Z6813,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z785 79),(R Z4939 u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u65 Z1698 65),(R (R Z5367 u90 90) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5809 u124 124),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3610,Z7409,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z163,Z3864,Z163,Z163⟩,⟨Z989,Z5101,Z989,Z989⟩,⟨Z1954,(R Z5482 u114 114),Z1954,Z1954⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z6170,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z470,(R Z4762 u114 114),Z470,Z470⟩,⟨Z1226,Z5215,Z1226,Z1226⟩,⟨Z2177,Z5617,Z2177,Z2177⟩,⟨(R (R u121 Z2964 121) u125 125),Z6530,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z609,Z4856,Z609,Z609⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5305 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z5718,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,Z6878,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),Z4968,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5387 u90 90),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2548 121),(R Z5837 u124 124),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z7550,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z268,(R Z4115 u124 124),Z268,Z268⟩,⟨(R Z1021 u92 92),(R Z5131 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1992 7),Z5510,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u54 (R Z2795 u53 53) 54),Z6262,(R u54 (R Z2795 u53 53) 54),(R u54 (R Z2795 u53 53) 54)⟩⟩,⟨⟨Z517,Z4783,Z517,Z517⟩,⟨(R u28 Z1291 28),Z5239,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2220,(R Z5640 u114 114),Z2220,Z2220⟩,⟨(R u121 Z3058 121),Z6646,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4881 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1578 u15 15),(R (R Z5325 u90 90) u124 124),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u126 Z2391 126),Z5751,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3489,Z6899,Z3489,Z3489⟩⟩,⟨⟨Z881,(R Z5015 u114 114),Z881,Z881⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z5406 u90 90) u114 114) u124 124),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2626,(R Z5866 u124 124),Z2626,Z2626⟩,⟨Z3732,Z7713,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,Z7778,(R u1 Z7 1)⟩,⟨Z888,(R Z5034 u124 124),Z888,Z888⟩,⟨Z1819,(R (R Z5415 u90 90) u124 124),Z1819,Z1819⟩,⟨Z2638,Z5962,Z2638,Z2638⟩⟩,⟨⟨Z290,(R Z4263 u90 90),Z290,Z290⟩,⟨Z1054,(R Z5137 u100 100),Z1054,Z1054⟩,⟨Z2030,(R Z5521 u100 100),Z2030,Z2030⟩,⟨Z2843,Z6302,Z2843,Z2843⟩⟩,⟨⟨(R u79 Z525 79),(R Z4788 u90 90),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u28 Z1347 28),(R Z5245 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2236,(R Z5650 u124 124),Z2236,Z2236⟩,⟨(R u126 Z3205 126),Z6674,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z683,(R Z4889 u114 114),Z683,Z683⟩,⟨(R u79 Z1585 79),(R (R Z5334 u90 90) u114 114),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2404,Z5758,Z2404,Z2404⟩,⟨Z3505,Z7038,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,Z7829,(R u1 Z36 1)⟩,⟨Z945,(R Z5067 u114 114),Z945,Z945⟩,⟨Z1835,(R Z5437 u114 114),Z1835,Z1835⟩,⟨Z2665,Z6030,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),(R Z4547 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R Z5180 u114 114),Z1114,Z1114⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5584 u124 124),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u54 Z2890 54),Z6378,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u28 Z556 28),Z4808,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1396 28),Z5267,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2252,(R Z5671 u100 100),Z2252,Z2252⟩,⟨Z3319,Z6759,Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z4921 u90 90),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5354 u90 90) u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u79 Z2443 79),Z5791,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3581,Z7265,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z977,(R (R Z5086 u90 90) u124 124),Z977,Z977⟩,⟨(R (R Z1919 u69 69) u103 103),Z5466,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2682,Z6102,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z430 65),Z4743,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R Z5203 u90 90),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5603,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6474,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z585,(R Z4838 u100 100),Z585,Z585⟩,⟨(R u28 Z1412 28),(R Z5290 u124 124),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5695 u100 100) u114 114),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3380,Z6849,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4946 u90 90) u114 114),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1712,(R Z5373 u90 90),Z1712,Z1712⟩,⟨Z2498,(R Z5817 u114 114),Z2498,Z2498⟩,⟨Z3620,Z7486,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z3881,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z1002,Z5116,Z1002,Z1002⟩,⟨Z1968,(R Z5492 u124 124),Z1968,Z1968⟩,⟨(R u117 Z2764 117),Z6190,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z484,Z4770,Z484,Z484⟩,⟨Z1235,Z5222,Z1235,Z1235⟩,⟨Z2188,(R Z5623 u124 124),Z2188,Z2188⟩,⟨(R u57 Z3021 57),Z6602,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z631,(R Z4862 u114 114),Z631,Z631⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5313 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2344 u125 125),(R Z5732 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3441,Z6887,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z853 65),Z4988,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,(R Z5392 u90 90),Z1767,Z1767⟩,⟨(R u54 Z2567 54),(R Z5845 u124 124),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3696,Z7566,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,Z7799,(R u1 Z15 1)⟩,⟨(R Z913 u114 114),(R (R Z5045 u114 114) u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1823,Z5422,Z1823,Z1823⟩,⟨Z2649,Z5978,Z2649,Z2649⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4323 u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5146 u124 124),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2042,(R Z5536 u114 114),Z2042,Z2042⟩,⟨(R Z2851 u53 53),Z6322,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z535,(R Z4792 u90 90),Z535,Z535⟩,⟨Z1378,(R Z5249 u100 100),Z1378,Z1378⟩,⟨Z2240,(R Z5654 u100 100),Z2240,Z2240⟩,⟨Z3231,Z6690,Z3231,Z3231⟩⟩,⟨⟨(R Z702 u94 94),(R Z4896 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1592,(R Z5341 u90 90),Z1592,Z1592⟩,⟨Z2418,(R Z5766 u124 124),Z2418,Z2418⟩,⟨Z3521,Z7114,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,Z7849,(R u1 Z40 1)⟩,⟨(R (R Z964 u67 67) u87 87),(R Z5073 u90 90),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1839,Z5442,Z1839,Z1839⟩,⟨Z2669,Z6046,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z341 7),(R Z4667 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5190 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R Z5589 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2914,Z6394,Z2914,Z2914⟩⟩,⟨⟨(R u28 Z562 28),(R Z4824 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1400 28),Z5274,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2256,(R Z5675 u100 100),Z2256,Z2256⟩,⟨Z3326,Z6788,Z3326,Z3326⟩⟩,⟨⟨Z773,Z4928,Z773,Z773⟩,⟨(R u1 Z1663 1),(R (R Z5360 u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z5796 u114 114),Z2459,Z2459⟩,⟨Z3589,Z7287,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z981 28),Z5091,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1928,Z5472,Z1928,Z1928⟩,⟨Z2686,Z6126,Z2686,Z2686⟩⟩,⟨⟨Z452,(R Z4752 u90 90),Z452,Z452⟩,⟨Z1205,Z5208,Z1205,Z1205⟩,⟨Z2151,Z5608,Z2151,Z2151⟩,⟨(R u121 Z2953 121),Z6502,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z594,(R (R Z4843 u100 100) u114 114),Z594,Z594⟩,⟨(R u28 Z1419 28),(R Z5296 u124 124),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z5700 u100 100) u124 124),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3386,Z6859,Z3386,Z3386⟩⟩,⟨⟨Z803,Z4953,Z803,Z803⟩,⟨Z1729,(R Z5379 u90 90),Z1729,Z1729⟩,⟨(R Z2505 u128 128),(R Z5825 u114 114),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3645,Z7520,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),Z3885,(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨Z1009,(R Z5121 u114 114),Z1009,Z1009⟩,⟨(R Z1975 u118 118),(R (R Z5497 u114 114) u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6210,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z491 u90 90),Z4774,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1274 121),Z5232,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,(R Z5630 u124 124),Z2198,Z2198⟩,⟨(R u57 Z3031 57),Z6618,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4869,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1557,(R Z5317 u90 90),Z1557,Z1557⟩,⟨(R u126 Z2377 126),(R Z5738 u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,Z6892,Z3454,Z3454⟩⟩,⟨⟨Z864,(R (R Z4996 u100 100) u114 114),Z864,Z864⟩,⟨Z1782,(R (R Z5397 u90 90) u114 114),Z1782,Z1782⟩,⟨(R u54 Z2579 54),(R Z5852 u124 124),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3712,Z7613,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7810,(R u65 Z21 65)⟩,⟨Z917,(R Z5056 u124 124),Z917,Z917⟩,⟨Z1827,(R Z5429 u124 124),Z1827,Z1827⟩,⟨Z2657,Z5998,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z305 7),Z4425,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5162,Z1082,Z1082⟩,⟨Z2052,(R Z5557 u124 124),Z2052,Z2052⟩,⟨(R u117 Z2862 117),Z6338,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z547,(R (R Z4797 u90 90) u124 124),Z547,Z547⟩,⟨Z1387,(R Z5255 u100 100),Z1387,Z1387⟩,⟨Z2244,(R Z5658 u100 100),Z2244,Z2244⟩,⟨Z3255,Z6706,Z3255,Z3255⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4904,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u28 Z1611 28),(R Z5345 u90 90),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2428,(R Z5774 u114 114),Z2428,Z2428⟩,⟨Z3548,Z7165,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5077 u90 90),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1871,(R (R Z5448 u100 100) u114 114),Z1871,Z1871⟩,⟨Z2674,Z6070,Z2674,Z2674⟩⟩,⟨⟨Z387,(R Z4731 u124 124),Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z5195 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),(R Z5595 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6418,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u28 Z566 28),Z4829,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1404 28),Z5278,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2260,(R (R Z5681 u100 100) u114 114),Z2260,Z2260⟩,⟨Z3352,Z6801,Z3352,Z3352⟩⟩,⟨⟨(R Z780 u15 15),Z4934,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1692 65),(R Z5364 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5804 u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3596,Z7373,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z986,(R Z5096 u114 114),Z986,Z986⟩,⟨Z1937,Z5478,Z1937,Z1937⟩,⟨Z2699,Z6154,Z2699,Z2699⟩⟩,⟨⟨Z460,(R Z4756 u100 100),Z460,Z460⟩,⟨Z1219,Z5212,Z1219,Z1219⟩,⟨(R (R Z2161 u46 46) u58 58),Z5614,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6518,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4848 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5301 u114 114) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5712,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z6867,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z817 1),Z4963,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z5383 u90 90),Z1756,Z1756⟩,⟨(R Z2530 u53 53),Z5831,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3653,Z7541,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4043 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1018 u92 92),(R Z5127 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1986 7),(R Z5506 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6234,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z509,Z4779,Z509,Z509⟩,⟨(R u121 Z1280 121),Z5236,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,(R Z5636 u124 124),Z2213,Z2213⟩,⟨(R u121 Z3055 121),Z6634,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z654,Z4875,Z654,Z654⟩,⟨Z1568,(R (R Z5321 u90 90) u114 114),Z1568,Z1568⟩,⟨(R u126 Z2386 126),(R Z5745 u124 124),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,Z6896,Z3470,Z3470⟩⟩,⟨⟨Z875,Z5009,Z875,Z875⟩,⟨Z1790,(R Z5402 u90 90),Z1790,Z1790⟩,⟨Z2620,(R (R Z5860 u114 114) u124 124),Z2620,Z2620⟩,⟨Z3718,Z7705,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,Z7823,(R u65 Z32 65)⟩,⟨Z940,Z5062,Z940,Z940⟩,⟨Z1831,Z5433,Z1831,Z1831⟩,⟨Z2661,Z6014,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z316 7),Z4457,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u54 Z1092 54),(R Z5170 u124 124),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2070,(R (R Z5575 u114 114) u124 124),Z2070,Z2070⟩,⟨(R u54 Z2881 54),Z6358,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4801 u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1391 u92 92),Z5260,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2248,(R Z5665 u100 100),Z2248,Z2248⟩,⟨(R (R Z3260 u125 125) u128 128),Z6733,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4909 u100 100),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5350 u90 90) u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u79 Z2434 79),(R Z5781 u124 124),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3566,Z7194,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R Z5081 u90 90),Z973,Z973⟩,⟨Z1902,(R Z5458 u114 114),Z1902,Z1902⟩,⟨Z2678,Z6086,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z415 65),Z4738,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),(R Z5199 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),Z5599,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2940 57),Z6442,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z577,Z4833,Z577,Z577⟩,⟨(R u28 Z1408 28),Z5284,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2269,(R Z5690 u100 100),Z2269,Z2269⟩,⟨Z3359,Z6831,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z787 79),(R Z4941 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u65 Z1700 65),(R Z5368 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,Z5810,Z2482,Z2482⟩,⟨Z3611,Z7461,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z164,Z3866,Z164,Z164⟩,⟨(R u28 Z990 28),Z5106,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1957,Z5485,Z1957,Z1957⟩,⟨(R (R Z2717 u100 100) u124 124),Z6174,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z473,Z4765,Z473,Z473⟩,⟨(R (R Z1229 u72 72) u87 87),(R Z5216 u114 114),(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2183,Z5618,Z2183,Z2183⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6570,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4857 u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1485,Z5306,Z1485,Z1485⟩,⟨Z2326,(R Z5719 u114 114),Z2326,Z2326⟩,⟨Z3425,Z6879,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z845 65),(R Z4977 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5388 u90 90) u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5838 u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3668,Z7559,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z269,Z4139,Z269,Z269⟩,⟨(R Z1022 u92 92),(R (R Z5132 u100 100) u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1993 7),Z5512,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z6266,Z2825,Z2825⟩⟩,⟨⟨(R Z518 u15 15),(R Z4784 u90 90),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u28 Z1302 28),Z5240,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2222,(R (R Z5641 u114 114) u124 124),Z2222,Z2222⟩,⟨(R u121 Z3059 121),Z6650,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4882,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1579 u15 15),(R Z5326 u90 90),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u126 Z2393 126),(R Z5752 u124 124),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,Z6900,Z3498,Z3498⟩⟩,⟨⟨Z882,(R Z5019 u124 124),Z882,Z882⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z5407 u90 90) u114 114),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2632,(R Z5868 u124 124),Z2632,Z2632⟩,⟨Z3733,Z7728,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40118 ok40118)
